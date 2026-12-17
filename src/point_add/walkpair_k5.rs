//! Clean-room coupled `(W1, W2)` `k = 5` half-GCD walk pair (`e = 18`, `Q = 627`, `max_q <= 626`).
//!
//! 100% original clean-room derivation using 3-of-4 Bezout state `(r, T; t)` with `R_imp * T + r * t = P`,
//! modular in-place remainder replacement `case123_replace` mod `2^{m + a + b}`, exact two-phase `Q_up / T_hi`
//! quotient estimation with zeroed `Rem_1` & `Rem_2[0..d]`, in-place `(t, q_hat) <-> T_hat = t + q_hat * T`,
//! and zero-`Hmr` in-place `(n+1)`-qubit `L, R` Extended Euclid `t_final` computation/uncomputation.
//!
//! Parameterized over `WalkParams` so the exact same generator runs both:
//!   - `N = 16` (`P = 65521`, `Q = 49`) for 100% exhaustive `65,520 / 65,520` stock-`Simulator` proof;
//!   - `N = 256` (`P = p_secp256k1`, `Q = 627`, `max_q <= 626`, `e = 18`) for standalone `ARCH-W1` Path 2B.

#![allow(dead_code)]

#[allow(dead_code)]
#[path = "walkgen.rs"]
pub(crate) mod walkgen;

#[allow(dead_code)]
#[path = "ymask/relay.rs"]
pub(crate) mod relay;

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

pub type Row = [u16; 4];
pub const NONE: u16 = u16::MAX;

/// Exact 0-lambda tail/adder optimization switches (toggleable for calibration/ablation).
pub static OPT_STEP_E_HMR: AtomicBool = AtomicBool::new(true);
pub static OPT_STEP_AB_HMR: AtomicBool = AtomicBool::new(true);
pub static OPT_DIRECT_B5: AtomicBool = AtomicBool::new(true);
pub static OPT_F6_SINGLE_CHUNK: AtomicBool = AtomicBool::new(true);
pub static OPT_PER_CHUNK_B: AtomicBool = AtomicBool::new(true);
pub static OPT_ALT_TOGGLE_ADD: AtomicBool = AtomicBool::new(true);
pub static OPT_N16_TEST_CUT12: AtomicBool = AtomicBool::new(false);
/// Conditional outer-control CTZ loan (`CX(en, outer)` inside `branch1_chunked`/`branch2_chunked`):
/// loans `ctrls` (guaranteed `|1>` when `en == 1`, untouched in chunk body) as `en`-guarded `v_reg` bits!
pub static OPT_OUTER_CTRL_LOAN: AtomicBool = AtomicBool::new(false);
pub static OPT_AB_MIN_K: AtomicUsize = AtomicUsize::new(106);
pub static OPT_E_MIN_K: AtomicUsize = AtomicUsize::new(106);
pub static OPT_MAC_CAND: AtomicBool = AtomicBool::new(true);

pub fn set_tail_opts(e_hmr: bool, ab_hmr: bool, direct_b5: bool, f6_single: bool, per_chunk_b: bool, alt_toggle: bool) {
    OPT_STEP_E_HMR.store(e_hmr, Ordering::Relaxed);
    OPT_STEP_AB_HMR.store(ab_hmr, Ordering::Relaxed);
    OPT_DIRECT_B5.store(direct_b5, Ordering::Relaxed);
    OPT_F6_SINGLE_CHUNK.store(f6_single, Ordering::Relaxed);
    OPT_PER_CHUNK_B.store(per_chunk_b, Ordering::Relaxed);
    OPT_ALT_TOGGLE_ADD.store(alt_toggle, Ordering::Relaxed);
}

pub const OP_BIT_INVERT: u16 = 3;
pub const OP_BIT_STORE0: u16 = 4;
pub const OP_BIT_STORE1: u16 = 5;
pub const OP_X: u16 = 6;
pub const OP_Z: u16 = 7;
pub const OP_CX: u16 = 8;
pub const OP_CZ: u16 = 9;
pub const OP_HMR: u16 = 12;
pub const OP_CCX: u16 = 13;
pub const OP_PUSH_COND: u16 = 15;
pub const OP_POP_COND: u16 = 16;

/// `e = 18` `1-cut` `|v|` lanes strictly `< 627` (`B_V_LANES` with index 122 moved `627 -> 498`).
pub const B_V_LANES_E18_627: [u16; 127] = [
    505, 504, 506, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 507,
    532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 508, 509, 510, 511,
    513, 514, 515, 531, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561,
    562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580,
    581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599,
    600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618,
    619, 620, 621, 622, 623, 624, 625, 626, 498, 494, 495, 496, 497,
];

/// Permanent 5 clean helper lanes in `494..627` disjoint from `B_V_LANES_E18_627` and `sig = 503`.
pub const H_LANES_627: [u16; 5] = [499, 500, 501, 502, 512];

/// `W1` `e = 18` entry erasures on `q494..512`: 5 Route-C (`64000..=64004`, `64005` freed) + 5 aux + 8 tail.
pub const W1_ENTRY_HMR_E18: [(u16, u16); 18] = [
    (494, 64000), (495, 64001), (496, 64002), (497, 64003), (498, 64004),
    (499, 11879), (500, 11871), (501, 11863), (502, 11855), (503, 11847),
    (504, 10862), (505, 10863), (506, 10864), (507, 10865),
    (508, 10866), (509, 10867), (510, 10868), (511, 10869),
];

/// `e = 19, Q = 626, Sym-(128, 128)` `|v|` lanes strictly `< 626`: `(493..626) \ {499..=503}`.
pub const V_LANES_E19_626: [u16; 128] = [
    493, 494, 495, 496, 497, 498, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513,
    514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529,
    530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545,
    546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561,
    562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577,
    578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593,
    594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609,
    610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625,
];
pub const H4_LANES_626: [u16; 4] = [499, 500, 501, 502];
pub const SIG_LANE_626: u16 = 503;

/// `Q = 625` (`max_q = 624`) agreed shared wire map (`V[127] = 502`, `H = [499, 500, 501]`, `sigma = 503`):
/// identical to `V_LANES_E19_626[0..127]` on indices `0..127` (`493..=498, 504..=624`), with `V[127]` moved `625 -> 502`.
pub const V_LANES_E19_625: [u16; 128] = [
    493, 494, 495, 496, 497, 498, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513,
    514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529,
    530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545,
    546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561,
    562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577,
    578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593,
    594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609,
    610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 502,
];
pub const H3_LANES_625: [u16; 3] = [499, 500, 501];
pub const SIG_LANE_625: u16 = 503;

/// `W1` `e = 19, Q = 626` entry erasures on `q493..512` (`w[237..256]`), repaid & cleared by `Scan B_626`.
pub const W1_ENTRY_HMR_E19_626: [(u16, u16); 19] = [
    (493, 64000), (494, 64001), (495, 64002), (496, 64003), (497, 64004), (498, 64005),
    (499, 11879), (500, 11871), (501, 11863), (502, 11855), (503, 11847),
    (504, 10862), (505, 10863), (506, 10864), (507, 10865),
    (508, 10866), (509, 10867), (510, 10868), (511, 10869),
];

/// `W2` `e = 19, Q = 626` entry erasures on `q493..512` (`λ[237..256]`), repaid & cleared by `Scan I_626`.
pub const W2_ENTRY_HMR_E19_626: [(u16, u16); 19] = [
    (493, 64008), (494, 64009), (495, 64010), (496, 64011), (497, 64012), (498, 64013),
    (499, 11882), (500, 11874), (501, 11866), (502, 11858), (503, 11850),
    (504, 11338), (505, 11339), (506, 11340), (507, 11341),
    (508, 11342), (509, 11343), (510, 11344), (511, 11345),
];

/// `W3` `e = 19, Q = 626` entry erasures on `q493..512` (`λ[237..256]`), repaid & cleared by `Scan B'_626`.
pub const W3_ENTRY_HMR_E19_626: [(u16, u16); 19] = [
    (493, 64016), (494, 64017), (495, 64018), (496, 64019), (497, 64020), (498, 64021),
    (499, 11883), (500, 11875), (501, 11867), (502, 11859), (503, 11851),
    (504, 11346), (505, 11347), (506, 11348), (507, 11349),
    (508, 11350), (509, 11351), (510, 11352), (511, 11353),
];

/// `W4` `e = 19, Q = 626` entry erasures on `q493..512` (`m[237..256]`), repaid & cleared by `Scan I'_626`.
pub const W4_ENTRY_HMR_E19_626: [(u16, u16); 19] = [
    (493, 64024), (494, 64025), (495, 64026), (496, 64027), (497, 64028), (498, 64029),
    (499, 11886), (500, 11878), (501, 11870), (502, 11862), (503, 11854),
    (504, 11839), (505, 11840), (506, 11841), (507, 11842),
    (508, 11843), (509, 11844), (510, 11845), (511, 11846),
];

/// `W2` `e = 18` entry erasures on `q494..512`: 5 Route-C (`64008..=64012`, `64013` freed) + 5 aux + 8 tail.
pub const W2_ENTRY_HMR_E18: [(u16, u16); 18] = [
    (494, 64008), (495, 64009), (496, 64010), (497, 64011), (498, 64012),
    (499, 11882), (500, 11874), (501, 11866), (502, 11858), (503, 11850),
    (504, 11338), (505, 11339), (506, 11340), (507, 11341),
    (508, 11342), (509, 11343), (510, 11344), (511, 11345),
];

/// Parameters defining a coupled `(W1, W2)` walk instance (`N = 16` or `N = 256`).
#[derive(Clone, Debug)]
pub struct WalkParams {
    pub n: usize,
    pub r_lim: usize,
    pub v_lim: usize,
    /// `P = 2^n - c_p` (`c_p = 2^32 + 977` for secp256k1; `15` for `P = 65521`).
    pub c_p: u64,
    /// Signed NAF digits of `c_p` (`(bit_pos, is_neg)`): `sum (-1)^neg * 2^pos = c_p`.
    pub c_naf: Vec<(usize, bool)>,
    /// Signed NAF digits of `c_p - 1` (`(bit_pos, is_neg)`): `sum (-1)^neg * 2^pos = c_p - 1`.
    pub cm1_naf: Vec<(usize, bool)>,
    /// Signed NAF digits of `P = 2^n - c_p` for sparse Horner `(P * x) mod |v|`.
    pub p_naf: Vec<(usize, bool)>,
    pub r_lanes: Vec<u16>,
    pub v_lanes: Vec<u16>,
    pub sig_lane: u16,
    pub h_lanes: [u16; 5],
    pub p_lanes: Vec<u16>,
    pub bit_base: u16,
    pub bit_limit: u16,
    pub scratch_bit: u16,
    pub width: usize,
}

impl WalkParams {
    /// Small-width `N = 16` (`P = 65521 = 2^16 - 15`, `Q = 49`) for exhaustive `65,520 / 65,520` proof.
    pub fn n16() -> Self {
        // c_p = 15 = 16 - 1; c_p - 1 = 14 = 16 - 2; P = 2^16 - 2^4 + 1
        Self {
            n: 16,
            r_lim: 9,
            v_lim: 7,
            c_p: 15,
            c_naf: vec![(4, false), (0, true)],
            cm1_naf: vec![(4, false), (1, true)],
            p_naf: vec![(16, false), (4, true), (0, false)],
            r_lanes: (0..16).collect(),
            p_lanes: (16..36).collect(),
            v_lanes: (36..43).collect(),
            sig_lane: 43,
            h_lanes: [44, 45, 46, 47, 48],
            bit_base: 1000,
            bit_limit: 1900,
            scratch_bit: 1999,
            width: 49,
        }
    }

    /// Production standalone `N = 256` (`P = p_secp256k1`, `Q = 627`, `max_q = 626`, `e = 18`).
    pub fn n256_e18_627() -> Self {
        // c_p = 2^32 + 977 = 2^32 + 1024 - 64 + 16 + 1
        // c_p - 1 = 2^32 + 976 = 2^32 + 1024 - 64 + 16
        // P = 2^256 - 2^32 - 2^10 + 2^6 - 2^4 - 1
        let p = Self {
            n: 256,
            r_lim: 129,
            v_lim: 127,
            c_p: (1u64 << 32) + 977,
            c_naf: vec![(32, false), (10, false), (6, true), (4, false), (0, false)],
            cm1_naf: vec![(32, false), (10, false), (6, true), (4, false)],
            p_naf: vec![
                (256, false),
                (32, true),
                (10, true),
                (6, false),
                (4, true),
                (0, true),
            ],
            r_lanes: (0..256).collect(),
            p_lanes: (256..494).collect(),
            v_lanes: B_V_LANES_E18_627.to_vec(),
            sig_lane: 503,
            h_lanes: H_LANES_627,
            bit_base: 62552,
            bit_limit: 63998,
            scratch_bit: 63999,
            width: 627,
        };
        p.assert_disjoint();
        p
    }

    pub fn assert_disjoint(&self) {
        let mut seen = vec![false; self.width];
        let mut mark = |q: u16| {
            let i = q as usize;
            assert!(i < self.width, "lane {} >= width {}", q, self.width);
            assert!(!seen[i], "duplicate lane {}", q);
            seen[i] = true;
        };
        for &q in &self.r_lanes { mark(q); }
        for &q in &self.p_lanes { mark(q); }
        for &q in &self.v_lanes { mark(q); }
        mark(self.sig_lane);
        for &q in &self.h_lanes {
            if q != NONE {
                mark(q);
            }
        }
        assert!(seen.iter().all(|&x| x), "unassigned lane in 0..{}", self.width);
    }

    /// Number of walk levels `K = n - r_lim == v_lim`.
    pub fn levels(&self) -> usize {
        assert_eq!(self.n - self.r_lim, self.v_lim);
        self.v_lim
    }
}

/// Gate emitter supporting both direct streaming and capture/reverse of unitary sub-blocks.
pub struct Emit<'a> {
    sink: Option<&'a mut dyn FnMut(Row)>,
    buf: Vec<Row>,
    capturing: bool,
    pub width: usize,
}

impl<'a> Emit<'a> {
    pub fn streaming(sink: &'a mut dyn FnMut(Row), width: usize) -> Self {
        Self { sink: Some(sink), buf: Vec::new(), capturing: false, width }
    }

    pub fn buffered(width: usize) -> Self {
        Self { sink: None, buf: Vec::new(), capturing: true, width }
    }

    pub fn into_rows(self) -> Vec<Row> {
        self.buf
    }

    pub fn ops_count(&self) -> usize {
        self.buf.len()
    }

    #[inline]
    pub fn push(&mut self, r: Row) {
        debug_assert!(match r[0] {
            OP_CCX => (r[1] as usize) < self.width && (r[2] as usize) < self.width && (r[3] as usize) < self.width
                && r[1] != r[2] && r[1] != r[3] && r[2] != r[3],
            OP_CX | OP_CZ => (r[1] as usize) < self.width && (r[2] as usize) < self.width && r[1] != r[2],
            OP_X | OP_Z | OP_HMR => (r[1] as usize) < self.width,
            _ => true,
        }, "invalid row {:?}", r);
        if self.capturing {
            self.buf.push(r);
        } else if let Some(ref mut s) = self.sink {
            s(r);
        }
    }

    #[inline] pub fn x(&mut self, q: u16) { self.push([OP_X, q, NONE, NONE]); }
    #[inline] pub fn xs(&mut self, qs: &[u16]) { for &q in qs { self.x(q); } }
    #[inline] pub fn z(&mut self, q: u16) { self.push([OP_Z, q, NONE, NONE]); }
    #[inline] pub fn z_c(&mut self, q: u16, b: u16) { self.push([OP_Z, q, b, NONE]); }
    #[inline] pub fn cx(&mut self, c: u16, t: u16) { self.push([OP_CX, c, t, NONE]); }
    #[inline] pub fn cz(&mut self, a: u16, b: u16) { self.push([OP_CZ, a, b, NONE]); }
    #[inline] pub fn cz_c(&mut self, a: u16, b: u16, bit: u16) { self.push([OP_CZ, a, b, bit]); }
    #[inline] pub fn ccx(&mut self, a: u16, b: u16, t: u16) { self.push([OP_CCX, a, b, t]); }
    #[inline] pub fn hmr(&mut self, q: u16, b: u16) { self.push([OP_HMR, q, b, NONE]); }
    #[inline] pub fn bstore0(&mut self, b: u16) { self.push([OP_BIT_STORE0, b, NONE, NONE]); }
    #[inline] pub fn push_cond(&mut self, b: u16) { self.push([OP_PUSH_COND, b, NONE, NONE]); }
    #[inline] pub fn pop_cond(&mut self) { self.push([OP_POP_COND, NONE, NONE, NONE]); }

    /// Capture a unitary sub-block so it can be played forward and/or in exact reverse.
    pub fn capture<F: FnOnce(&mut Emit)>(&self, f: F) -> Vec<Row> {
        let mut sub = Emit::buffered(self.width);
        f(&mut sub);
        sub.into_rows()
    }

    pub fn play(&mut self, rows: &[Row]) {
        for &r in rows {
            self.push(r);
        }
    }

    /// Replay a self-inverse unitary block (`X, Z, CX, CZ, CCX`) in exact reverse.
    pub fn play_rev(&mut self, rows: &[Row]) {
        for &r in rows.iter().rev() {
            debug_assert!(
                matches!(r[0], OP_X | OP_Z | OP_CX | OP_CZ | OP_CCX),
                "cannot play_rev non-unitary op {:?}",
                r
            );
            self.push(r);
        }
    }

    /// Execute `f` in exact reverse (unitary blocks only).
    pub fn reverse<F: FnOnce(&mut Emit)>(&mut self, f: F) {
        let rows = self.capture(f);
        self.play_rev(&rows);
    }

    /// Multi-controlled NOT using borrowed dirty qubits (`4*(k-2)` CCX for `k >= 3`).
    pub fn mcx_dirty(&mut self, ctrls: &[u16], tgt: u16, dirty: &[u16]) {
        match ctrls.len() {
            0 => self.x(tgt),
            1 => self.cx(ctrls[0], tgt),
            2 => self.ccx(ctrls[0], ctrls[1], tgt),
            k => {
                let need = k - 2;
                let mut b: Vec<u16> = Vec::with_capacity(need);
                for &q in dirty {
                    if q != tgt && !ctrls.contains(&q) {
                        b.push(q);
                        if b.len() == need {
                            break;
                        }
                    }
                }
                if b.len() < need {
                    // Barenco half-split using 1 dirty loan `a`: works for arbitrary `k` with >= 1 dirty loan!
                    assert!(!b.is_empty(), "mcx_dirty: need >= 1 dirty loan for k={}", k);
                    let a = b[0];
                    let m1 = k / 2;
                    let c1 = &ctrls[..m1];
                    let mut c2 = Vec::with_capacity(k - m1 + 1);
                    c2.extend_from_slice(&ctrls[m1..]);
                    c2.push(a);
                    let mut d1 = Vec::with_capacity(dirty.len() + k - m1 + 1);
                    d1.extend_from_slice(dirty);
                    d1.extend_from_slice(&ctrls[m1..]);
                    d1.push(tgt);
                    let mut d2 = Vec::with_capacity(dirty.len() + m1);
                    d2.extend_from_slice(dirty);
                    d2.extend_from_slice(c1);
                    self.mcx_dirty(&c2, tgt, &d2);
                    self.mcx_dirty(c1, a, &d1);
                    self.mcx_dirty(&c2, tgt, &d2);
                    self.mcx_dirty(c1, a, &d1);
                    return;
                }
                for pass in 0..2 {
                    if pass == 0 {
                        self.ccx(ctrls[0], ctrls[1], b[0]);
                    }
                    for i in 1..need {
                        self.ccx(ctrls[i + 1], b[i - 1], b[i]);
                    }
                    self.ccx(ctrls[k - 1], b[need - 1], tgt);
                    for i in (1..need).rev() {
                        self.ccx(ctrls[i + 1], b[i - 1], b[i]);
                    }
                    if pass == 0 {
                        self.ccx(ctrls[0], ctrls[1], b[0]);
                    }
                }
            }
        }
    }

    /// Controlled swap (`1` CCX for 1 ctrl, `4` CCX for 2 ctrls).
    pub fn cswap(&mut self, ctrls: &[u16], a: u16, b: u16, dirty: &[u16]) {
        if a == b {
            return;
        }
        self.cx(a, b);
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        cc.push(b);
        self.mcx_dirty(&cc, a, dirty);
        self.cx(a, b);
    }

    /// Cyclic left rotation of `reg` by `shift` (`reg'[ (i + shift) % len ] = reg[i]`) via 2 reflections.
    /// For `ctrls.len() >= 2` and `len >= 4`, uses the 1-dirty-bit involution trick (2x fewer CCX for k=2, 4x for k=3, 2x fewer CX)!
    pub fn crot_left(&mut self, ctrls: &[u16], reg: &[u16], shift: usize, dirty: &[u16]) {
        let len = reg.len();
        if len <= 1 {
            return;
        }
        let s = shift % len;
        if s == 0 {
            return;
        }
        if ctrls.len() >= 2 && len >= 4 {
            if let Some(&tmp) = dirty.iter().find(|&&q| !ctrls.contains(&q) && !reg.contains(&q)) {
                let mut d_mcx: Vec<u16> = Vec::with_capacity(dirty.len() + len);
                for &q in dirty {
                    if q != tmp {
                        d_mcx.push(q);
                    }
                }
                d_mcx.extend_from_slice(reg);
                for &a0 in &[len - 1, (len + s - 1) % len] {
                    for i in 0..len {
                        let j = (a0 + len - i) % len;
                        if i < j {
                            self.cx(reg[i], reg[j]);
                        }
                    }
                    for i in 0..len {
                        let j = (a0 + len - i) % len;
                        if i < j {
                            self.ccx(tmp, reg[j], reg[i]);
                        }
                    }
                    self.mcx_dirty(ctrls, tmp, &d_mcx);
                    for i in 0..len {
                        let j = (a0 + len - i) % len;
                        if i < j {
                            self.ccx(tmp, reg[j], reg[i]);
                        }
                    }
                    self.mcx_dirty(ctrls, tmp, &d_mcx);
                    for i in 0..len {
                        let j = (a0 + len - i) % len;
                        if i < j {
                            self.cx(reg[i], reg[j]);
                        }
                    }
                }
                return;
            }
        }
        let mut reflect = |a0: usize| {
            for i in 0..len {
                let j = (a0 + len - i) % len;
                if i < j {
                    self.cswap(ctrls, reg[i], reg[j], dirty);
                }
            }
        };
        reflect(len - 1);
        reflect((len + s - 1) % len);
    }

    /// Cyclic right rotation of `reg` by `shift` (`reg'[i] = reg[(i + shift) % len]`).
    pub fn crot_right(&mut self, ctrls: &[u16], reg: &[u16], shift: usize, dirty: &[u16]) {
        let len = reg.len();
        if len <= 1 {
            return;
        }
        let s = shift % len;
        if s == 0 {
            return;
        }
        self.crot_left(ctrls, reg, len - s, dirty);
    }

    // Consecutive rotations meet on the same reflection axis. The two
    // reflections fuse under the XOR of their selectors. When deriving
    // a selector, expose only the pairs incident to its zero test.
    fn reflected_shift(&mut self, reg:&[u16], tag:&[u16], first:usize,
                       left:bool, cc:&[u16], tmp:Option<u16>,
                       test:Option<(&[u16],&[u16])>, pool:&[u16]) {
        let n=reg.len();
        if n<2 {return;}
        let r:Vec<_>=if left {reg.iter().rev().copied().collect()} else {reg.to_vec()};
        let mut axis=n-1;
        let mut prev=None;
        let layer=|s:&mut Self,axis:usize,bit:u16,lo:usize,hi:usize,guard:&[u16]| {
            if lo>=hi {return;}
            let ctrl=[guard,&[bit]].concat();
            let flag=tmp.filter(|_| !guard.is_empty());
            if let Some(t)=flag { s.mcx_dirty(&ctrl,t,pool); }
            let c=flag.as_slice();
            for i in lo..hi {
                let j=(axis+n-i)%n;
                if i<j { s.cswap(if c.is_empty(){&ctrl}else{c},r[i],r[j],pool); }
            }
            if let Some(t)=flag { s.mcx_dirty(&ctrl,t,pool); }
        };
        for (j,&q) in tag.iter().enumerate().rev() {
            let h=1usize<<(j+first);
            if h>=n {continue;}
            let mut start=0;
            if let Some((enable,clean))=test {
                if let Some(p)=prev {
                    // The test observes these pairs only on the enabled
                    // sector. A second identical unguarded swap would
                    // fail to cancel when the new tag is dirty, so retain
                    // the ordinary guards on both sides.
                    layer(self,axis,p,0,h,cc);
                    start=h;
                }
                self.zero_test_hybrid(enable,&r[..h],q,clean,pool);
                layer(self,axis,q,0,start,cc);
            }
            if let Some(p)=prev {self.cx(p,q);}
            layer(self,axis,q,start,n,cc);
            if let Some(p)=prev {self.cx(p,q);}
            prev=Some(q);
            axis=(axis+n-h)%n;
        }
        if let Some(p)=prev {layer(self,axis,p,0,n,cc);}
    }

    pub fn barrel_rot_left(&mut self, extra_ctrl: &[u16], reg: &[u16], sh_reg: &[u16], dirty: &[u16]) {
        if extra_ctrl.is_empty() {
            self.reflected_shift(reg,sh_reg,0,true,&[],None,None,dirty);
        } else {
            for (i,&b) in sh_reg.iter().enumerate() {
                if 1<<i<reg.len() { self.crot_left(&[extra_ctrl,&[b]].concat(),reg,1<<i,dirty); }
            }
        }
    }

    pub fn barrel_rot_right(&mut self, extra_ctrl: &[u16], reg: &[u16], sh_reg: &[u16], dirty: &[u16]) {
        if extra_ctrl.is_empty() {
            self.reflected_shift(reg,sh_reg,0,false,&[],None,None,dirty);
        } else {
            for (i,&b) in sh_reg.iter().enumerate().rev() {
                if 1<<i<reg.len() { self.crot_right(&[extra_ctrl,&[b]].concat(),reg,1<<i,dirty); }
            }
        }
    }

    /// Zero-ancilla Takahashi in-place adder: `b <- (b + a) mod 2^n` (`2n - 1` CCX).
    pub fn add_mod(&mut self, a: &[u16], b: &[u16]) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        if n == 1 { self.cx(a[0], b[0]); return; }
        for i in 1..n { self.cx(a[i], b[i]); }
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 2 { self.ccx(b[i], a[i], a[i + 1]); }
        self.cx(a[n-1],b[n-1]);
        self.ccx(b[n-2],a[n-2],b[n-1]);
        for i in (1..n-1).rev() {
            self.cx(a[i], b[i]);
            self.ccx(b[i - 1], a[i - 1], a[i]);
        }
        for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
        for i in 0..n { self.cx(a[i], b[i]); }
    }

    /// Zero-ancilla Takahashi in-place subtractor: `b <- (b - a) mod 2^n`.
    pub fn sub_mod(&mut self, a: &[u16], b: &[u16]) {
        self.reverse(|e| e.add_mod(a, b));
    }

    /// Zero-ancilla Takahashi adder with carry-out: `(cout || b) <- b + a`.
    pub fn add_cout(&mut self, a: &[u16], b: &[u16], cout: u16) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        if n == 1 {
            self.ccx(a[0], b[0], cout);
            self.cx(a[0], b[0]);
            return;
        }
        for i in 1..n { self.cx(a[i], b[i]); }
        self.cx(a[n - 1], cout);
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        self.ccx(b[n - 1], a[n - 1], cout);
        for i in (1..n).rev() {
            self.cx(a[i], b[i]);
            self.ccx(b[i - 1], a[i - 1], a[i]);
        }
        for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
        for i in 0..n { self.cx(a[i], b[i]); }
    }

    pub fn sub_cout(&mut self, a: &[u16], b: &[u16], bout: u16) {
        self.reverse(|e| e.add_cout(a, b, bout));
    }

    /// Reserve one disjoint borrowed control plus any MCX scratch.
    fn pick_toggle_dirty(ctrls: &[u16], a: &[u16], b: &[u16], excl: &[u16], dirty: &[u16]) -> Option<(u16, Vec<u16>)> {
        if ctrls.len() < 2 || !OPT_ALT_TOGGLE_ADD.load(Ordering::Relaxed) {
            return None;
        }
        let td = dirty.iter().copied().find(|&q| {
            !ctrls.contains(&q) && !a.contains(&q) && !b.contains(&q) && !excl.contains(&q)
        })?;
        if ctrls.len() == 2 {
            return Some((td, Vec::new()));
        }
        let d_mcx: Vec<u16> = dirty
            .iter()
            .copied()
            .filter(|&q| q != td && !ctrls.contains(&q) && !a.contains(&q) && !b.contains(&q) && !excl.contains(&q))
            .collect();
        if d_mcx.len() >= ctrls.len() - 2 {
            Some((td, d_mcx))
        } else {
            None
        }
    }

    // Each rung toggles by a longer prefix AND. The lower rungs may
    // stay changed until the matching palindrome after the sum writes.
    fn toggle_dirty_ctrl(&mut self, ctrls: &[u16], td: u16, d_mcx: &[u16]) {
        let last = ctrls.len() - 2;
        let rung = |i| if i == last { td } else { d_mcx[i] };
        for i in (1..=last).rev() { self.ccx(ctrls[i+1], rung(i-1), rung(i)); }
        self.ccx(ctrls[0], ctrls[1], rung(0));
        for i in 1..=last { self.ccx(ctrls[i+1], rung(i-1), rung(i)); }
    }

    /// Finish the sum with two toggles independent of word length.
    /// At the peak, mask b[i] by d & !a[i]. This preserves b[i] & a[i]
    /// until its carry has been erased. The second pass uses d XOR enable.
    fn finish_borrowed_sum(&mut self, ctrls: &[u16], a: &[u16], b: &[u16],
                            td: u16, scratch: &[u16], tap: Option<u16>) {
        let n = a.len();
        for i in 0..n {
            self.ccx(td, a[i], b[i]);
            self.cx(td, b[i]);
        }
        self.toggle_dirty_ctrl(ctrls, td, scratch);
        for i in (0..n).rev() {
            self.ccx(td, a[i], b[i]);
            if i != 0 { self.ccx(b[i - 1], a[i - 1], a[i]); }
        }
        for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
        if let Some(q) = tap { self.ccx(td, a[n - 1], q); }
        self.toggle_dirty_ctrl(ctrls, td, scratch);
        if let Some(q) = tap { self.ccx(td, a[n - 1], q); }
        for &q in b { self.cx(td, q); }
    }

    /// Zero-ancilla controlled Takahashi adder: `if all(ctrls): b <- (b + a) mod 2^n`.
    pub fn cadd_mod(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], dirty: &[u16]) {
        if ctrls.is_empty() {
            self.add_mod(a, b);
            return;
        }
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        if n == 1 {
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
            return;
        }
        let alt = Self::pick_toggle_dirty(ctrls, a, b, &[], dirty);
        for i in 1..n { self.cx(a[i], b[i]); }
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        if let Some((td, ref d_mcx)) = alt {
            self.finish_borrowed_sum(ctrls, a, b, td, d_mcx, None);
        } else {
            for i in (1..n).rev() {
                cc.clear();
                cc.extend_from_slice(ctrls);
                cc.push(a[i]);
                self.mcx_dirty(&cc, b[i], dirty);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
        }
        for i in 1..n { self.cx(a[i], b[i]); }
    }

    pub fn csub_mod(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], dirty: &[u16]) {
        self.reverse(|e| e.cadd_mod(ctrls, a, b, dirty));
    }

    /// Zero-ancilla controlled Takahashi adder with carry-out: `if all(ctrls): (cout || b) += a`.
    pub fn cadd_cout(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], cout: u16, dirty: &[u16]) {
        if ctrls.is_empty() {
            self.add_cout(a, b, cout);
            return;
        }
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        if n == 1 {
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, cout, dirty);
            cc.pop();
            self.mcx_dirty(&cc, b[0], dirty);
            return;
        }
        let alt = Self::pick_toggle_dirty(ctrls, a, b, &[cout], dirty);
        for i in 1..n { self.cx(a[i], b[i]); }
        cc.extend_from_slice(ctrls);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        if let Some((td, ref d_mcx)) = alt {
            self.finish_borrowed_sum(ctrls, a, b, td, d_mcx, None);
        } else {
            for i in (1..n).rev() {
                cc.clear();
                cc.extend_from_slice(ctrls);
                cc.push(a[i]);
                self.mcx_dirty(&cc, b[i], dirty);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
        }
        for i in 1..n { self.cx(a[i], b[i]); }
    }

    pub fn csub_cout(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], bout: u16, dirty: &[u16]) {
        self.reverse(|e| e.cadd_cout(ctrls, a, b, bout, dirty));
    }

    /// Zero-ancilla controlled Takahashi adder with `sel`-gated 1-bit carry-out:
    /// `if all(ctrls): b <- (b + a) mod 2^n`, and `if all(ctrls) && sel: cout ^= carry_out(a + b)`.
    // Variant with a known low one for the parity accumulator.
    pub fn odd_cadd_cout_sel(&mut self, ctrls: &[u16], sel: u16, a: &[u16], b: &[u16], cout: u16, dirty: &[u16]) {
        let n = a.len();
        assert_eq!(n, b.len());
        assert_eq!(n,127);
        let mut cc = Vec::with_capacity(ctrls.len() + 3);
        assert!(ctrls.len()<=1);
        for i in 1..n { self.cx(a[i], b[i]); }
        cc.extend_from_slice(ctrls);
        cc.push(sel);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { if i==0 {self.cx(b[i],a[i+1]);} else {self.ccx(b[i], a[i], a[i + 1]);} }
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(sel);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        {
            for i in (1..n).rev() {
                cc.clear();
                cc.extend_from_slice(ctrls);
                cc.push(a[i]);
                self.mcx_dirty(&cc, b[i], dirty);
                if i==1 {self.cx(b[0],a[i]);} else {self.ccx(b[i - 1], a[i - 1], a[i]);}
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            cc.clear();
            cc.extend_from_slice(ctrls);
            self.mcx_dirty(&cc, b[0], dirty);
        }
        for i in 1..n { self.cx(a[i], b[i]); }
    }
    pub fn cadd_cout_sel(&mut self, ctrls: &[u16], sel: u16, a: &[u16], b: &[u16], cout: u16, dirty: &[u16]) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        let mut cc = Vec::with_capacity(ctrls.len() + 3);
        if n == 1 {
            cc.extend_from_slice(ctrls);
            cc.push(sel);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, cout, dirty);
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
            return;
        }
        let alt = Self::pick_toggle_dirty(ctrls, a, b, &[cout, sel], dirty);
        for i in 1..n { self.cx(a[i], b[i]); }
        cc.extend_from_slice(ctrls);
        cc.push(sel);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(sel);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        if let Some((td, ref d_mcx)) = alt {
            self.finish_borrowed_sum(ctrls, a, b, td, d_mcx, None);
        } else {
            for i in (1..n).rev() {
                cc.clear();
                cc.extend_from_slice(ctrls);
                cc.push(a[i]);
                self.mcx_dirty(&cc, b[i], dirty);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
        }
        for i in 1..n { self.cx(a[i], b[i]); }
    }

    pub fn csub_cout_sel(&mut self, ctrls: &[u16], sel: u16, a: &[u16], b: &[u16], bout: u16, dirty: &[u16]) {
        self.reverse(|e| e.cadd_cout_sel(ctrls, sel, a, b, bout, dirty));
    }

    /// Zero-ancilla controlled Takahashi adder fusing `sel == 0` (`cadd_cout` into `c1`, `c0` untouched)
    /// and `sel == 1` (`cadd_cout2` into `(c1 || c0)`) into ONE single adder!
    pub fn cadd_cout_sel2(&mut self, ctrls: &[u16], sel: u16, a: &[u16], b: &[u16], c0: u16, c1: u16, dirty: &[u16]) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        let mut cc = Vec::with_capacity(ctrls.len() + 4);
        if n == 1 {
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, c1, dirty);
            self.x(c0);
            cc.push(sel);
            cc.push(c0);
            self.mcx_dirty(&cc, c1, dirty);
            self.x(c0);
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(sel);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, c0, dirty);
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
            return;
        }
        let alt = Self::pick_toggle_dirty(ctrls, a, b, &[c0, c1, sel], dirty);
        for i in 1..n { self.cx(a[i], b[i]); }
        // Half-update `c1` under `ctrls & (1 ^ (sel & !c0_before)) & a[n-1]`:
        cc.extend_from_slice(ctrls);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, c1, dirty);
        self.x(c0);
        cc.push(sel);
        cc.push(c0);
        self.mcx_dirty(&cc, c1, dirty);
        self.x(c0);
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        // Complete `c1` under `ctrls & (1 ^ (sel & !c0_before)) & b'[n-1] & a''[n-1]`:
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, c1, dirty);
        self.x(c0);
        cc.push(sel);
        cc.push(c0);
        self.mcx_dirty(&cc, c1, dirty);
        self.x(c0);
        // Half-update `c0` under `ctrls & sel & b'[n-1] & a''[n-1]`:
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(sel);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, c0, dirty);
        if let Some((td, ref d_mcx)) = alt {
            self.finish_borrowed_sum(ctrls, a, b, td, d_mcx, None);
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(sel);
            cc.push(a[n - 1]);
            self.mcx_dirty(&cc, c0, dirty);
        } else {
            for i in (1..n).rev() {
                cc.clear();
                cc.extend_from_slice(ctrls);
                cc.push(a[i]);
                self.mcx_dirty(&cc, b[i], dirty);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(sel);
            cc.push(a[n - 1]);
            self.mcx_dirty(&cc, c0, dirty);
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
        }
        for i in 1..n { self.cx(a[i], b[i]); }
    }

    /// Zero-ancilla controlled Takahashi adder with 2-bit carry-out:
    /// `if all(ctrls): (c1 || c0 || b) <- (c1 || c0 || b) + a (mod 2^{n + 2})`!
    /// Deletes BOTH `clt` calls in `csub_norm_div` / `cadd_norm_div` (`-40%` CCX / `-57%` ops on `divmod_inplace_norm`!).
    pub fn cadd_cout2(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], c0: u16, c1: u16, dirty: &[u16]) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        let mut cc = Vec::with_capacity(ctrls.len() + 3);
        if n == 1 {
            cc.extend_from_slice(ctrls);
            cc.push(c0);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, c1, dirty);
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, c0, dirty);
            cc.pop();
            self.mcx_dirty(&cc, b[0], dirty);
            return;
        }
        let alt = Self::pick_toggle_dirty(ctrls, a, b, &[c0, c1], dirty);
        for i in 1..n { self.cx(a[i], b[i]); }
        // Update `c1` using untouched `c0` (`c0_before`) + `a[n-1]` FIRST:
        cc.extend_from_slice(ctrls);
        cc.push(c0);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, c1, dirty);
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        // Complete `c1 ^= en & c0_before & carry_out(a + b)` BEFORE modifying `c0`!
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(c0);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, c1, dirty);
        // Half-update `c0 ^= en & (b'[n-1] & a''[n-1])` (will add `en & a[n-1]` once `a` is restored!)
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, c0, dirty);
        if let Some((td, ref d_mcx)) = alt {
            self.finish_borrowed_sum(ctrls, a, b, td, d_mcx, Some(c0));
        } else {
            for i in (1..n).rev() {
                cc.clear();
                cc.extend_from_slice(ctrls);
                cc.push(a[i]);
                self.mcx_dirty(&cc, b[i], dirty);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            // `a[0..n]` is now 100% restored: complete `c0 ^= en & a[n-1]` -> `c0 ^= en & carry_out(a + b)`!
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[n - 1]);
            self.mcx_dirty(&cc, c0, dirty);
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
        }
        for i in 1..n { self.cx(a[i], b[i]); }
    }

    pub fn csub_cout2(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], c0: u16, c1: u16, dirty: &[u16]) {
        self.reverse(|e| e.cadd_cout2(ctrls, a, b, c0, c1, dirty));
    }

    /// Exact midpoint-fused controlled Takahashi adder:
    /// Computes `cout ^= all(ctrls) & carry_out(a + b)` at the Takahashi carry peak, invokes `mid_fn(self)`
    /// (which must not modify `ctrls`, `a`, `b`, or `cout`, and must be identity when `all(ctrls) == 0`),
    /// uncomputes `cout` back to its entry value in O(1) CCX (DELETING `clt` completely!), and finishes `b <- b + en * a`.
    pub fn cadd_cout_with_mid<F: FnOnce(&mut Self)>(
        &mut self,
        ctrls: &[u16],
        a: &[u16],
        b: &[u16],
        cout: u16,
        dirty: &[u16],
        mid_fn: F,
    ) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 {
            return;
        }
        if ctrls.is_empty() {
            if n == 1 {
                self.ccx(a[0], b[0], cout);
                mid_fn(self);
                self.ccx(a[0], b[0], cout);
                self.cx(a[0], b[0]);
                return;
            }
            for i in 1..n { self.cx(a[i], b[i]); }
            self.cx(a[n - 1], cout);
            for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
            for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
            self.ccx(b[n - 1], a[n - 1], cout);
            mid_fn(self);
            self.ccx(b[n - 1], a[n - 1], cout);
            for i in (1..n).rev() {
                self.cx(a[i], b[i]);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            self.cx(a[n - 1], cout);
            for i in 0..n { self.cx(a[i], b[i]); }
            return;
        }
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        if n == 1 {
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, cout, dirty);
            mid_fn(self);
            self.mcx_dirty(&cc, cout, dirty);
            cc.pop();
            self.mcx_dirty(&cc, b[0], dirty);
            return;
        }
        let alt = Self::pick_toggle_dirty(ctrls, a, b, &[cout], dirty);
        for i in 1..n { self.cx(a[i], b[i]); }
        cc.extend_from_slice(ctrls);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        mid_fn(self);
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(b[n - 1]);
        cc.push(a[n - 1]);
        self.mcx_dirty(&cc, cout, dirty);
        if let Some((td, ref d_mcx)) = alt {
            self.finish_borrowed_sum(ctrls, a, b, td, d_mcx, Some(cout));
        } else {
            for i in (1..n).rev() {
                cc.clear();
                cc.extend_from_slice(ctrls);
                cc.push(a[i]);
                self.mcx_dirty(&cc, b[i], dirty);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[n - 1]);
            self.mcx_dirty(&cc, cout, dirty);
            cc.clear();
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            self.mcx_dirty(&cc, b[0], dirty);
        }
        for i in 1..n { self.cx(a[i], b[i]); }
    }

    /// Exact midpoint-fused controlled Takahashi subtractor (exact adjoint of `cadd_cout_with_mid`):
    /// `bout ^= all(ctrls) & borrow_out(b - a)` at midpoint, runs `mid_fn(self)`, restores `bout`, finishes `b <- b - en * a`.
    pub fn csub_cout_with_mid<F: FnOnce(&mut Emit)>(
        &mut self,
        ctrls: &[u16],
        a: &[u16],
        b: &[u16],
        bout: u16,
        dirty: &[u16],
        mid_fn: F,
    ) {
        self.reverse(|e| e.cadd_cout_with_mid(ctrls, a, b, bout, dirty, |m| m.reverse(mid_fn)));
    }

    /// Exact 100%-unitary 0-Hmr 1-clean midpoint-fused controlled Takahashi adder (`ctrls = &[ctrl]`):
    /// - Persistent `t1_opt = Some(t1)` (disjoint from `mid_fn`): replaces the two 4-CCX dirty 3-ctrl peaks
    ///   with `ccx(b[n-1], a[n-1], t1); ccx(ctrl, t1, cout); mid_fn; ccx(ctrl, t1, cout); ccx(b[n-1], a[n-1], t1)`
    ///   (`3n + 4` CCX, saving `4` CCX at `0` Hmr!).
    /// - Transient `tmp_t1_opt = Some(t1)` (`t1` restored to `0` before `mid_fn`): `3n + 6` CCX (`-2` CCX at `0` Hmr!).
    #[allow(clippy::too_many_arguments)]
    pub fn cadd_cout_with_mid_clean1<F: FnOnce(&mut Self)>(
        &mut self,
        ctrl: u16,
        a: &[u16],
        b: &[u16],
        cout: u16,
        t1_opt: Option<u16>,
        tmp_t1_opt: Option<u16>,
        dirty: &[u16],
        mid_fn: F,
    ) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 {
            return;
        }
        let use_t1 = OPT_MAC_CAND.load(Ordering::Relaxed);
        if n == 1 {
            if let Some(t1) = t1_opt.filter(|_| use_t1) {
                self.ccx(a[0], b[0], t1);
                self.ccx(ctrl, t1, cout);
                mid_fn(self);
                self.ccx(ctrl, t1, cout);
                self.ccx(a[0], b[0], t1);
                self.ccx(ctrl, a[0], b[0]);
                return;
            }
            if let Some(t1) = tmp_t1_opt.filter(|_| use_t1) {
                self.ccx(a[0], b[0], t1);
                self.ccx(ctrl, t1, cout);
                self.ccx(a[0], b[0], t1);
                mid_fn(self);
                self.ccx(a[0], b[0], t1);
                self.ccx(ctrl, t1, cout);
                self.ccx(a[0], b[0], t1);
                self.ccx(ctrl, a[0], b[0]);
                return;
            }
            self.cadd_cout_with_mid(&[ctrl], a, b, cout, dirty, mid_fn);
            return;
        }
        if let Some(t1) = t1_opt.filter(|_| use_t1) {
            for i in 1..n { self.cx(a[i], b[i]); }
            self.ccx(ctrl, a[n - 1], cout);
            for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
            for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
            self.ccx(b[n - 1], a[n - 1], t1);
            self.ccx(ctrl, t1, cout);
            mid_fn(self);
            self.ccx(ctrl, t1, cout);
            self.ccx(b[n - 1], a[n - 1], t1);
            for i in (1..n).rev() {
                self.ccx(ctrl, a[i], b[i]);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            self.ccx(ctrl, a[n - 1], cout);
            self.ccx(ctrl, a[0], b[0]);
            for i in 1..n { self.cx(a[i], b[i]); }
            return;
        }
        if let Some(t1) = tmp_t1_opt.filter(|_| use_t1) {
            for i in 1..n { self.cx(a[i], b[i]); }
            self.ccx(ctrl, a[n - 1], cout);
            for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
            for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
            self.ccx(b[n - 1], a[n - 1], t1);
            self.ccx(ctrl, t1, cout);
            self.ccx(b[n - 1], a[n - 1], t1);
            mid_fn(self);
            self.ccx(b[n - 1], a[n - 1], t1);
            self.ccx(ctrl, t1, cout);
            self.ccx(b[n - 1], a[n - 1], t1);
            for i in (1..n).rev() {
                self.ccx(ctrl, a[i], b[i]);
                self.ccx(b[i - 1], a[i - 1], a[i]);
            }
            for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
            self.ccx(ctrl, a[n - 1], cout);
            self.ccx(ctrl, a[0], b[0]);
            for i in 1..n { self.cx(a[i], b[i]); }
            return;
        }
        self.cadd_cout_with_mid(&[ctrl], a, b, cout, dirty, mid_fn);
    }

    /// Exact 100%-unitary 0-Hmr 1-clean midpoint-fused controlled subtractor (`b - a = ~((~b) + a)`).
    #[allow(clippy::too_many_arguments)]
    pub fn csub_cout_with_mid_clean1<F: FnOnce(&mut Emit)>(
        &mut self,
        ctrl: u16,
        a: &[u16],
        b: &[u16],
        bout: u16,
        t1_opt: Option<u16>,
        tmp_t1_opt: Option<u16>,
        dirty: &[u16],
        mid_fn: F,
    ) {
        if a.is_empty() {
            return;
        }
        let will_accel = OPT_MAC_CAND.load(Ordering::Relaxed) && (t1_opt.is_some() || tmp_t1_opt.is_some());
        if !will_accel {
            self.csub_cout_with_mid(&[ctrl], a, b, bout, dirty, mid_fn);
            return;
        }
        self.xs(b);
        self.cadd_cout_with_mid_clean1(ctrl, a, b, bout, t1_opt, tmp_t1_opt, dirty, mid_fn);
        self.xs(b);
    }

    /// Zero-ancilla unsigned comparator: `tgt ^= all(ctrls) & [a < b]` (`2n` CCX).
    pub fn clt(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], tgt: u16, dirty: &[u16]) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        // carry_out(b + (~a)) == 1 <=> b + (2^n - 1 - a) >= 2^n <=> b > a <=> a < b.
        self.xs(a);
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        if n == 1 {
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, tgt, dirty);
            self.xs(a);
            return;
        }
        for i in 1..n { self.cx(b[i], a[i]); }
        cc.extend_from_slice(ctrls);
        cc.push(b[n - 1]);
        self.mcx_dirty(&cc, tgt, dirty);
        for i in (1..n - 1).rev() { self.cx(b[i], b[i + 1]); }
        for i in 0..n - 1 { self.ccx(a[i], b[i], b[i + 1]); }
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(a[n - 1]);
        cc.push(b[n - 1]);
        self.mcx_dirty(&cc, tgt, dirty);
        // Uncompute forward carry chain without modifying a or b
        for i in (1..n).rev() { self.ccx(a[i - 1], b[i - 1], b[i]); }
        for i in 1..n - 1 { self.cx(b[i], b[i + 1]); }
        for i in 1..n { self.cx(b[i], a[i]); }
        self.xs(a);
    }

    /// `tgt ^= all(ctrls) & [a >= b]`.
    pub fn cge(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], tgt: u16, dirty: &[u16]) {
        self.mcx_dirty(ctrls, tgt, dirty);
        self.clt(ctrls, a, b, tgt, dirty);
    }

    /// Fused single-carry-chain comparator:
    /// `tgt ^= all(ctrls) & (!m_top | (m_top & (h1 ^ h1_inv))) & [a < b]`.
    /// Shares ONE Takahashi borrow chain across both `m_top == 0` and `m_top == 1` branches!
    #[allow(clippy::too_many_arguments)]
    pub fn clt_sel_mtop(
        &mut self,
        ctrls: &[u16],
        m_top: u16,
        h1: u16,
        h1_inv: bool,
        a: &[u16],
        b: &[u16],
        tgt: u16,
        dirty: &[u16],
    ) {
        let n = a.len();
        assert_eq!(n, b.len());
        if n == 0 { return; }
        let flip_h1 = !h1_inv; // `h1_inv == false`: `1 ^ (m_top & !h1)`; `h1_inv == true`: `1 ^ (m_top & h1)`.
        self.xs(a);
        let mut cc = Vec::with_capacity(ctrls.len() + 4);
        if n == 1 {
            cc.extend_from_slice(ctrls);
            cc.push(a[0]);
            cc.push(b[0]);
            self.mcx_dirty(&cc, tgt, dirty);
            if flip_h1 { self.x(h1); }
            cc.push(m_top);
            cc.push(h1);
            self.mcx_dirty(&cc, tgt, dirty);
            if flip_h1 { self.x(h1); }
            self.xs(a);
            return;
        }
        for i in 1..n { self.cx(b[i], a[i]); }
        cc.extend_from_slice(ctrls);
        cc.push(b[n - 1]);
        self.mcx_dirty(&cc, tgt, dirty);
        if flip_h1 { self.x(h1); }
        cc.push(m_top);
        cc.push(h1);
        self.mcx_dirty(&cc, tgt, dirty);
        if flip_h1 { self.x(h1); }
        for i in (1..n - 1).rev() { self.cx(b[i], b[i + 1]); }
        for i in 0..n - 1 { self.ccx(a[i], b[i], b[i + 1]); }
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(a[n - 1]);
        cc.push(b[n - 1]);
        self.mcx_dirty(&cc, tgt, dirty);
        if flip_h1 { self.x(h1); }
        cc.push(m_top);
        cc.push(h1);
        self.mcx_dirty(&cc, tgt, dirty);
        if flip_h1 { self.x(h1); }
        for i in (1..n).rev() { self.ccx(a[i - 1], b[i - 1], b[i]); }
        for i in 1..n - 1 { self.cx(b[i], b[i + 1]); }
        for i in 1..n { self.cx(b[i], a[i]); }
        self.xs(a);
    }

    /// Hybrid multi-controlled X using up to `ctrls.len() - 2` CLEAN ancillas (`2*k - 3` CCX when full,
    /// saving `2 * clean.len()` CCX vs `mcx_dirty`!). `clean` must be `0` and disjoint from `ctrls, tgt`.
    pub fn mcx_hybrid(&mut self, ctrls: &[u16], tgt: u16, clean: &[u16], dirty: &[u16]) {
        let k = ctrls.len();
        if k <= 2 || clean.is_empty() {
            self.mcx_dirty(ctrls, tgt, dirty);
            return;
        }
        if clean.len() < k - 2 {
            // Exact 1-clean-ancilla MCX reduction: peel clean[1..] with 0 X, then kg_schedule(k_rem) on clean[0] (2k - 3 CCX).
            let peel = clean.len() - 1;
            if peel > 0 {
                self.ccx(ctrls[0], ctrls[1], clean[1]);
                for i in 1..peel {
                    self.ccx(clean[i], ctrls[i + 1], clean[i + 1]);
                }
            }
            let k_rem = k - peel;
            let (ops, rest) = crate::point_add::walkscan_vm::kg_schedule(k_rem);
            let mut ln = Vec::with_capacity(k_rem + 1);
            ln.push(clean[0]);
            if peel > 0 {
                ln.push(clean[peel]);
                ln.extend_from_slice(&ctrls[peel + 1..]);
            } else {
                ln.extend_from_slice(ctrls);
            }
            for &(t, x, y) in ops.iter() {
                self.ccx(ln[x], ln[y], ln[t]);
                if t != 0 { self.x(ln[t]); }
            }
            self.ccx(ln[rest.0], ln[rest.1], tgt);
            for &(t, x, y) in ops.iter().rev() {
                if t != 0 { self.x(ln[t]); }
                self.ccx(ln[x], ln[y], ln[t]);
            }
            if peel > 0 {
                for i in (1..peel).rev() {
                    self.ccx(clean[i], ctrls[i + 1], clean[i + 1]);
                }
                self.ccx(ctrls[0], ctrls[1], clean[1]);
            }
            return;
        }
        let use_c = clean.len().min(k - 2);
        self.ccx(ctrls[0], ctrls[1], clean[0]);
        for i in 1..use_c {
            self.ccx(clean[i - 1], ctrls[i + 1], clean[i]);
        }
        let mut rem_c = Vec::with_capacity(k - use_c);
        rem_c.push(clean[use_c - 1]);
        rem_c.extend_from_slice(&ctrls[use_c + 1..]);
        if rem_c.len() == 2 {
            self.ccx(rem_c[0], rem_c[1], tgt);
        } else {
            let mut d_ext = Vec::with_capacity(dirty.len() + use_c + 1);
            d_ext.extend_from_slice(dirty);
            d_ext.extend_from_slice(&ctrls[..use_c + 1]);
            self.mcx_dirty(&rem_c, tgt, &d_ext);
        }
        for i in (1..use_c).rev() {
            self.ccx(clean[i - 1], ctrls[i + 1], clean[i]);
        }
        self.ccx(ctrls[0], ctrls[1], clean[0]);
    }

    /// `tgt ^= all(ctrls) & [reg == 0]`.
    pub fn zero_test(&mut self, ctrls: &[u16], reg: &[u16], tgt: u16, dirty: &[u16]) {
        self.xs(reg);
        let mut cc = Vec::with_capacity(ctrls.len() + reg.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(reg);
        self.mcx_dirty(&cc, tgt, dirty);
        self.xs(reg);
    }

    /// `tgt ^= all(ctrls) & [reg == 0]` accelerated by `clean` ancillas via `mcx_hybrid`.
    pub fn zero_test_hybrid(&mut self, ctrls: &[u16], reg: &[u16], tgt: u16, clean: &[u16], dirty: &[u16]) {
        self.xs(reg);
        let mut cc = Vec::with_capacity(ctrls.len() + reg.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(reg);
        self.mcx_hybrid(&cc, tgt, clean, dirty);
        self.xs(reg);
    }

    /// `tgt ^= all(ctrls) & [reg != 0]`.
    pub fn nonzero_test(&mut self, ctrls: &[u16], reg: &[u16], tgt: u16, dirty: &[u16]) {
        self.mcx_dirty(ctrls, tgt, dirty);
        self.zero_test(ctrls, reg, tgt, dirty);
    }

    /// Zero-clean-ancilla dirty-loan decrement: `if all(ctrls): reg <- (reg - 1) mod 2^n`.
    /// Uses `reg.len()` dirty qubits from `dirty` (disjoint from `ctrls` and `reg`).
    pub fn cdec_dirty(&mut self, ctrls: &[u16], reg: &[u16], dirty: &[u16]) {
        let n = reg.len();
        if n == 0 { return; }
        if n == 1 {
            self.mcx_dirty(ctrls, reg[0], dirty);
            return;
        }
        // Pick `d_reg` of length `n` disjoint from `ctrls` and `reg` (and remaining `rest` for mcx loans)
        let mut d_reg: Vec<u16> = Vec::with_capacity(n);
        let mut rest: Vec<u16> = Vec::new();
        for &q in dirty {
            if !ctrls.contains(&q) && !reg.contains(&q) {
                if d_reg.len() < n {
                    d_reg.push(q);
                } else {
                    rest.push(q);
                }
            }
        }
        if d_reg.len() < n {
            // Exact zero-clean-ancilla half-split when `dirty` has `< n` loans (e.g. n = 256 with 238 passenger lanes):
            assert!(n >= 2, "cdec_dirty: need at least 1 dirty loan");
            let mid = n / 2;
            let (lo, hi) = reg.split_at(mid);
            let mut dirty_lo = Vec::with_capacity(dirty.len() + hi.len());
            dirty_lo.extend_from_slice(dirty);
            dirty_lo.extend_from_slice(hi);
            self.cdec_dirty(ctrls, lo, &dirty_lo);
            let mut ctrls_hi = Vec::with_capacity(ctrls.len() + lo.len());
            ctrls_hi.extend_from_slice(ctrls);
            ctrls_hi.extend_from_slice(lo);
            self.cdec_dirty(&ctrls_hi, hi, dirty);
            return;
        }
        // Only the difference of two dirty words is observable. Set the
        // dummy low and high digits to zero and inject the low borrow
        // directly into the first interior digit.
        let a = &d_reg;
        let b = reg;
        let spare = rest.len();
        rest.extend_from_slice(&a[1..]);
        rest.extend_from_slice(b);
        let mut work = a.clone();
        work.extend_from_slice(&rest[..spare]);
        if n == 2 {
            let mut cc = ctrls.to_vec();
            cc.push(b[0]);
            self.x(b[0]);
            self.mcx_dirty(&cc, b[1], &work);
            self.x(b[0]);
            self.mcx_dirty(ctrls, b[0], &work);
            return;
        }
        let low = |e: &mut Self| {
            if ctrls.len() < 2 {
                let mut cc = ctrls.to_vec();
                cc.push(b[0]);
                e.mcx_dirty(&cc, a[1], &[]);
            } else {
                e.ccx(a[0], b[0], a[1]);
            }
        };
        let edge = |e: &mut Self| {
            if ctrls.len() >= 2 {
                if spare >= ctrls.len()-2 {
                    e.toggle_dirty_ctrl(ctrls, a[0], &rest[..spare]);
                } else { e.mcx_dirty(ctrls, a[0], &rest); }
            }
        };
        for i in 1..n-1 { self.cx(a[i], b[i]); }
        for i in (1..n-2).rev() { self.cx(a[i], a[i+1]); }
        self.x(b[0]);
        low(self);
        edge(self);
        if ctrls.len() >= 2 { low(self); }
        self.cx(a[1], b[1]);
        for i in 2..n-1 {
            self.ccx(b[i-1], a[i-1], a[i]);
            self.cx(a[i], b[i]);
        }
        self.ccx(b[n-2], a[n-2], b[n-1]);
        for i in (1..n-2).rev() { self.ccx(b[i], a[i], a[i+1]); }
        low(self);
        edge(self);
        if ctrls.len() >= 2 { low(self); }
        self.x(b[0]);
        self.mcx_dirty(ctrls, b[0], &work);
        for i in 1..n-2 { self.ccx(b[i], a[i], a[i+1]); }
        self.ccx(b[n-2], a[n-2], b[n-1]);
        for i in (2..n-1).rev() {
            self.cx(a[i], b[i]);
            self.ccx(b[i-1], a[i-1], a[i]);
        }
        self.cx(a[1], b[1]);
        for i in 1..n-2 { self.cx(a[i], a[i+1]); }
        for i in 1..n-1 { self.cx(a[i], b[i]); }
    }

    pub fn cinc_dirty(&mut self, ctrls: &[u16], reg: &[u16], dirty: &[u16]) {
        self.reverse(|e| e.cdec_dirty(ctrls, reg, dirty));
    }

    /// Exact `4n` CCX 1-control dirty increment WITH carry-out:
    /// `if ctrl: reg <- (reg + 1) mod 2^n, cout ^= [reg_old == 2^n - 1]`.
    pub fn cinc_dirty_cout(&mut self, ctrl: u16, reg: &[u16], cout: u16, dirty: &[u16]) {
        let n = reg.len();
        if n >= 2 && dirty.iter().filter(|&&q| q != cout && !reg.contains(&q) && !(&[ctrl]).contains(&q)).take(n+1).count() > n {
            let wide = [reg, &[cout]].concat();
            self.cinc_dirty(&[ctrl], &wide, dirty);
            return;
        }
        if n == 0 {
            self.cx(ctrl, cout);
            return;
        }
        if n == 1 {
            self.ccx(ctrl, reg[0], cout);
            self.cx(ctrl, reg[0]);
            return;
        }
        let mut d_reg: Vec<u16> = Vec::with_capacity(n);
        for &q in dirty {
            if q != ctrl && q != cout && !reg.contains(&q) {
                d_reg.push(q);
                if d_reg.len() == n { break; }
            }
        }
        if d_reg.len() < n {
            let mut cc = Vec::with_capacity(n + 1);
            cc.push(ctrl);
            cc.extend_from_slice(reg);
            self.mcx_dirty(&cc, cout, dirty);
            self.cinc_dirty(&[ctrl], reg, dirty);
            return;
        }
        self.sub_cout(&d_reg, reg, cout);
        for &q in reg { self.cx(ctrl, q); }
        for &q in &d_reg { self.cx(ctrl, q); }
        self.add_cout(&d_reg, reg, cout);
        for &q in reg { self.cx(ctrl, q); }
        for &q in &d_reg { self.cx(ctrl, q); }
        self.cx(ctrl, cout);
    }

    /// Exact `4n` CCX 1-control dirty decrement WITH borrow-out:
    /// `if ctrl: reg <- (reg - 1) mod 2^n, bout ^= [reg_old == 0]`.
    pub fn cdec_dirty_bout(&mut self, ctrl: u16, reg: &[u16], bout: u16, dirty: &[u16]) {
        let n = reg.len();
        if n >= 2 && dirty.iter().filter(|&&q| q != bout && !reg.contains(&q) && !(&[ctrl]).contains(&q)).take(n+1).count() > n {
            let wide = [reg, &[bout]].concat();
            self.cdec_dirty(&[ctrl], &wide, dirty);
            return;
        }
        if n == 0 {
            self.cx(ctrl, bout);
            return;
        }
        if n == 1 {
            self.x(reg[0]);
            self.ccx(ctrl, reg[0], bout);
            self.x(reg[0]);
            self.cx(ctrl, reg[0]);
            return;
        }
        let mut d_reg: Vec<u16> = Vec::with_capacity(n);
        for &q in dirty {
            if q != ctrl && q != bout && !reg.contains(&q) {
                d_reg.push(q);
                if d_reg.len() == n { break; }
            }
        }
        if d_reg.len() < n {
            self.zero_test(&[ctrl], reg, bout, dirty);
            self.cdec_dirty(&[ctrl], reg, dirty);
            return;
        }
        self.add_cout(&d_reg, reg, bout);
        for &q in reg { self.cx(ctrl, q); }
        for &q in &d_reg { self.cx(ctrl, q); }
        self.sub_cout(&d_reg, reg, bout);
        for &q in reg { self.cx(ctrl, q); }
        for &q in &d_reg { self.cx(ctrl, q); }
        self.cx(ctrl, bout);
    }

    /// Exact `8n + 1` CCX 2-control (or `4n` CCX 1-control) dirty increment WITH carry-out:
    /// `if all(ctrls): reg <- (reg + 1) mod 2^n, cout ^= [reg_old == 2^n - 1]`.
    pub fn cinc_dirty_cout_multi(&mut self, ctrls: &[u16], reg: &[u16], cout: u16, dirty: &[u16]) {
        if ctrls.len() == 1 {
            self.cinc_dirty_cout(ctrls[0], reg, cout, dirty);
            return;
        }
        let n = reg.len();
        if n >= 2 && dirty.iter().filter(|&&q| q != cout && !reg.contains(&q) && !(ctrls).contains(&q)).take(n+1).count() > n {
            let wide = [reg, &[cout]].concat();
            self.cinc_dirty(ctrls, &wide, dirty);
            return;
        }
        if n == 0 {
            self.mcx_dirty(ctrls, cout, dirty);
            return;
        }
        if n == 1 {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(reg[0]);
            self.mcx_dirty(&cc, cout, dirty);
            self.mcx_dirty(ctrls, reg[0], dirty);
            return;
        }
        if ctrls.len() == 2 {
            let (c0, c1) = (ctrls[0], ctrls[1]);
            let mut d_reg: Vec<u16> = Vec::with_capacity(n);
            for &q in dirty {
                if q != c0 && q != c1 && q != cout && !reg.contains(&q) {
                    d_reg.push(q);
                    if d_reg.len() == n { break; }
                }
            }
            if d_reg.len() == n {
                self.sub_cout(&d_reg, reg, cout);
                for &q in reg { self.ccx(c0, c1, q); }
                for &q in &d_reg { self.ccx(c0, c1, q); }
                self.add_cout(&d_reg, reg, cout);
                for &q in reg { self.ccx(c0, c1, q); }
                for &q in &d_reg { self.ccx(c0, c1, q); }
                self.ccx(c0, c1, cout);
                return;
            }
        }
        let mut cc = Vec::with_capacity(ctrls.len() + n);
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(reg);
        self.mcx_dirty(&cc, cout, dirty);
        self.cinc_dirty(ctrls, reg, dirty);
    }

    /// Exact `8n + 1` CCX 2-control (or `4n` CCX 1-control) dirty decrement WITH borrow-out:
    /// `if all(ctrls): reg <- (reg - 1) mod 2^n, bout ^= [reg_old == 0]`.
    pub fn cdec_dirty_bout_multi(&mut self, ctrls: &[u16], reg: &[u16], bout: u16, dirty: &[u16]) {
        if ctrls.len() == 1 {
            self.cdec_dirty_bout(ctrls[0], reg, bout, dirty);
            return;
        }
        let n = reg.len();
        if n >= 2 && dirty.iter().filter(|&&q| q != bout && !reg.contains(&q) && !(ctrls).contains(&q)).take(n+1).count() > n {
            let wide = [reg, &[bout]].concat();
            self.cdec_dirty(ctrls, &wide, dirty);
            return;
        }
        if n == 0 {
            self.mcx_dirty(ctrls, bout, dirty);
            return;
        }
        if n == 1 {
            self.x(reg[0]);
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(reg[0]);
            self.mcx_dirty(&cc, bout, dirty);
            self.x(reg[0]);
            self.mcx_dirty(ctrls, reg[0], dirty);
            return;
        }
        if ctrls.len() == 2 {
            let (c0, c1) = (ctrls[0], ctrls[1]);
            let mut d_reg: Vec<u16> = Vec::with_capacity(n);
            for &q in dirty {
                if q != c0 && q != c1 && q != bout && !reg.contains(&q) {
                    d_reg.push(q);
                    if d_reg.len() == n { break; }
                }
            }
            if d_reg.len() == n {
                self.add_cout(&d_reg, reg, bout);
                for &q in reg { self.ccx(c0, c1, q); }
                for &q in &d_reg { self.ccx(c0, c1, q); }
                self.sub_cout(&d_reg, reg, bout);
                for &q in reg { self.ccx(c0, c1, q); }
                for &q in &d_reg { self.ccx(c0, c1, q); }
                self.ccx(c0, c1, bout);
                return;
            }
        }
        self.zero_test(ctrls, reg, bout, dirty);
        self.cdec_dirty(ctrls, reg, dirty);
    }

    /// Hybrid clean-ancilla increment: `if all(ctrls): reg <- (reg + 1) mod 2^L`.
    /// Uses up to `L - 2` clean ancillas (`2*L - 3` CCX / `3*L - 3` ops when full, >2x fewer CCX & >5x fewer ops vs `cinc_dirty`!).
    /// Caller contract: `clean` must be clean `0` and disjoint from `ctrls`, `reg`, and `dirty`.
    pub fn cinc_hybrid(&mut self, ctrls: &[u16], reg: &[u16], clean: &[u16], dirty: &[u16]) {
        let l = reg.len();
        if l == 0 { return; }
        if l == 1 {
            self.mcx_hybrid(ctrls, reg[0], clean, dirty);
            return;
        }
        if l == 2 {
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(reg[0]);
            self.mcx_hybrid(&cc, reg[1], clean, dirty);
            self.mcx_hybrid(ctrls, reg[0], clean, dirty);
            return;
        }
        if clean.is_empty() {
            if l == 3 && ctrls.len() <= 1 {
                let mut cc = Vec::with_capacity(ctrls.len() + 2);
                cc.extend_from_slice(ctrls);
                cc.push(reg[0]);
                cc.push(reg[1]);
                self.mcx_dirty(&cc, reg[2], dirty);
                cc.pop();
                self.mcx_dirty(&cc, reg[1], dirty);
                cc.pop();
                self.mcx_dirty(&cc, reg[0], dirty);
            } else {
                self.cinc_dirty(ctrls, reg, dirty);
            }
            return;
        }
        if ctrls.len() >= 2 {
            let en = clean[0];
            let rest_c = &clean[1..];
            let mut d_ext = Vec::with_capacity(dirty.len() + ctrls.len());
            d_ext.extend_from_slice(dirty);
            d_ext.extend_from_slice(ctrls);
            self.mcx_hybrid(ctrls, en, rest_c, dirty);
            self.cinc_hybrid(&[en], reg, rest_c, &d_ext);
            self.mcx_hybrid(ctrls, en, rest_c, dirty);
            return;
        }
        if ctrls.is_empty() {
            let c_use = clean.len().min(l - 2);
            self.ccx(reg[0], reg[1], clean[0]);
            for i in 1..c_use {
                self.ccx(clean[i - 1], reg[i + 1], clean[i]);
            }
            let tail = &reg[c_use + 1..l];
            if tail.len() == 1 {
                self.cx(clean[c_use - 1], tail[0]);
            } else if tail.len() == 2 {
                self.ccx(clean[c_use - 1], tail[0], tail[1]);
                self.cx(clean[c_use - 1], tail[0]);
            } else {
                let mut d_tail = Vec::with_capacity(dirty.len() + c_use + 1);
                d_tail.extend_from_slice(dirty);
                d_tail.extend_from_slice(&reg[..c_use + 1]);
                self.cinc_dirty(&[clean[c_use - 1]], tail, &d_tail);
            }
            for i in (1..c_use).rev() {
                self.ccx(clean[i - 1], reg[i + 1], clean[i]);
                self.cx(clean[i - 1], reg[i + 1]);
            }
            self.ccx(reg[0], reg[1], clean[0]);
            self.cx(reg[0], reg[1]);
            self.x(reg[0]);
            return;
        }
        // Hot path: `ctrls.len() == 1`, `l >= 3`, `!clean.is_empty()`
        let ctrl = ctrls[0];
        let c_use = clean.len().min(l - 2);
        self.ccx(ctrl, reg[0], clean[0]);
        for i in 1..c_use {
            self.ccx(clean[i - 1], reg[i], clean[i]);
        }
        let tail = &reg[c_use..l];
        if tail.len() == 2 {
            self.ccx(clean[c_use - 1], tail[0], tail[1]);
            self.cx(clean[c_use - 1], tail[0]);
        } else {
            let mut d_tail = Vec::with_capacity(dirty.len() + c_use + 1);
            d_tail.extend_from_slice(dirty);
            d_tail.push(ctrl);
            d_tail.extend_from_slice(&reg[..c_use]);
            if tail.len() == 3 {
                self.mcx_dirty(&[clean[c_use - 1], tail[0], tail[1]], tail[2], &d_tail);
                self.ccx(clean[c_use - 1], tail[0], tail[1]);
                self.cx(clean[c_use - 1], tail[0]);
            } else {
                self.cinc_dirty(&[clean[c_use - 1]], tail, &d_tail);
            }
        }
        for i in (1..c_use).rev() {
            self.ccx(clean[i - 1], reg[i], clean[i]);
            self.cx(clean[i - 1], reg[i]);
        }
        self.ccx(ctrl, reg[0], clean[0]);
        self.cx(ctrl, reg[0]);
    }

    pub fn cdec_hybrid(&mut self, ctrls: &[u16], reg: &[u16], clean: &[u16], dirty: &[u16]) {
        self.reverse(|e| e.cinc_hybrid(ctrls, reg, clean, dirty));
    }

    /// Midpoint-fused hybrid increment with carry-out:
    /// Computes `cout ^= ctrl & [reg_old == 2^L - 1]`, invokes `mid_fn(self)` (disjoint from `ctrl, reg, clean, cout`),
    /// restores `cout`, and increments `reg <- (reg + ctrl) mod 2^L`!
    /// Full clean (`clean.len() >= L - 1`): ONLY `2*L` CCX / `3*L` ops (vs `6..8*L` CCX / `~24*L` ops!).
    pub fn cinc_hybrid_cout_with_mid<F: FnOnce(&mut Self)>(
        &mut self, ctrl: u16, reg: &[u16], cout: u16, clean: &[u16], dirty: &[u16], mid_fn: F,
    ) {
        self.inc_mid(ctrl, reg, cout, clean, dirty, &[], mid_fn);
    }

    // Scratch that is clean outside the callback can accelerate the
    // final zero test even when it cannot span the whole increment.
    fn inc_mid<F: FnOnce(&mut Self)>(
        &mut self, ctrl: u16, reg: &[u16], cout: u16, clean: &[u16], dirty: &[u16],
        transient: &[u16], mid_fn: F,
    ) {
        let l = reg.len();
        if l == 0 {
            self.cx(ctrl, cout);
            mid_fn(self);
            self.cx(ctrl, cout);
            return;
        }
        if l == 1 {
            self.ccx(ctrl, reg[0], cout);
            mid_fn(self);
            self.ccx(ctrl, reg[0], cout);
            self.cx(ctrl, reg[0]);
            return;
        }
        if clean.is_empty() {
            self.cinc_dirty_cout(ctrl, reg, cout, dirty);
            mid_fn(self);
            self.zero_test_hybrid(&[ctrl], reg, cout, transient, dirty);
            return;
        }
        let c_use = clean.len().min(l - 1);
        self.ccx(ctrl, reg[0], clean[0]);
        for i in 1..c_use {
            self.ccx(clean[i - 1], reg[i], clean[i]);
        }
        if c_use == l - 1 {
            self.ccx(clean[l - 2], reg[l - 1], cout);
            mid_fn(self);
            self.ccx(clean[l - 2], reg[l - 1], cout);
            self.cx(clean[l - 2], reg[l - 1]);
        } else {
            let tail = &reg[c_use..l];
            let mut d_tail = Vec::with_capacity(dirty.len() + c_use + 1);
            d_tail.extend_from_slice(dirty);
            d_tail.push(ctrl);
            d_tail.extend_from_slice(&reg[..c_use]);
            self.cinc_dirty_cout(clean[c_use - 1], tail, cout, &d_tail);
            mid_fn(self);
            self.zero_test_hybrid(&[clean[c_use - 1]], tail, cout, transient, &d_tail);
        }
        for i in (1..c_use).rev() {
            self.ccx(clean[i - 1], reg[i], clean[i]);
            self.cx(clean[i - 1], reg[i]);
        }
        self.ccx(ctrl, reg[0], clean[0]);
        self.cx(ctrl, reg[0]);
    }

    fn dec_mid<F: FnOnce(&mut Emit)>(
        &mut self, ctrl: u16, reg: &[u16], bout: u16, clean: &[u16], dirty: &[u16],
        transient: &[u16], mid_fn: F,
    ) {
        self.reverse(|e| e.inc_mid(ctrl, reg, bout, clean, dirty, transient, |m| m.reverse(mid_fn)));
    }

    /// Exact adjoint of `cinc_hybrid_cout_with_mid`: midpoint-fused hybrid decrement with borrow-out!
    pub fn cdec_hybrid_bout_with_mid<F: FnOnce(&mut Emit)>(
        &mut self,
        ctrl: u16,
        reg: &[u16],
        bout: u16,
        clean: &[u16],
        dirty: &[u16],
        mid_fn: F,
    ) {
        self.reverse(|e| e.cinc_hybrid_cout_with_mid(ctrl, reg, bout, clean, dirty, |m| m.reverse(mid_fn)));
    }

    // Two controls, one clean wire. Keep the conjunction instead
    // of the carry on the clean wire. With that conjunction set the
    // second input control is a known one, available as a carry tap.
    fn add_two(&mut self, pair: &[u16], a: &[u16], dst: &[u16], sel: u16, pool: &[u16]) {
        let n = a.len();
        let (b, hi) = dst.split_at(n);
        let tap = pair[1];
        self.ccx(pair[0], tap, sel);
        self.cx(sel, tap);
        if n > 1 {
            for i in 1..n { self.cx(a[i], b[i]); }
            self.cx(a[n-1], tap);
            for i in (1..n-1).rev() { self.cx(a[i], a[i+1]); }
            for i in 0..n-1 { self.ccx(b[i], a[i], a[i+1]); }
        }
        self.ccx(b[n-1], a[n-1], tap);
        self.cinc_hybrid(&[sel,tap], hi, &[], pool);
        self.ccx(b[n-1], a[n-1], tap);
        for i in (1..n).rev() {
            self.ccx(sel, a[i], b[i]);
            self.ccx(b[i-1], a[i-1], a[i]);
        }
        if n > 1 {
            for i in 1..n-1 { self.cx(a[i], a[i+1]); }
            self.cx(a[n-1], tap);
            for i in 1..n { self.cx(a[i], b[i]); }
        }
        self.ccx(sel, a[0], b[0]);
        self.cx(sel, tap);
        self.ccx(pair[0], tap, sel);
    }

    // Add 2^32 + 976 or 977, carrying across the long suffix once.
    // If the loan's LSB is d, the change in its integer value is
    // (1-2d)*carry. Reflecting the destination on d removes the sign.
    fn wide_bias(&mut self, ctrls: &[u16], reg: &[u16], naf: &[(usize,bool)],
                 dirty: &[u16], sub: bool) -> bool {
        self.bias_extended(ctrls,reg,naf,dirty,sub,None)
    }

    // Optional high digits are live only on the active prefix. Both
    // translations use the same mask and the same borrowed word.
    fn bias_extended(&mut self, ctrls: &[u16], reg: &[u16], naf: &[(usize,bool)],
                     dirty: &[u16], sub: bool, ext: Option<(&[u16],MaskEngine<'_>)>) -> bool {
        if reg.len() < 116 || ctrls.len() != 1
            || !naf.starts_with(&[(32,false),(10,false),(6,true),(4,false)])
            || !(naf.len()==4 || naf[4..]==[(0,false)]) { return false; }
        let (lo,hi) = reg.split_at(33);
        let extra = ext.map_or(&[][..], |(q,_)| q);
        let pool = make_dirty(dirty, &[], &[ctrls,reg,extra]);
        let len = hi.len()+extra.len();
        if pool.len() < len.max(36) { return false; }
        let en = ctrls[0];
        let (word,rest) = pool.split_at(len);
        let dst = [hi,extra].concat();
        let translate = |s: &mut Emit| {
            if let Some((digits,eng)) = ext {
                let k = hi.len();
                masked_linear(s,word,&dst,false);
                for i in 0..k { s.ccx(dst[i],word[i],word[i+1]); }
                masked_core(s,en,None,false,&word[k..],digits,0,digits.len(),eng,rest);
                for i in (0..k).rev() {
                    s.ccx(dst[i],word[i],word[i+1]);
                    s.cx(word[i],dst[i]);
                }
                masked_linear(s,word,&dst,true);
            } else { s.add_mod(word,hi); }
        };
        let d = word[0];
        let low = [lo,&[d]].concat();
        // Two linear passes share all the prefix products. At
        // digit four, a threshold can tap the opposite polarity
        // to that used when continuing to digit three.
        let prefixes=|s:&mut Emit,cc:&[u16],taps:&[usize],z:u16,loan:&[u16]| {
            let end=cc.len()-1;
            for _ in 0..2 {
                s.ccx(cc[0],cc[1],loan[0]);
                for j in 2..=end {
                    if taps.contains(&j) {
                        if cc[j]==lo[4] {s.x(lo[4]);}
                        s.ccx(cc[j],loan[j-2],z);
                        if cc[j]==lo[4] {s.x(lo[4]);}
                    }
                    if j<end {s.ccx(cc[j],loan[j-2],loan[j-1]);}
                }
                for j in (2..end).rev() {s.ccx(cc[j],loan[j-2],loan[j-1]);}
            }
        };
        let add = |s: &mut Emit| {
            for &q in &dst { s.cx(d,q); }
            s.reverse(translate);
            // Apply the low ten bits, injecting their carry into
            // the dirty increment ladder as a virtual low digit.
            s.cinc_dirty(ctrls,&low[32..],&pool[1..]);
            let b=&low[9..]; // b[0] is virtual and never read
            let n=b.len();
            let a=&pool[1..=n];
            let inject=|u:&mut Emit| {
                // Old low >= 48 (or >= 47 for bias 977).
                u.cx(en,a[1]);
                u.xs(&lo[6..10]);
                u.x(lo[4]);
                let low_end=if naf.len()==5 {0} else {4};
                let cc:Vec<_>=std::iter::once(en).chain(lo[low_end..10].iter().rev().copied()).collect();
                prefixes(u,&cc,&[4,6,10],a[1],&pool[n+1..]);
                u.x(lo[4]);
                u.xs(&lo[6..10]);
            };
            s.reverse(|u|{
                for i in 1..n-1 { u.cx(a[i], b[i]); }
                for i in (1..n-2).rev() { u.cx(a[i], a[i+1]); }
                inject(u);
                u.cx(a[1], b[1]);
                for i in 2..n-1 {
                    u.ccx(b[i-1], a[i-1], a[i]);
                    u.cx(a[i], b[i]);
                }
                u.ccx(b[n-2], a[n-2], b[n-1]);
                for i in (1..n-2).rev() { u.ccx(b[i], a[i], a[i+1]); }
                inject(u);
                for i in 1..n-2 { u.ccx(b[i], a[i], a[i+1]); }
                u.ccx(b[n-2], a[n-2], b[n-1]);
                for i in (2..n-1).rev() {
                    u.cx(a[i], b[i]);
                    u.ccx(b[i-1], a[i-1], a[i]);
                }
                u.cx(a[1], b[1]);
                for i in 1..n-2 { u.cx(a[i], a[i+1]); }
                for i in 1..n-1 { u.cx(a[i], b[i]); }
            });
            s.cadd_const_naf(ctrls,&low[..10],naf,&pool[1..]);
            translate(s);

            // Restore d from [new low < bias]. If bit 32 is set,
            // bits 10..31 must vanish and the low ten must be small.
            s.cx(en,d);
            s.ccx(en,lo[32],d);
            let low_end=if naf.len()==5 {0} else {4};
            let cc:Vec<_>=std::iter::once(en).chain(lo[low_end..].iter().rev().copied()).collect();
            s.xs(&lo[10..32]);
            s.x(lo[5]);
            s.xs(&lo[..4]);
            prefixes(s,&cc,&[23,27,29,33],d,&pool[1..]);
            s.xs(&lo[..4]);
            s.x(lo[5]);
            s.xs(&lo[10..32]);
            for &q in &dst { s.cx(d,q); }
        };
        if sub { self.reverse(add); } else { add(self); }
        true
    }

    /// Signed NAF subtraction accelerated by `clean` ancillas (100% unitary `cdec_hybrid` / `cinc_hybrid`).
    pub fn csub_const_naf_hybrid(
        &mut self,
        ctrls: &[u16],
        reg: &[u16],
        naf: &[(usize, bool)],
        clean: &[u16],
        dirty: &[u16],
    ) {
        if self.wide_bias(ctrls,reg,naf,dirty,true) { return; }
        for &(pos, is_neg) in naf {
            if pos >= reg.len() {
                continue;
            }
            if is_neg {
                self.cinc_hybrid(ctrls, &reg[pos..], clean, dirty);
            } else {
                self.cdec_hybrid(ctrls, &reg[pos..], clean, dirty);
            }
        }
    }

    /// Add/sub a constant specified in signed NAF `(bit_pos, is_neg)` to `reg` mod `2^{reg.len()}`.
    pub fn cadd_const_naf(&mut self, ctrls: &[u16], reg: &[u16], naf: &[(usize, bool)], dirty: &[u16]) {
        if self.wide_bias(ctrls,reg,naf,dirty,false) { return; }
        for &(pos, is_neg) in naf {
            if pos >= reg.len() {
                continue;
            }
            if is_neg {
                self.cdec_dirty(ctrls, &reg[pos..], dirty);
            } else {
                self.cinc_dirty(ctrls, &reg[pos..], dirty);
            }
        }
    }

    pub fn csub_const_naf(&mut self, ctrls: &[u16], reg: &[u16], naf: &[(usize, bool)], dirty: &[u16]) {
        if self.wide_bias(ctrls,reg,naf,dirty,true) { return; }
        for &(pos, is_neg) in naf {
            if pos >= reg.len() {
                continue;
            }
            if is_neg {
                self.cinc_dirty(ctrls, &reg[pos..], dirty);
            } else {
                self.cdec_dirty(ctrls, &reg[pos..], dirty);
            }
        }
    }

    /// Add `a` (`len <= b.len()`) into `b` mod `2^{b.len()}` with midpoint-fused carry propagation (ZERO `clt`!)
    /// and optional clean ancillas `clean` for `cinc_hybrid` (`clean` must be disjoint from `ctrls, a, b, tmp_c, dirty`).
    pub fn cadd_asym_hybrid(
        &mut self,
        ctrls: &[u16],
        a: &[u16],
        b: &[u16],
        tmp_c: u16,
        clean: &[u16],
        dirty: &[u16],
    ) {
        let la = a.len();
        let lb = b.len();
        assert!(la <= lb);
        if la == 0 { return; }
        if la == lb {
            self.cadd_mod(ctrls, a, b, dirty);
            return;
        }
        let hi_len = lb - la;
        let need_inc = hi_len.saturating_sub(2).min(clean.len());
        let (inc_clean, t1_slice) = clean.split_at(need_inc);
        if ctrls.len() == 1 && !t1_slice.is_empty() && OPT_MAC_CAND.load(Ordering::Relaxed) {
            self.cadd_cout_with_mid_clean1(
                ctrls[0],
                a,
                &b[..la],
                tmp_c,
                Some(t1_slice[0]),
                None,
                dirty,
                |e| {
                    e.cinc_hybrid(&[tmp_c], &b[la..lb], inc_clean, dirty);
                },
            );
        } else {
            self.cadd_cout_with_mid(ctrls, a, &b[..la], tmp_c, dirty, |e| {
                e.cinc_hybrid(&[tmp_c], &b[la..lb], clean, dirty);
            });
        }
    }

    pub fn csub_asym_hybrid(
        &mut self,
        ctrls: &[u16],
        a: &[u16],
        b: &[u16],
        tmp_c: u16,
        clean: &[u16],
        dirty: &[u16],
    ) {
        self.reverse(|e| e.cadd_asym_hybrid(ctrls, a, b, tmp_c, clean, dirty));
    }

    /// 100%-unitary 0-Hmr 1-clean asymmetric controlled subtractor (`ctrls = &[ctrl]`).
    pub fn csub_asym_hybrid_clean1(
        &mut self,
        ctrl: u16,
        a: &[u16],
        b: &[u16],
        tmp_c: u16,
        clean: &[u16],
        dirty: &[u16],
    ) {
        let la = a.len();
        let lb = b.len();
        assert!(la <= lb);
        if la == 0 {
            return;
        }
        if la == lb {
            self.csub_mod(&[ctrl], a, b, dirty);
            return;
        }
        let hi_len = lb - la;
        let need_inc = hi_len.saturating_sub(2).min(clean.len());
        let (inc_clean, t1_slice) = clean.split_at(need_inc);
        self.csub_cout_with_mid_clean1(
            ctrl,
            a,
            &b[..la],
            tmp_c,
            t1_slice.first().copied(),
            None,
            dirty,
            |e| {
                e.cdec_hybrid(&[tmp_c], &b[la..lb], inc_clean, dirty);
            },
        );
    }

    /// Add `a` (`len <= b.len()`) into `b` mod `2^{b.len()}` with midpoint-fused carry propagation (ZERO `clt`!).
    pub fn cadd_asym(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], tmp_c: u16, dirty: &[u16]) {
        self.cadd_asym_hybrid(ctrls, a, b, tmp_c, &[], dirty);
    }

    pub fn csub_asym(&mut self, ctrls: &[u16], a: &[u16], b: &[u16], tmp_c: u16, dirty: &[u16]) {
        self.reverse(|e| e.cadd_asym(ctrls, a, b, tmp_c, dirty));
    }

    pub fn cadd_asym_guarded(&mut self, guard: u16, ctrls: &[u16], a: &[u16], b: &[u16], tmp_c: u16, dirty: &[u16]) {
        let la = a.len();
        let lb = b.len();
        assert!(la <= lb);
        if la == 0 { return; }
        if la == lb {
            self.cadd_mod(ctrls, a, b, dirty);
            return;
        }
        self.cadd_cout_with_mid(ctrls, a, &b[..la], tmp_c, dirty, |e| {
            e.cinc_hybrid(&[guard, tmp_c], &b[la..lb], &[], dirty);
        });
    }

    pub fn csub_asym_guarded(&mut self, guard: u16, ctrls: &[u16], a: &[u16], b: &[u16], tmp_c: u16, dirty: &[u16]) {
        self.reverse(|e| e.cadd_asym_guarded(guard, ctrls, a, b, tmp_c, dirty));
    }

    /// Add `a` into `b` mod `2^W` where `b` has length `m_x + len_e` (`X || E`) with `E[j]` active
    /// iff `j < active_e` (dynamic `v` bits). Used in `case123_replace` when `v` is constant or dynamic!
    /// Here `a` has length `<= m_x` and `X` has length `m_x`, `E` has length `len_e` (fixed `v` constant).
    pub fn cadd_const_v_overflow(
        &mut self,
        ctrls: &[u16],
        a: &[u16],
        x_slice: &[u16],
        e_slice: &[u16],
        tmp_c: u16,
        dirty: &[u16],
    ) {
        let mut target = Vec::with_capacity(x_slice.len() + e_slice.len());
        target.extend_from_slice(x_slice);
        target.extend_from_slice(e_slice);
        let la = a.len().min(target.len());
        self.cadd_asym(ctrls, &a[..la], &target, tmp_c, dirty);
    }

    /// Compute `v = ctz(reg)` into `v_reg` (`0` when `ctrls == 0`), assuming `reg != 0` when `all(ctrls) == 1`.
    /// Also normalizes `reg` RIGHT by `v` in-place (`reg' = reg >> v`, top `v` bits become `0^v`!)
    /// when `all(ctrls) == 1`! For `v_reg` of length `b` bits (`2^b >= reg.len()`):
    /// Standard logarithmic barrel-ctz (uses ZERO extra clean qubits beyond `v_reg`!).
    pub fn ctz_and_norm_right(&mut self, ctrls: &[u16], reg: &[u16], v_reg: &[u16], dirty: &[u16]) {
        let len = reg.len();
        let nb = v_reg.len();
        // Top-down bit `bit = nb - 1` down to `0`:
        // If lowest `s = 1 << bit` bits of `reg` are all 0 (and `all(ctrls)`), set `v_reg[bit] = 1`
        // and rotate `reg` RIGHT by `s` controlled on `v_reg[bit]` (since `v_reg[bit] == 0` when inactive!).
        for bit in (0..nb).rev() {
            let s = 1usize << bit;
            if s >= len {
                continue;
            }
            self.zero_test(ctrls, &reg[..s], v_reg[bit], dirty);
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(v_reg[bit]);
            self.crot_right(&cc, reg, s, dirty);
        }
    }

    // Right barrel shift, optionally deriving each selector by a
    // trailing-zero test. The shared shift register may already carry
    // another branch's shift, so gate each rotation independently.
    fn right_clean(&mut self, ctrls: &[u16], reg: &[u16], v: &[u16],
                   tmp: u16, normalize: bool, dirty: &[u16]) {
        let clean=[tmp];
        self.reflected_shift(reg,v,0,false,ctrls,Some(tmp),
            normalize.then_some((ctrls,&clean[..])),dirty);
    }

    /// Exact inverse of `ctz_and_norm_right`: restores `reg` and clears `v_reg` back to `0`!
    pub fn un_ctz_and_norm_right(&mut self, ctrls: &[u16], reg: &[u16], v_reg: &[u16], dirty: &[u16]) {
        self.reverse(|e| e.ctz_and_norm_right(ctrls, reg, v_reg, dirty));
    }

    /// Compute `d = clz(reg)` into `d_reg` (`0` when `ctrls == 0`) and normalize `reg` LEFT by `d`
    /// (`reg[len - 1] = 1`, `reg[0..d] = 0^d`) when `all(ctrls) == 1`!
    pub fn clz_and_norm_left(&mut self, ctrls: &[u16], reg: &[u16], d_reg: &[u16], dirty: &[u16]) {
        let len = reg.len();
        let nb = d_reg.len();
        for bit in (0..nb).rev() {
            let s = 1usize << bit;
            if s >= len {
                continue;
            }
            self.zero_test(ctrls, &reg[len - s..len], d_reg[bit], dirty);
            let mut cc = Vec::with_capacity(ctrls.len() + 1);
            cc.extend_from_slice(ctrls);
            cc.push(d_reg[bit]);
            self.crot_left(&cc, reg, s, dirty);
        }
    }

    pub fn un_clz_and_norm_left(&mut self, ctrls: &[u16], reg: &[u16], d_reg: &[u16], dirty: &[u16]) {
        self.reverse(|e| e.clz_and_norm_left(ctrls, reg, d_reg, dirty));
    }
}

/// Helper: smallest `b` such that `2^b >= x` (0 for `x <= 1`).
pub fn ceil_log2(x: usize) -> usize {
    if x <= 1 {
        0
    } else {
        (usize::BITS - (x - 1).leading_zeros()) as usize
    }
}

/// Build a disjoint dirty pool from `base_dirty` plus optional extra wires, skipping `exclude`.
pub fn make_dirty(base_dirty: &[u16], extra: &[u16], exclude: &[&[u16]]) -> Vec<u16> {
    let mut out = Vec::with_capacity(base_dirty.len() + extra.len());
    let is_excl = |q: u16| exclude.iter().any(|s| s.contains(&q));
    for &q in base_dirty {
        if !is_excl(q) && !out.contains(&q) {
            out.push(q);
        }
    }
    for &q in extra {
        if !is_excl(q) && !out.contains(&q) {
            out.push(q);
        }
    }
    out
}

/// Core exact modular in-place remainder replacement `case123_replace`:
///
/// When `all(ctrls) == 1`: replaces `X` (`m_x` bits) with `y = ((P - B * X) / A) mod 2^{m_x}`
/// (or `((P + B * X) / A) mod 2^{m_x}` when `add_b == Some(q)` and `q == 1`).
/// When `all(ctrls) == 0`: exact **IDENTITY** for arbitrary `X, A, B` (including `A = 0` or `B = 0`)!
pub fn case123_replace(
    e: &mut Emit,
    p: &WalkParams,
    ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
) {
    case123_replace_ex(e, p, ctrls, x_reg, a_reg, b_reg, free_clean, dirty, sign_cleanup, None);
}

/// Extended `case123_replace` supporting runtime-selectable sign `P - B*X` (`add_b == 0` or `None`)
/// vs `P + B*X` (`add_b == Some(q)` with `q == 1`), plus unified single-pass `B_odd*X` / `A_odd^{-1}*X`
/// and precomputed `mask` / running-prefix `EqPrefix` acceleration!
pub fn case123_replace_ex(
    e: &mut Emit,
    p: &WalkParams,
    ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    add_b: Option<u16>,
) {
    case123_replace_ex_cap(e, p, ctrls, x_reg, a_reg, b_reg, free_clean, dirty, sign_cleanup, add_b, usize::MAX);
}

/// Domain-capped `case123_replace_ex` (`ctz_cap`: exact whenever `ctz(A) < ctz_cap && ctz(B) < ctz_cap`;
/// pass `usize::MAX` for 100% exact unbounded `ctz`).
pub fn case123_replace_ex_cap(
    e: &mut Emit,
    p: &WalkParams,
    ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    add_b: Option<u16>,
    ctz_cap: usize,
) {
    case123_replace_ex_cap_ex(e, p, ctrls, x_reg, a_reg, b_reg, free_clean, dirty, sign_cleanup, add_b, ctz_cap, false);
}

/// Extended `case123_replace_ex_cap` with explicit `vlast_en_guarded` flag:
/// when `vlast_en_guarded == true`, `free_clean.last()` is guaranteed `0` whenever `all(ctrls) == 1`
/// and may be non-zero when `all(ctrls) == 0` (so it may only occupy `v_reg[last]` under `en`-guarded ops).
pub fn case123_replace_ex_cap_ex(
    e: &mut Emit,
    p: &WalkParams,
    ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    add_b: Option<u16>,
    ctz_cap: usize,
    vlast_en_guarded: bool,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let lb = b_reg.len();
    assert!(la >= 1 && lb >= 1 && m_x >= 1);
    assert!(!free_clean.is_empty(), "case123_replace requires >= 1 clean helper");

    let add_dyn = add_b.filter(|&q| q != NONE);
    let nz_need = if add_dyn.is_some() { 1 } else { 0 };
    let w_unm = la.max(lb);
    let b_unm = ceil_log2(w_unm);
    let hdr_unm = w_unm + b_unm + 5 + nz_need + if sign_cleanup { 1 } else { 0 };
    // In the first inverse level the one-bit multiplier can
    // only be one on an admitted division. Its odd product is
    // the identity, including the zero high extension.
    if p.n==256 && la==2 && lb==1 && m_x==256 && !sign_cleanup
        && !vlast_en_guarded && free_clean.len()>=hdr_unm {
        let active=[ctrls,b_reg].concat();
        case123_unmasked(e,p,&active,x_reg,a_reg,b_reg,free_clean,dirty,false,add_b);
        return;
    }
    if !vlast_en_guarded && lb >= 2 && free_clean.len() >= hdr_unm {
        case123_unmasked(e, p, ctrls, x_reg, a_reg, b_reg, free_clean, dirty, sign_cleanup, add_b);
        return;
    }

    if ctrls.len()==1 && free_clean.len()<=3 && add_dyn.is_none()
        && ctz_cap==20 && (129..=133).contains(&m_x) && (124..=128).contains(&la)
        && (124..=128).contains(&lb) && la.abs_diff(lb)<=1 && p.n==256 && p.c_p==0x1000003d1 {
        let pool=make_dirty(dirty,&[],&[ctrls,x_reg,a_reg,b_reg,free_clean]);
        if pool.len()>=216 {
            let clean=(!vlast_en_guarded || free_clean.len()>1).then_some(free_clean[0]);
            tail_field(e,ctrls[0],x_reg,a_reg,b_reg,&pool,sign_cleanup,add_b.is_some(),clean);
            return;
        }
    }
    // With two helpers the dynamic negate flag would occupy a guarded
    // slot. Split by polarity so that each call uses only a guarded tag.
    if vlast_en_guarded && free_clean.len()==2 && ctrls.len()==1 && ctz_cap==20
        && la>ctz_cap && lb>ctz_cap && m_x>ctz_cap && m_x+ctz_cap<p.n {
        if let Some(q) = add_dyn.filter(|&q| q!=ctrls[0]) {
            let pool = make_dirty(dirty,&[],&[ctrls,free_clean,x_reg,a_reg,b_reg,&[q]]);
            if pool.len()>=m_x+ctz_cap+16 {
                let gate = free_clean[0];
                for plus in [false,true] {
                    if !plus { e.x(q); }
                    e.ccx(ctrls[0],q,gate);
                    case123_pair_1h(e,p,gate,free_clean[1],x_reg,a_reg,b_reg,&pool,sign_cleanup,ctz_cap,plus);
                    e.ccx(ctrls[0],q,gate);
                    if !plus { e.x(q); }
                }
                return;
            }
        }
    }

    if ctrls.len()==1 && matches!(ctz_cap,20|24) && la>ctz_cap && lb>ctz_cap
        && p.n==256 && m_x>=116 && m_x+ctz_cap<=p.n && free_clean.len()>=4 && add_b!=Some(ctrls[0]) {
        let excl: Vec<_> = add_b.filter(|&q| q!=NONE).into_iter().collect();
        let pool = make_dirty(dirty,&[],&[ctrls,x_reg,a_reg,b_reg,free_clean,&excl]);
        if pool.len()>=m_x+ctz_cap+9 {
            aligned_case(e,p,ctrls[0],x_reg,a_reg,b_reg,free_clean,&pool,ctz_cap,sign_cleanup,add_b);
            return;
        }
    }
    if ctrls.len()==1 && (1..=2).contains(&free_clean.len()) && add_dyn.is_none()
        && ctz_cap==20 && (128..=134).contains(&m_x) && (123..=128).contains(&la)
        && (123..=128).contains(&lb) && p.n==256 && p.c_p==0x1000003d1 {
        let pool=make_dirty(dirty,&[],&[ctrls,x_reg,a_reg,b_reg,free_clean]);
        if pool.len()>=204 {
            short_pair(e,p,ctrls[0],free_clean[0],vlast_en_guarded && free_clean.len()==1,
                       x_reg,a_reg,b_reg,&pool,sign_cleanup,add_b.is_some());
            return;
        }
    }
    let eff_la = la.min(ctz_cap);
    let eff_lb = lb.min(ctz_cap);
    let b_need = ceil_log2(eff_la.max(eff_lb));
    let en_need = if ctrls.len() == 1 { 0 } else { 1 };
    let max_direct_b = if OPT_DIRECT_B5.load(Ordering::Relaxed) { 5usize } else { 4usize };
    let hdr = (if b_need <= max_direct_b { 2 } else { 3 }) + en_need + b_need + nz_need;
    let can_uni = lb >= 2
        && free_clean.len() >= hdr
        && (eff_la - 1) < m_x
        && (eff_lb - 1) < m_x
        && (!vlast_en_guarded || (b_need <= max_direct_b && en_need == 0 && nz_need == 0 && free_clean.len() == hdr));
    if can_uni {
        case123_unified(e, p, ctrls, x_reg, a_reg, b_reg, free_clean, dirty, sign_cleanup, add_b, ctz_cap, vlast_en_guarded);
        return;
    }

    // Fallback (tight tail levels or `lb == 1`): separate Branch 1 + Branch 2
    {
        let mut c1 = Vec::with_capacity(ctrls.len() + 1);
        c1.extend_from_slice(ctrls);
        c1.push(b_reg[0]);
        case123_branch1(e, p, &c1, x_reg, a_reg, b_reg, free_clean, dirty, add_b, ctz_cap, vlast_en_guarded);
    }

    if lb >= 2 {
        e.x(b_reg[0]);
        let mut c2 = Vec::with_capacity(ctrls.len() + 1);
        c2.extend_from_slice(ctrls);
        c2.push(b_reg[0]);
        case123_branch2(e, p, &c2, x_reg, a_reg, b_reg, free_clean, dirty, sign_cleanup, add_b, ctz_cap, vlast_en_guarded);
        e.x(b_reg[0]);
    }
}

/// Running binary-prefix tree for amortized ~2-8 CCX/step `v_reg == val` equality checks.
/// If `guard_en == Some(g)`, `en` and `pref` are guaranteed `0` when `g == 1` and may hold live data when `g == 0`,
/// so every gate modifying `pref` or `tgt` includes `g` as a control (100% identity when `g == 0`)!
struct EqPrefix<'a> {
    en: u16,
    guard_en: Option<u16>,
    v_reg: &'a [u16],
    pref: &'a [u16],
    dpool: &'a [u16],
    cur_hi: Option<usize>,
}

impl<'a> EqPrefix<'a> {
    fn new(en: u16, v_reg: &'a [u16], pref: &'a [u16], dpool: &'a [u16]) -> Self {
        Self { en, guard_en: None, v_reg, pref, dpool, cur_hi: None }
    }

    fn new_guarded(guard_en: u16, en: u16, v_reg: &'a [u16], pref: &'a [u16], dpool: &'a [u16]) -> Self {
        Self { en, guard_en: Some(guard_en), v_reg, pref, dpool, cur_hi: None }
    }

    fn use_tree(&self) -> bool {
        self.v_reg.len() >= 2 && !self.pref.is_empty()
    }

    fn n_pref(&self) -> usize {
        self.pref.len().min(self.v_reg.len().saturating_sub(1))
    }

    fn toggle_level(&self, e: &mut Emit, r: usize, hi_val: usize) {
        let b = self.v_reg.len();
        let np = self.n_pref();
        let q = self.v_reg[b - 1 - r];
        let bit = (hi_val >> (np - 1 - r)) & 1;
        let prev = if r == 0 { self.en } else { self.pref[r - 1] };
        if bit == 0 { e.x(q); }
        match self.guard_en {
            Some(g) if prev != g => e.mcx_dirty(&[g, prev, q], self.pref[r], self.dpool),
            _ => e.ccx(prev, q, self.pref[r]),
        }
        if bit == 0 { e.x(q); }
    }

    fn move_to(&mut self, e: &mut Emit, new_hi: usize) {
        let np = self.n_pref();
        match self.cur_hi {
            None => {
                for r in 0..np {
                    self.toggle_level(e, r, new_hi);
                }
                self.cur_hi = Some(new_hi);
            }
            Some(old_hi) if old_hi == new_hi => {}
            Some(old_hi) => {
                let mut diff_r = np;
                for r in 0..np {
                    if ((old_hi >> (np - 1 - r)) & 1) != ((new_hi >> (np - 1 - r)) & 1) {
                        diff_r = r;
                        break;
                    }
                }
                if diff_r == np { self.cur_hi = Some(new_hi); return; }
                // The first differing child changes polarity. Its parent
                // is unchanged, so XOR the parent once to move to its sibling.
                for r in (diff_r+1..np).rev() {
                    self.toggle_level(e, r, old_hi);
                }
                let parent = if diff_r == 0 { self.en } else { self.pref[diff_r-1] };
                match self.guard_en {
                    Some(g) if parent != g => e.ccx(g, parent, self.pref[diff_r]),
                    _ => e.cx(parent, self.pref[diff_r]),
                }
                for r in diff_r+1..np {
                    self.toggle_level(e, r, new_hi);
                }
                self.cur_hi = Some(new_hi);
            }
        }
    }

    fn emit_eq(&mut self, e: &mut Emit, val: usize, tgt: u16) {
        let b = self.v_reg.len();
        if b == 0 {
            if val == 0 {
                match self.guard_en {
                    Some(g) if self.en != g => e.ccx(g, self.en, tgt),
                    _ => e.cx(self.en, tgt),
                }
            }
            return;
        }
        if b == 1 {
            if val & 1 == 0 { e.x(self.v_reg[0]); }
            match self.guard_en {
                Some(g) if self.en != g => e.mcx_dirty(&[g, self.en, self.v_reg[0]], tgt, self.dpool),
                _ => e.ccx(self.en, self.v_reg[0], tgt),
            }
            if val & 1 == 0 { e.x(self.v_reg[0]); }
            return;
        }
        if self.use_tree() {
            let np = self.n_pref();
            let rem_b = b - np;
            self.move_to(e, val >> rem_b);
            let mut negs = Vec::with_capacity(rem_b);
            for bit in 0..rem_b {
                if (val >> bit) & 1 == 0 { negs.push(self.v_reg[bit]); }
            }
            e.xs(&negs);
            if rem_b == 1 {
                let q0 = self.v_reg[0];
                match self.guard_en {
                    Some(g) => e.mcx_dirty(&[g, self.pref[np - 1], q0], tgt, self.dpool),
                    None => e.ccx(self.pref[np - 1], q0, tgt),
                }
            } else {
                let mut cc = Vec::with_capacity(rem_b + 2);
                if let Some(g) = self.guard_en { cc.push(g); }
                cc.push(self.pref[np - 1]);
                cc.extend_from_slice(&self.v_reg[..rem_b]);
                e.mcx_dirty(&cc, tgt, self.dpool);
            }
            e.xs(&negs);
            return;
        }
        let mut negs = Vec::with_capacity(b);
        for (bit, &vq) in self.v_reg.iter().enumerate() {
            if (val >> bit) & 1 == 0 { negs.push(vq); }
        }
        e.xs(&negs);
        let mut cc = Vec::with_capacity(b + 2);
        if let Some(g) = self.guard_en {
            if g != self.en { cc.push(g); }
        }
        cc.push(self.en);
        cc.extend_from_slice(self.v_reg);
        e.mcx_dirty(&cc, tgt, self.dpool);
        e.xs(&negs);
    }

    fn finish(&mut self, e: &mut Emit) {
        if let Some(old_hi) = self.cur_hi.take() {
            let np = self.n_pref();
            for r in (0..np).rev() {
                self.toggle_level(e, r, old_hi);
            }
        }
    }
}

/// Masking engine for `E[0..a]` inside `case123`: precomputed `mask[0..max_e]`,
/// running-prefix `EqPrefix`, or zero-`in_e` disjoint-cube `Direct { v_reg, max_v }` (`b in 1..=5`).
#[derive(Clone, Copy)]
enum MaskEngine<'a> {
    Precomputed { mask: &'a [u16] },
    Prefix { v_reg: &'a [u16], in_e: u16, pref: &'a [u16], in_e_guarded: Option<u16>, max_v: usize },
    Direct { v_reg: &'a [u16], max_v: usize },
}

/// Exact disjoint prefix-cube decomposition of `{v in 0..2^b : v >= pos + 1}` (`1 <= b <= 5`):
/// calls `cb(mask_bits, val_bits)` for each disjoint cube (at most `b` cubes!).
#[inline]
fn for_each_gt_cube(b: usize, pos: usize, mut cb: impl FnMut(u8, u8)) {
    let t = pos + 1;
    debug_assert!(b >= 1 && b <= 5 && t < (1usize << b), "for_each_gt_cube: b={} pos={}", b, pos);
    let r = t.trailing_zeros() as usize;
    for j in (r + 1..b).rev() {
        if (t >> j) & 1 == 0 {
            let mask = (((1usize << (b - j)) - 1) << j) as u8;
            let val = ((t & (mask as usize)) | (1usize << j)) as u8;
            cb(mask, val);
        }
    }
    let mask = (((1usize << (b - r)) - 1) << r) as u8;
    let val = (t & (mask as usize)) as u8;
    cb(mask, val);
}

/// Exact disjoint don't-care-minimized cube cover of `{v in 0..=max_v : lo_t <= v <= hi_t}` (`1 <= b <= 5`):
/// for EVERY `v in 0..=max_v`, `v` matches EXACTLY 1 emitted cube iff `lo_t <= v <= hi_t`, and 0 otherwise.
pub fn for_each_range_cube_bounded(
    b: usize,
    lo_t: usize,
    hi_t: usize,
    max_v: usize,
    mut cb: impl FnMut(u8, u8),
) {
    debug_assert!(b >= 1 && b <= 5 && max_v < (1usize << b));
    let hi_eff = hi_t.min(max_v);
    if lo_t > hi_eff {
        return;
    }
    fn rec(
        j: usize,
        lo: usize,
        mask: u8,
        val: u8,
        lo_t: usize,
        hi_t: usize,
        m: usize,
        cb: &mut impl FnMut(u8, u8),
    ) {
        let hi = lo + (1usize << j) - 1;
        let hi_r = hi.min(m);
        if lo > hi_r || hi_r < lo_t || lo > hi_t {
            return;
        }
        if lo >= lo_t && hi_r <= hi_t {
            cb(mask, val);
            return;
        }
        let bit = j - 1;
        let mid = lo + (1usize << bit);
        if mid > m {
            rec(bit, lo, mask, val, lo_t, hi_t, m, cb);
        } else {
            rec(bit, lo, mask | (1u8 << bit), val, lo_t, hi_t, m, cb);
            rec(bit, mid, mask | (1u8 << bit), val | (1u8 << bit), lo_t, hi_t, m, cb);
        }
    }
    rec(b, 0, 0, 0, lo_t, hi_eff, max_v, &mut cb);
}

#[inline]
fn mcx_ccx_est(k: usize) -> usize {
    if k <= 1 { 0 } else if k == 2 { 1 } else { 4 * (k - 2) }
}

/// Emit `tgt ^= all(base_ctrls) & [v_reg > pos]` via exact disjoint prefix cubes (ZERO `in_e`!).
/// When `OPT_DIRECT_B5` is enabled, uses `max_v` don't-care minimization and exact complementation if cheaper.
fn emit_direct_gt_mcx(
    e: &mut Emit,
    v_reg: &[u16],
    max_v: usize,
    pos: usize,
    base_ctrls: &[u16],
    tgt: u16,
    dpool: &[u16],
) {
    let b = v_reg.len();
    let mut negs = [0u16; 5];
    let mut cc = [0u16; 9];
    let nb = base_ctrls.len();
    cc[..nb].copy_from_slice(base_ctrls);
    let mut emit_cube = |e: &mut Emit, mask: u8, val: u8| {
        let mut nn = 0usize;
        let mut nc = nb;
        for bit in 0..b {
            if (mask >> bit) & 1 == 1 {
                cc[nc] = v_reg[bit];
                nc += 1;
                if (val >> bit) & 1 == 0 {
                    negs[nn] = v_reg[bit];
                    nn += 1;
                }
            }
        }
        e.xs(&negs[..nn]);
        e.mcx_dirty(&cc[..nc], tgt, dpool);
        e.xs(&negs[..nn]);
    };
    if !OPT_DIRECT_B5.load(Ordering::Relaxed) {
        for_each_gt_cube(b, pos, |mask, val| emit_cube(e, mask, val));
        return;
    }
    let m = max_v.min((1usize << b) - 1);
    if pos + 1 > m {
        return;
    }
    let mut dir_cubes = [(0u8, 0u8); 8];
    let mut n_dir = 0usize;
    let mut cost_dir = 0usize;
    for_each_range_cube_bounded(b, pos + 1, m, m, |mask, val| {
        dir_cubes[n_dir] = (mask, val);
        n_dir += 1;
        cost_dir += mcx_ccx_est(nb + mask.count_ones() as usize);
    });
    let mut cmp_cubes = [(0u8, 0u8); 8];
    let mut n_cmp = 0usize;
    let mut cost_cmp = mcx_ccx_est(nb);
    for_each_range_cube_bounded(b, 0, pos, m, |mask, val| {
        cmp_cubes[n_cmp] = (mask, val);
        n_cmp += 1;
        cost_cmp += mcx_ccx_est(nb + mask.count_ones() as usize);
    });
    if cost_cmp < cost_dir {
        e.mcx_dirty(base_ctrls, tgt, dpool);
        for &(mask, val) in &cmp_cubes[..n_cmp] {
            emit_cube(e, mask, val);
        }
    } else {
        for &(mask, val) in &dir_cubes[..n_dir] {
            emit_cube(e, mask, val);
        }
    }
}

/// Emit `cswap(a, b)` controlled on `all(base_ctrls) & [v_reg > pos]` via exact disjoint prefix cubes!
fn emit_direct_gt_cswap(
    e: &mut Emit,
    v_reg: &[u16],
    max_v: usize,
    pos: usize,
    base_ctrls: &[u16],
    qa: u16,
    qb: u16,
    dpool: &[u16],
) {
    let b = v_reg.len();
    let mut negs = [0u16; 5];
    let mut cc = [0u16; 9];
    let nb = base_ctrls.len();
    cc[..nb].copy_from_slice(base_ctrls);
    let mut emit_cube = |e: &mut Emit, mask: u8, val: u8| {
        let mut nn = 0usize;
        let mut nc = nb;
        for bit in 0..b {
            if (mask >> bit) & 1 == 1 {
                cc[nc] = v_reg[bit];
                nc += 1;
                if (val >> bit) & 1 == 0 {
                    negs[nn] = v_reg[bit];
                    nn += 1;
                }
            }
        }
        e.xs(&negs[..nn]);
        e.cswap(&cc[..nc], qa, qb, dpool);
        e.xs(&negs[..nn]);
    };
    if !OPT_DIRECT_B5.load(Ordering::Relaxed) {
        for_each_gt_cube(b, pos, |mask, val| emit_cube(e, mask, val));
        return;
    }
    let m = max_v.min((1usize << b) - 1);
    if pos + 1 > m {
        return;
    }
    let mut dir_cubes = [(0u8, 0u8); 8];
    let mut n_dir = 0usize;
    let mut cost_dir = 0usize;
    for_each_range_cube_bounded(b, pos + 1, m, m, |mask, val| {
        dir_cubes[n_dir] = (mask, val);
        n_dir += 1;
        cost_dir += mcx_ccx_est(nb + 1 + mask.count_ones() as usize);
    });
    let mut cmp_cubes = [(0u8, 0u8); 8];
    let mut n_cmp = 0usize;
    let mut cost_cmp = mcx_ccx_est(nb + 1);
    for_each_range_cube_bounded(b, 0, pos, m, |mask, val| {
        cmp_cubes[n_cmp] = (mask, val);
        n_cmp += 1;
        cost_cmp += mcx_ccx_est(nb + 1 + mask.count_ones() as usize);
    });
    if cost_cmp < cost_dir {
        e.cswap(base_ctrls, qa, qb, dpool);
        for &(mask, val) in &cmp_cubes[..n_cmp] {
            emit_cube(e, mask, val);
        }
    } else {
        for &(mask, val) in &dir_cubes[..n_dir] {
            emit_cube(e, mask, val);
        }
    }
}

// Distribute a single seed into an ordered set of threshold bits.
// Each split is linear in the loans at a fixed address. The difference
// of the two traversals therefore has no dependence on incoming loans.
fn threshold_add_dirty(
    e: &mut Emit, ctl: &[u16], v: &[u16], limit: usize, off: usize,
    a: &[u16], b: &[u16], pool: &[u16],
) -> bool {
    let n = a.len();
    if n < 5 || v.len() > 5 || off+n > limit || pool.len() <= limit { return false; }
    let d = &pool[..=limit];
    if d.iter().any(|q| ctl.contains(q) || a.contains(q) || b.contains(q) || v.contains(q)) {
        return false;
    }
    let transform = e.capture(|s| {
        for (j,&x) in v.iter().enumerate().rev() {
            let step = 1usize << j;
            for lo in (0..=limit).step_by(2*step) {
                if lo+step > limit { continue; }
                s.ccx(x,d[lo],d[lo+step]);
                s.cx(d[lo+step],d[lo]);
            }
        }
        for i in (off+1..limit).rev() { s.cx(d[i+1],d[i]); }
    });
    let toggle = |s: &mut Emit| {
        s.play_rev(&transform);
        s.mcx_dirty(ctl,d[0],&d[1..]);
        s.play(&transform);
    };
    for i in 0..n-1 { e.ccx(b[i],a[i],a[i+1]); }
    for i in 0..n {
        e.ccx(d[off+i+1],a[i],b[i]);
        e.cx(d[off+i+1],b[i]);
    }
    toggle(e);
    for i in (0..n).rev() {
        e.ccx(d[off+i+1],a[i],b[i]);
        if i>0 { e.ccx(b[i-1],a[i-1],a[i]); }
    }
    toggle(e);
    for i in 0..n { e.cx(d[off+i+1],b[i]); }
    true
}

fn masked_add_raw_eng(
    e: &mut Emit,
    en_br: u16,
    ctrl_opt: Option<u16>,
    ctrl_leased: bool,
    src: &[u16],
    e_slots: &[u16],
    off: usize,
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    let max_e = e_slots.len();
    if off >= max_e { return; }
    let l = src.len().min(max_e - off);
    if l == 0 { return; }
    let src = &src[..l];
    let ee = &e_slots[off..off + l];
    masked_linear(e,src,ee,false);
    masked_core(e,en_br,ctrl_opt,ctrl_leased,src,ee,off,max_e,eng,dpool);
    masked_linear(e,src,ee,true);
}

fn masked_linear(e: &mut Emit, a: &[u16], b: &[u16], undo: bool) {
    let n = a.len();
    if !undo {
        for i in 1..n { e.cx(a[i],b[i]); }
        for i in (1..n-1).rev() { e.cx(a[i],a[i+1]); }
    } else {
        for i in 1..n-1 { e.cx(a[i],a[i+1]); }
        for i in 1..n { e.cx(a[i],b[i]); }
    }
}

fn masked_core(
    e: &mut Emit, en_br: u16, ctrl_opt: Option<u16>, ctrl_leased: bool,
    src: &[u16], ee: &[u16], off: usize, max_e: usize, eng: MaskEngine<'_>, dpool: &[u16],
) {
    let l = src.len();
    match eng {
        MaskEngine::Direct { v_reg, max_v } => {
            let limit = if OPT_DIRECT_B5.load(Ordering::Relaxed) { max_v } else { (1usize << v_reg.len())-1 };
            let mut ctl = vec![en_br];
            if let Some(c) = ctrl_opt {
                if !ctrl_leased { ctl.clear(); }
                ctl.push(c);
            }
            if (l >= 12 || ctl.len() == 2 && l >= 6) && 2*l >= limit
                && threshold_add_dirty(e,&ctl,v_reg,limit,off,src,ee,dpool) { return; }
            let write_bit = |e: &mut Emit, pos: usize, s: u16, t: u16| {
                if let Some(c) = ctrl_opt {
                    if ctrl_leased {
                        emit_direct_gt_mcx(e, v_reg, max_v, pos, &[en_br, c, s], t, dpool);
                    } else {
                        emit_direct_gt_mcx(e, v_reg, max_v, pos, &[c, s], t, dpool);
                    }
                } else {
                    emit_direct_gt_mcx(e, v_reg, max_v, pos, &[en_br, s], t, dpool);
                }
            };
            if l == 1 {
                write_bit(e, off, src[0], ee[0]);
                return;
            }
            for t in 0..l - 1 { e.ccx(ee[t], src[t], src[t + 1]); }
            for t in (1..l).rev() {
                write_bit(e, off + t, src[t], ee[t]);
                e.ccx(ee[t - 1], src[t - 1], src[t]);
            }
            write_bit(e, off, src[0], ee[0]);
        }
        MaskEngine::Precomputed { mask } => {
            let write_bit = |e: &mut Emit, pos: usize, s: u16, t: u16| {
                let m = mask[pos];
                if let Some(c) = ctrl_opt {
                    if pos == 0 {
                        e.mcx_dirty(&[c, m, s], t, dpool);
                    } else {
                        // When m is true the preceding threshold is one.
                        // Borrow it for the product and cancel that one.
                        let prev = mask[pos-1];
                        e.ccx(c, s, prev);
                        e.ccx(m, prev, t);
                        e.ccx(c, s, prev);
                        e.cx(m, t);
                    }
                } else {
                    e.ccx(m, s, t);
                }
            };
            if l == 1 {
                write_bit(e, off, src[0], ee[0]);
                return;
            }
            for t in 0..l - 1 { e.ccx(ee[t], src[t], src[t + 1]); }
            for t in (1..l).rev() {
                write_bit(e, off + t, src[t], ee[t]);
                e.ccx(ee[t - 1], src[t - 1], src[t]);
            }
            write_bit(e, off, src[0], ee[0]);
        }
        MaskEngine::Prefix { v_reg, in_e, pref, in_e_guarded, max_v } => {
            // 1-sweep Takahashi masked adder (`5 * l` CCX instead of `14 * l`!):
            // Forward & closing `ee[t] ^= src[t]` are unmasked `CX` (`0` CCX); carries for `t < v`
            // never depend on `t >= v`, and the single downward sweep writes `ee[t]` iff `in_e == 1`!
            let mv = max_v.max(max_e);
            // With too few prefixes, a dirty unary threshold costs less
            // than one multi-control equality at every bit of a long row.
            if in_e_guarded.is_none() && v_reg.len().saturating_sub(pref.len()) >= 3
                && 2*l >= mv {
                let mut ctl = vec![en_br];
                if let Some(c) = ctrl_opt { ctl.push(c); }
                if threshold_add_dirty(e,&ctl,v_reg,mv,off,src,ee,dpool) { return; }
            }
            let direct = |pos: usize| in_e_guarded.is_none() && v_reg.len() <= 5
                && pos.min(mv-pos-1) >= 2;
            let mut eq = if let Some(g) = in_e_guarded {
                EqPrefix::new_guarded(g, en_br, v_reg, pref, dpool)
            } else {
                EqPrefix::new(en_br, v_reg, pref, dpool)
            };
            let write_bit = |e: &mut Emit, s: u16, t: u16| {
                match (in_e_guarded, ctrl_opt) {
                    (Some(g), Some(c)) => e.mcx_dirty(&[g, c, in_e, s], t, dpool),
                    (Some(g), None) => e.mcx_dirty(&[g, in_e, s], t, dpool),
                    (None, Some(c)) => e.mcx_dirty(&[c, in_e, s], t, dpool),
                    (None, None) => e.ccx(in_e, s, t),
                }
            };
            if l == 1 {
                if direct(off) {
                    emit_direct_gt_mcx(e, v_reg, mv, off, &[en_br], in_e, dpool);
                } else if off + 1 == mv {
                    eq.emit_eq(e, mv, in_e);
                } else if off + 1 <= mv - off {
                    e.cx(en_br, in_e);
                    for z in 0..=off { eq.emit_eq(e, z, in_e); }
                } else {
                    for z in off + 1..=mv { eq.emit_eq(e, z, in_e); }
                }
                write_bit(e, src[0], ee[0]);
                if direct(off) {
                    emit_direct_gt_mcx(e, v_reg, mv, off, &[en_br], in_e, dpool);
                } else if off + 1 == mv {
                    eq.emit_eq(e, mv, in_e);
                } else if off + 1 <= mv - off {
                    for z in (0..=off).rev() { eq.emit_eq(e, z, in_e); }
                    e.cx(en_br, in_e);
                } else {
                    for z in (off + 1..=mv).rev() { eq.emit_eq(e, z, in_e); }
                }
                eq.finish(e);
                return;
            }
            for t in 0..l - 1 { e.ccx(ee[t], src[t], src[t + 1]); }
            // Initialize `in_e = en_br & [off + l - 1 < v]` (`[v >= off + l]`)
            let top = off + l;
            if direct(top-1) {
                emit_direct_gt_mcx(e, v_reg, mv, top-1, &[en_br], in_e, dpool);
            } else if top == mv {
                eq.emit_eq(e, mv, in_e);
            } else if top <= mv - top + 1 {
                e.cx(en_br, in_e);
                for z in 0..top { eq.emit_eq(e, z, in_e); }
            } else {
                for z in top..=mv { eq.emit_eq(e, z, in_e); }
            }
            // Single downward sweep: write `ee[t]` iff `in_e`, undo carry, step `in_e` to `t - 1`
            for t in (1..l).rev() {
                write_bit(e, src[t], ee[t]);
                e.ccx(ee[t - 1], src[t - 1], src[t]);
                eq.emit_eq(e, off + t, in_e);
            }
            write_bit(e, src[0], ee[0]);
            // Uncompute `in_e = en_br & [off < v]` (`[v >= off + 1]`)
            if direct(off) {
                emit_direct_gt_mcx(e, v_reg, mv, off, &[en_br], in_e, dpool);
            } else if off + 1 <= mv - off {
                for z in (0..=off).rev() { eq.emit_eq(e, z, in_e); }
                e.cx(en_br, in_e);
            } else {
                for z in off + 1..=mv { eq.emit_eq(e, z, in_e); }
            }
            eq.finish(e);
        }
    }
}

// Extend the equality tree when the two carry wires are globally clean.
fn row_engine<'a>(eng: MaskEngine<'a>, more: &'a [u16]) -> MaskEngine<'a> {
    match eng {
        MaskEngine::Prefix { v_reg, in_e, max_v, .. } =>
            MaskEngine::Prefix { v_reg, in_e, pref: more, in_e_guarded: None, max_v },
        _ => eng,
    }
}

// Add into the contiguous selected part of (hi || lo) with one carry
// ladder. The upper enable implies the lower enable on every live bit.
// A borrowed source extension is subtracted only above its own offset.
fn joined_add(
    e: &mut Emit, en: u16, row: u16, xi: u16, br2: u16, second: bool,
    src: &[u16], lo: &[u16], hi: &[u16], eng: MaskEngine<'_>, pool: &[u16],
) {
    let k = lo.len();
    let n = k + hi.len();
    debug_assert!(k > 0 && src.len() >= k && n > k);
    let end = n.min(src.len());
    let (pad, rest) = pool.split_at(n-end);
    let a = [&src[..end], pad].concat();
    let b = [lo,hi].concat();
    // en*xi -> (en XOR br2)*xi or br2*xi. The row wire is
    // globally valid even if the carry wires are leased.
    let switch = |s: &mut Emit| {
        if second { s.ccx(en, xi, row); }
        s.ccx(br2, xi, row);
    };
    let (gate, extra) = match eng {
        MaskEngine::Precomputed { .. } => (en,Some(row)),
        _ => (row,None),
    };
    masked_linear(e, &a, &b, false);
    for i in 0..k { e.ccx(b[i], a[i], a[i+1]); }
    switch(e);
    masked_core(e, gate, extra, false, &a[k..], hi, 0, hi.len(), eng, rest);
    switch(e);
    for i in (0..k).rev() {
        e.ccx(b[i], a[i], a[i+1]);
        e.ccx(row, a[i], b[i]);
    }
    masked_linear(e, &a, &b, true);
    if !pad.is_empty() {
        switch(e);
        e.reverse(|s| masked_add_raw_eng(s,gate,extra,false,pad,hi,end-k,eng,rest));
        switch(e);
    }
}

fn masked_add_off_eng_ex(
    e: &mut Emit,
    en_br: u16,
    ctrl: u16,
    ctrl_leased: bool,
    src: &[u16],
    e_slots: &[u16],
    off: usize,
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    let max_e = e_slots.len();
    if off >= max_e || src.is_empty() { return; }
    let (eff_en, eff_ctrl) = match eng {
        MaskEngine::Prefix { .. } | MaskEngine::Direct { .. } if !ctrl_leased => (ctrl, None),
        _ => (en_br, Some(ctrl)),
    };
    let rem = max_e - off;
    if src.len() >= rem {
        masked_add_raw_eng(e, eff_en, eff_ctrl, ctrl_leased, &src[..rem], e_slots, off, eng, dpool);
        return;
    }
    let ls = src.len();
    let pad = rem - ls;
    let d_pad = &dpool[..pad];
    let d_rest = &dpool[pad..];
    let mut padded = Vec::with_capacity(rem);
    padded.extend_from_slice(src);
    padded.extend_from_slice(d_pad);
    masked_add_raw_eng(e, eff_en, eff_ctrl, ctrl_leased, &padded, e_slots, off, eng, d_rest);
    let rev_rows = e.capture(|sub| {
        masked_add_raw_eng(sub, eff_en, eff_ctrl, ctrl_leased, d_pad, e_slots, off + ls, eng, d_rest);
    });
    e.play_rev(&rev_rows);
}

fn masked_add_off_eng(
    e: &mut Emit,
    en_br: u16,
    ctrl: u16,
    src: &[u16],
    e_slots: &[u16],
    off: usize,
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    masked_add_off_eng_ex(e, en_br, ctrl, false, src, e_slots, off, eng, dpool);
}

fn masked_sub_off_eng_ex(
    e: &mut Emit,
    en_br: u16,
    ctrl: u16,
    ctrl_leased: bool,
    src: &[u16],
    e_slots: &[u16],
    off: usize,
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    let rows = e.capture(|sub| {
        masked_add_off_eng_ex(sub, en_br, ctrl, ctrl_leased, src, e_slots, off, eng, dpool);
    });
    e.play_rev(&rows);
}

fn masked_sub_off_eng(
    e: &mut Emit,
    en_br: u16,
    ctrl: u16,
    src: &[u16],
    e_slots: &[u16],
    off: usize,
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    masked_sub_off_eng_ex(e, en_br, ctrl, false, src, e_slots, off, eng, dpool);
}

/// Fast masked dirty decrement on `e_slots[0..v]` controlled on `ctrl` using TWO UNCONTROLLED
/// 1-sweep masked Takahashi adders + unmasked `CX` flips (`6 * max_e` Precomputed / `10 * max_e` Prefix!).
fn masked_dec_eng_gated(
    e: &mut Emit,
    en_br: u16,
    ctrl: u16,
    gate: Option<(u16, bool)>, // Some((q, invert)) -> fire only when (q ^ invert) == 1 && ctrl == 1
    e_slots: &[u16],
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    let max_e = e_slots.len();
    if max_e == 0 { return; }
    if let (MaskEngine::Precomputed { mask }, None) = (eng, gate) {
        // A live mask bit certifies every lower mask bit as one.
        // Cache complemented prefix carries in those lower bits. Undo
        // each cache entry before using it to guard its own write.
        e.reverse(|s| {
            for i in 0..max_e-1 {
                let prev = if i == 0 { ctrl } else { mask[i-1] };
                s.ccx(prev, e_slots[i], mask[i]);
                s.x(mask[i]);
            }
            for i in (0..max_e).rev() {
                let prev = if i == 0 { ctrl } else { mask[i-1] };
                if i+1 < max_e {
                    s.x(mask[i]);
                    s.ccx(prev, e_slots[i], mask[i]);
                }
                s.ccx(prev, mask[i], e_slots[i]);
            }
        });
        return;
    }
    if let MaskEngine::Direct { v_reg, .. } = eng {
        if max_e == 1 && v_reg.len() == 1 {
            let bit = v_reg[0];
            if let Some((g, inv)) = gate {
                if inv { e.x(g); }
                e.mcx_dirty(&[en_br, ctrl, g, bit], e_slots[0], dpool);
                if inv { e.x(g); }
            } else {
                e.mcx_dirty(&[en_br, ctrl, bit], e_slots[0], dpool);
            }
            return;
        }
    }
    let d_e = &dpool[..max_e];
    let d_rest = &dpool[max_e..];
    // In the masked adder's linear coordinates, simultaneous word
    // complements affect only d[0], d[1] and b[0].
    let flip = |s: &mut Emit| {
        let mut invert = |q| {
            if let Some((g,_)) = gate { s.ccx(g,ctrl,q); } else { s.cx(ctrl,q); }
        };
        invert(d_e[0]);
        if max_e >= 2 { invert(d_e[1]); }
        invert(e_slots[0]);
    };
    let inverted = gate.and_then(|(g,inv)| inv.then_some(g));
    let core = |s: &mut Emit| {
        masked_core(s,en_br,None,false,d_e,e_slots,0,max_e,eng,d_rest);
    };
    masked_linear(e,d_e,e_slots,false);
    if let Some(g) = inverted { e.x(g); }
    flip(e);
    if let Some(g) = inverted { e.x(g); }
    e.reverse(core);
    if let Some(g) = inverted { e.x(g); }
    flip(e);
    if let Some(g) = inverted { e.x(g); }
    core(e);
    masked_linear(e,d_e,e_slots,true);
}

fn masked_dec_eng(
    e: &mut Emit,
    en_br: u16,
    ctrl: u16,
    e_slots: &[u16],
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    masked_dec_eng_gated(e, en_br, ctrl, None, e_slots, eng, dpool);
}

fn masked_inc_eng_gated(
    e: &mut Emit,
    en_br: u16,
    ctrl: u16,
    gate: Option<(u16, bool)>,
    e_slots: &[u16],
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    let rows = e.capture(|sub| {
        masked_dec_eng_gated(sub, en_br, ctrl, gate, e_slots, eng, dpool);
    });
    e.play_rev(&rows);
}

fn masked_inc_eng(
    e: &mut Emit,
    en_br: u16,
    ctrl: u16,
    e_slots: &[u16],
    eng: MaskEngine<'_>,
    dpool: &[u16],
) {
    masked_inc_eng_gated(e, en_br, ctrl, None, e_slots, eng, dpool);
}

// Stream X through a zero extension, multiplying by the enabled odd
// factor M = 2D+1. Before each digit C < M. Write y = (C+x) mod 2,
// then C' = floor(C/2) + x*(D+!y). The reversed division step erases
// x because 2C'+y >= M iff x=1. Only wire names move between digits.
fn odd_rows(e: &mut Emit, en: u16, x: &[u16], factor: &[u16], ext: &[u16],
            carry: u16, dirty: &[u16], sign: Option<u16>, sel: u16) {
    let n = factor.len();
    if let Some(s) = sign { e.ccx(en, x[x.len()-1], s); }
    debug_assert!(n > 0 && n <= ext.len());
    if n > 1 {
        // Divide the full product from the high end. C holds a
        // non-restoring remainder and each extracted sign gives one
        // quotient bit. Feed zero digits on the disabled sector.
        let a = &factor[1..];
        e.reverse(|s| {
            let mut ring = [&ext[..n], &[carry]].concat();
            let select = |t: &mut Emit, i: usize| {
                if i==x.len()-1 { t.x(sel); }
                else { t.ccx(en,x[i+1],sel); }
            };
            for i in (0..x.len()).rev() {
                ring.rotate_right(1);
                let b = &ring;
                s.cswap(&[en],x[i],b[0],dirty);
                if i==x.len()-1 {
                    for j in 1..n { s.cx(a[j-1],b[j]); }
                    s.cx(a[n-2],b[n]);
                    for j in (1..n-1).rev() { s.cx(a[j-1],a[j]); }
                    s.x(a[0]);
                    select(s,i);
                    for &v in &b[1..n] { s.cx(sel,v); }
                } else {
                    // The old top source mask supplies the high
                    // carry term. The other masks differ by a[j].
                    s.cx(sel,b[n]);
                    select(s,i);
                    for j in 1..n {
                        s.cx(a[j-1],b[j]);
                        s.cx(sel,b[j]);
                    }
                    select(s,i+1);
                }
                s.x(b[0]);
                s.cx(sel,b[0]);
                // Add the odd word with an implicit low one.
                s.cx(b[0],a[0]);
                for j in 1..n-1 { s.ccx(b[j],a[j-1],a[j]); }
                s.ccx(b[n-1],a[n-2],b[n]);
                for j in (1..n-1).rev() {
                    s.cx(a[j],b[j+1]);
                    s.ccx(b[j],a[j-1],a[j]);
                }
                s.cx(a[0],b[1]);
                s.cx(b[0],a[0]);
                s.x(b[0]);
                s.x(b[n]);
                s.cswap(&[en],x[i],b[n],dirty);
            }
            s.x(a[0]);
            for j in 1..n-1 { s.cx(a[j-1],a[j]); }
            for &v in &ring[..n] { s.cx(sel,v); }
            select(s,0);
            // Exact divisibility leaves either zero or -M. Remove
            // that residue together with the last source mask.
            s.ccx(en,x[0],sel);
            s.cx(sel,ring[0]);
            for j in 1..n {
                s.x(ring[j]);
                s.cx(sel,ring[j]);
                s.ccx(sel,a[j-1],ring[j]);
            }
            s.ccx(en,x[0],sel);
        });
    }
    // Multiplying a signed input changes the high word by -M if negative.
    if let Some(s) = sign {
        e.csub_asym(&[s], factor, ext, carry, dirty);
        e.ccx(en, ext[ext.len()-1], s);
    }
}

// Borrow the SAME low remainder on both sides of an exact replacement.
// For a subtraction, reflect the remainder together with the product.
// With fire clear the two divisions use the same operand and cancel.
fn offset_replace(e:&mut Emit,en:u16,x:&[u16],a:&[u16],b:&[u16],free:&[u16],
                  pool:&[u16],plus:Option<u16>) {
    assert_eq!(a.len().abs_diff(b.len()),1);
    let n=a.len().max(b.len());
    let (pad,tmp)=(free[0],free[1]);
    let mut aa=a.to_vec();
    let mut bb=b.to_vec();
    if aa.len()<n {aa.push(pad);}
    if bb.len()<n {bb.push(pad);}
    let d=n.saturating_sub(free.len()-2);
    // At most 24 missing leading bits in the old denominator.
    // The larger coefficient on fire is at least 2^(k-1).
    assert!(d==0 || d+25<=n-1);
    let (offset,dirty)=pool.split_at(d);
    let z=[offset,&free[2..2+n-d],x].concat();
    // During translation both factors are available as restored loans.
    let work=[dirty,&aa,&bb].concat();
    let neg=|s:&mut Emit| {
        s.cx(en,tmp);
        if let Some(q)=plus {s.ccx(en,q,tmp);}
    };
    // Absorb the small constant into the remainder on the large
    // factor. Up to 32 loan digits the complemented product already
    // has the correct bias. Longer loans need only a suffix increment.
    let lifted=n>=35;
    let wide=d>32;
    let bias=|s:&mut Emit| {
        let k=0x1000003d1u64;
        let l=34.max(d+1);
        if d==0 {
            for i in 1..33 {if k>>i&1!=0 {s.cx(en,z[i]);}}
            if let Some(q)=plus {s.ccx(en,q,z[0]);}
            return;
        }
        if !wide || plus.is_some() {
            neg(s);
            for &v in &z[..if wide {d}else{l}] {s.cx(tmp,v);}
            neg(s);
        }
        if n-l>=l {
            let src=&z[l..2*l];
            let load=|s:&mut Emit| {
                for i in 0..33 {if k>>i&1!=0 {s.cx(en,src[i]);}}
            };
            load(s);
            s.add_mod(src,&z[..l]);
            load(s);
        } else {
            s.reverse(|u|u.csub_const_naf_hybrid(&[en],&z[..l],&to_naf_u64(k),&z[l..n],&work));
        }
    };
    if lifted && plus.is_none(){bias(e);}
    e.reverse(|s|decode_high(s,&bb,0,&z,dirty));
    neg(e);
    for &v in &z {e.cx(tmp,v);}
    if wide {e.cinc_dirty(&[tmp],&z[d..],&work);}
    neg(e);
    if !lifted {e.csub_const_naf(&[en],&z,&[(32,false),(10,false),(6,true),(4,false)],&work);}
    e.cinc_dirty(&[en],&z[256..],dirty);
    if plus.is_none() {
        // Convert the signed quotient to its unsigned encoding.
        e.ccx(en,*z.last().unwrap(),tmp);
        e.cadd_mod(&[tmp],&aa,&z[x.len()..],dirty);
    }
    let select=|s:&mut Emit| {
        s.x(en);
        for (&u,&v) in aa.iter().zip(&bb) {s.cswap(&[en],u,v,dirty);}
        s.x(en);
    };
    select(e);
    decode_high(e,&aa,0,&z,dirty);
    select(e);
    if plus.is_none() {e.ccx(en,*x.last().unwrap(),tmp);}
    if plus.is_some() && lifted {e.reverse(bias);}
    else if let Some(q)=plus {e.ccx(en,q,z[0]);}
    else if wide {for &v in offset {e.cx(en,v);}}
}

// Full product on the fast walk's exact image. Both odd units use
// implicit low ones, leaving their physical low bits for parity and shift.
fn compact_product(e:&mut Emit,en:u16,x:&[u16],a:&[u16],b:&[u16],
                   free:&[u16],pool:&[u16],signed:bool,add:Option<u16>) {
    let v=[&a[..1],&free[..4]].concat();
    let (tmp,carry)=(free[4],free[5]);
    let ext=&free[6..6+a.len().max(b.len())];
    let z=[x,ext].concat();
    let side=b[0];
    let rem=[&a[..1],&b[1..]].concat();
    let prep=|s:&mut Emit| {
        norm_implicit_tmp(s,&[en,side],a,&v,pool,Some(tmp));
        s.x(side);
        s.ccx(en,side,a[0]);
        norm_implicit_tmp(s,&[en,side],&rem,&v,pool,Some(tmp));
        s.x(side);
    };
    prep(e);
    odd_rows(e,en,x,b,ext,carry,pool,None,tmp);
    e.x(side);
    e.reverse(|u|u.right_clean(&[en,side],&z,&v,tmp,false,pool));
    e.x(side);
    if let Some(q)=add {
        e.x(q); e.ccx(en,q,tmp); e.x(q);
        for &w in &z {e.cx(tmp,w);}
        e.cinc_dirty(&[tmp],&z,pool);
        e.x(q); e.ccx(en,q,tmp); e.x(q);
        e.csub_const_u64(&[en],&z,0x1000003d1,pool);
    } else {
        for &w in &z {e.cx(en,w);}
        e.csub_const_u64(&[en],&z,0x1000003d0,pool);
    }
    if z.len()>256 {e.cinc_dirty(&[en],&z[256..],pool);}
    for (i,&bit) in v.iter().enumerate().rev(){
        let j=1<<i;
        e.mcx_dirty(&[en,side,bit],tmp,pool);
        e.crot_right(&[tmp],&z,j,pool);
        if signed {
            let high=z.len()-j;
            for &q in &z[high..]{e.ccx(tmp,z[high-1],q);}
        }
        e.mcx_dirty(&[en,side,bit],tmp,pool);
    }
    if signed {
        let high=ext[a.len()];
        e.ccx(en,high,tmp);
        e.cadd_mod(&[tmp],&[&[en][..],&a[1..]].concat(),&ext[..a.len()],pool);
        e.ccx(en,high,tmp);
    }
    e.reverse(|u|odd_rows(u,en,x,a,ext,carry,pool,None,tmp));
    if signed {e.ccx(en,x[x.len()-1],ext[a.len()]);}
    e.reverse(prep);
}

/// Zero-mask unmasked `(E || X)` `case123_replace` whenever `free_clean` can host `W = max(la, lb)` clean bits!
/// Eliminates ALL masked arithmetic, `EqPrefix` sweeps, and carry-mask overhead (`~20x` faster for `k <= 59`!).
fn case123_unmasked(
    e: &mut Emit,
    p: &WalkParams,
    ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    add_b: Option<u16>,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let lb = b_reg.len();
    let w = la.max(lb);
    let b_need = ceil_log2(w);
    let mut pos = 0usize;
    let en = free_clean[pos]; pos += 1;
    let br1 = free_clean[pos]; pos += 1;
    let br2 = free_clean[pos]; pos += 1;
    let c_bit = free_clean[pos]; pos += 1;
    let carry = free_clean[pos]; pos += 1;
    let v_reg = &free_clean[pos..pos + b_need]; pos += b_need;
    let always_add = add_b == Some(NONE);
    let neg_z = if let Some(q_add) = add_b.filter(|&q| q != NONE) {
        let nz = free_clean[pos]; pos += 1;
        Some((nz, q_add))
    } else {
        None
    };
    let s_tmp = if sign_cleanup {
        let st = free_clean[pos]; pos += 1;
        Some(st)
    } else {
        None
    };
    let e_buf = &free_clean[pos..pos + w]; pos += w;
    let extra_clean = &free_clean[pos..];

    let mut xe: Vec<u16> = Vec::with_capacity(m_x + w);
    xe.extend_from_slice(x_reg);
    xe.extend_from_slice(e_buf);
    let w_tot = m_x + w;

    let add_excl: Vec<u16> = add_b.filter(|&q| q != NONE).into_iter().collect();
    let dpool = make_dirty(dirty, extra_clean, &[&free_clean[..pos], x_reg, a_reg, b_reg, &add_excl]);
    let dpool_hyb = make_dirty(dirty, &[], &[free_clean, x_reg, a_reg, b_reg, &add_excl]);

    // 1. Setup `en`, `br1 = en & B[0]`, `br2 = en & !B[0]`, `nz`, normalize `A` (br1) or `B` (br2)
    e.mcx_dirty(ctrls, en, &dpool);
    e.ccx(en, b_reg[0], br1);
    e.cx(en, br2);
    e.cx(br1, br2);
    if let Some((nz, q_add)) = neg_z {
        e.x(q_add);
        e.ccx(en, q_add, nz);
        e.x(q_add);
    }
    e.right_clean(&[br1], a_reg, v_reg, c_bit, true, &dpool);
    e.right_clean(&[br2], b_reg, v_reg, c_bit, true, &dpool);

    // The extension starts zero and receives the high product.
    odd_rows(e,en,x_reg,b_reg,e_buf,carry,&dpool_hyb,None,c_bit);

    // 3. Branch 2 ONLY: `barrel_rot_left` `(E || X)` by `b = v_reg` (top `b` bits of `E` are `0^b`!)
    e.reverse(|s| s.right_clean(&[br2], &xe, v_reg, c_bit, false, &dpool));

    // 4. SHARED UNMASKED `xe <- (P +/- xe) mod 2^{w_tot}`
    let mut dpool_xe = dpool.clone();
    dpool_xe.extend_from_slice(a_reg);
    dpool_xe.extend_from_slice(b_reg);
    let mut dpool_xe_hyb = dpool_hyb.clone();
    dpool_xe_hyb.extend_from_slice(a_reg);
    dpool_xe_hyb.extend_from_slice(b_reg);
    let use_naf_hyb = OPT_MAC_CAND.load(Ordering::Relaxed) && !extra_clean.is_empty();
    if p.c_p==0x1000003d1 && w_tot>=33 && extra_clean.len()>=33 {
        // Complementing Z supplies -Z-1. Lower the bias by one
        // in that sector and propagate just one high borrow.
        let (bias,tmp)=extra_clean.split_at(33);
        let neg=if always_add {None} else {Some(neg_z.map_or(en,|t|t.0))};
        if let Some(q)=neg {for &bit in &xe { e.cx(q,bit); }}
        let load=|s:&mut Emit| {
            for (j,&bit) in bias.iter().enumerate() {
                if (p.c_p>>j)&1!=0 {s.cx(en,bit);}
            }
            if let Some(q)=neg {s.cx(q,bias[0]);}
        };
        load(e);
        e.sub_cout(bias,&xe[..33],c_bit);
        e.cdec_hybrid(&[c_bit],&xe[33..],tmp,&dpool_xe_hyb);
        e.xs(&xe[..33]);
        e.clt(&[],&xe[..33],bias,c_bit,&dpool_xe_hyb);
        e.xs(&xe[..33]);
        load(e);
    } else if always_add {
        if use_naf_hyb {
            e.csub_const_naf_hybrid(&[en], &xe, &p.c_naf, extra_clean, &dpool_xe_hyb);
        } else {
            e.csub_const_naf(&[en], &xe, &p.c_naf, &dpool_xe);
        }
    } else if let Some((nz, _)) = neg_z {
        for &q in &xe { e.cx(nz, q); }
        if use_naf_hyb {
            e.csub_const_naf_hybrid(&[en], &xe, &p.c_naf, extra_clean, &dpool_xe_hyb);
        } else {
            e.csub_const_naf(&[en], &xe, &p.c_naf, &dpool_xe);
        }
        e.cinc_hybrid(&[nz], &xe, extra_clean, &dpool_xe_hyb);
    } else {
        for &q in &xe { e.cx(en, q); }
        if use_naf_hyb {
            e.csub_const_naf_hybrid(&[en], &xe, &p.cm1_naf, extra_clean, &dpool_xe_hyb);
        } else {
            e.csub_const_naf(&[en], &xe, &p.cm1_naf, &dpool_xe);
        }
    }
    if w_tot > p.n {
        e.cinc_hybrid(&[en], &xe[p.n..w_tot], extra_clean, &dpool_xe_hyb);
    }

    // 5. Branch 1 ONLY: arithmetic right-shift `xe` by `a = v_reg`!
    if let Some(st) = s_tmp {
        e.ccx(br1, xe[w_tot - 1], st);
    }
    e.right_clean(&[br1], &xe, v_reg, c_bit, false, &dpool);
    if let Some(st) = s_tmp {
        if la>1 {
            let suffix:Vec<_>=xe.iter().rev().take(la-1).copied().collect();
            threshold_layer(e,&[st],v_reg,&suffix,None,&dpool);
        }
    }

    // Reverse the signed or unsigned product on its promised image.
    // This also clears the extension, including the sign correction.
    if sign_cleanup { e.cx(en,br2); e.cx(br1,br2); }
    e.reverse(|s| odd_rows(s,en,x_reg,a_reg,e_buf,carry,&dpool_hyb,sign_cleanup.then_some(br2),c_bit));
    if sign_cleanup { e.cx(br1,br2); e.cx(en,br2); }
    if let Some(st) = s_tmp {
        e.ccx(br1, x_reg[m_x - 1], st);
    }

    // 8. Un-normalize `B` / `A`, uncompute `nz`, `br2`, `br1`, `en`!
    e.reverse(|s| s.right_clean(&[br2], b_reg, v_reg, c_bit, true, &dpool));
    e.reverse(|s| s.right_clean(&[br1], a_reg, v_reg, c_bit, true, &dpool));
    if let Some((nz, q_add)) = neg_z {
        e.x(q_add);
        e.ccx(en, q_add, nz);
        e.x(q_add);
    }
    e.cx(br1, br2);
    e.cx(en, br2);
    e.ccx(en, b_reg[0], br1);
    e.mcx_dirty(ctrls, en, &dpool);
}

// One signed translation in the adjacent-difference basis.
// The low source digit and selector supply a virtual carry-in.
// At the peak the last carry only feeds a linear sum. Deposit
// its nonlinear part directly instead of making and undoing a copy.
fn sum_ladder(e:&mut Emit,h:&[u16],dst:&[u16],a:u16,b:u16) {
    let k=dst.len();
    if k==0 {return;}
    if k==1 {
        e.cx(h[0],dst[0]);
        e.ccx(a,b,dst[0]);
        return;
    }
    e.ccx(a,b,h[0]);
    for j in 1..k-1 { e.ccx(dst[j-1],h[j-1],h[j]); }
    e.cx(h[k-1],dst[k-1]);
    e.ccx(dst[k-2],h[k-2],dst[k-1]);
    for j in (1..k-1).rev() {
        e.cx(h[j],dst[j]);
        e.ccx(dst[j-1],h[j-1],h[j]);
    }
    e.cx(h[0],dst[0]);
    e.ccx(a,b,h[0]);
}

fn reflected_row(s: &mut Emit, a: &[u16], dst: &[u16], sel: u16) {
    let h=&a[1..];
    let k=dst.len();
    for j in 0..k {
        s.cx(h[j],dst[j]);
        s.cx(sel,dst[j]);
    }
    // Inverse of the carry ladder with the low sum omitted.
    s.reverse(|e|sum_ladder(e,h,dst,sel,a[0]));
    for &q in dst { s.cx(sel,q); }
}

// Echo the unknown selector on the linear reflection mask and
// on the virtual low carry. No whole-word conditional negation.
// The caller restores the selector between consecutive rows.
fn loan_rows<F: Fn(&mut Emit,usize,u16,&[u16])>(
    e: &mut Emit, src: &[u16], x: &[u16], pool: &[u16], toggle: F,
    middle: impl FnOnce(&mut Emit),
) {
    loan_prefix(e,src,x,pool,x.len()-1,toggle,middle);
}

fn loan_prefix<F: Fn(&mut Emit,usize,u16,&[u16])>(
    e: &mut Emit, src: &[u16], x: &[u16], pool: &[u16], count:usize, toggle:F,
    middle: impl FnOnce(&mut Emit),
) {
    let n=x.len();
    let c=src.len().min(n);
    debug_assert!(c>=n-c && !pool.is_empty());
    let (pad,loans)=pool.split_at(n-c);
    let (sel,d)=(loans[0],&loans[1..]);
    let run=|s: &mut Emit, a: &[u16], b: &[u16], start: usize, rows: usize| {
        let l=b.len();
        if l<2 || rows==0 { return; }
        let h=&a[1..];
        for j in 0..l-1-rows { s.cx(h[j],b[rows+1+j]); }
        for j in (1..h.len()).rev() { s.cx(h[j-1],h[j]); }
        for i in (0..rows).rev() {
            let dst=&b[i+1..];
            let mask=|s:&mut Emit|for &q in dst {s.cx(sel,q);};
            let bit=if dst.len()==1 {dst[0]} else {h[0]};
            for (&q,&v) in h.iter().zip(dst) {s.cx(q,v);}
            mask(s);
            s.ccx(sel,a[0],bit);
            toggle(s,start+i,sel,d);
            mask(s);
            s.reverse(|t|sum_ladder(t,h,dst,sel,a[0]));
            mask(s);
            toggle(s,start+i,sel,d);
            if dst.len()>1 {s.ccx(sel,a[0],bit);}
            mask(s);
        }
        for j in 1..h.len() { s.cx(h[j-1],h[j]); }
        for j in 0..l-1 { s.cx(h[j],b[j+1]); }
        s.sub_mod(h,&b[1..]);
        if rows<l-1 { s.add_mod(&h[..l-1-rows],&b[rows+1..]); }
    };
    // Process selectors that would be disturbed by the padding
    // correction before touching the high word. The remaining
    // selectors are below both the correction and marker columns.
    let split=n-c;
    run(e,&src[..c],&x[split..],split,count.saturating_sub(split));
    middle(e);
    e.reverse(|s| run(s,pad,&x[c..],0,count.min(split.saturating_sub(1))));
    run(e,&[&src[..c],pad].concat(),x,0,count.min(split));
}

// Borrow the enable itself as the odd digit of the high padding.
// The difference basis changes that digit by the original preceding
// source digit. Restore it only while querying the selector.
fn enabled_rows<F: Fn(&mut Emit,usize,u16,&[u16])>(
    e:&mut Emit,en:u16,src:&[u16],x:&[u16],rows:usize,spare:&[u16],pool:&[u16],toggle:F,
){
    let cut=src.len();
    let n=x.len();
    let lent=n.saturating_sub(cut+1);
    let (pad,rest)=pool.split_at(lent);
    let basis=|s:&mut Emit|if cut<n {for &v in &src[1..] {s.cx(v,en);}};
    if let Some(&flag)=spare.first() {
        if cut<n {e.x(en);}
        let seen=std::cell::Cell::new(false);
        signed_rows(e,src,x,rows,&[flag,en],pad,|s,i,q|{
            let masked=i!=0 || !seen.replace(true);
            if masked {basis(s);}
            toggle(s,i,q,rest);
            if masked {basis(s);}
        });
        if cut<n {e.x(en);}
        return;
    }
    loan_prefix(e,src,x,pool,rows,toggle,|_|{});
}

// A selected digit q adds q*S-H where S=2H+s. The fixed offset
// telescopes across the word and is removed by one subtraction.
// Padding above H is an odd dirty word. Negating it complements
// just the bits above its low one, so the offset stays independent of q.
fn signed_rows<F: Fn(&mut Emit,usize,u16)>(
    e: &mut Emit, src: &[u16], x: &[u16], rows: usize, spare: &[u16], pool: &[u16], toggle: F,
) {
    let n = x.len();
    let sel = spare[0];
    let cut = src.len();
    let lent = n.saturating_sub(cut+1);
    let word = [&src[1..],&spare[1..2],&pool[..lent]].concat();
    let h = &word[..n-1];
    if cut<n {e.x(spare[1]);}
    assert!(rows<n);
    for j in 0..n-1-rows { e.cx(h[j],x[rows+1+j]); }
    for j in (1..h.len()).rev() { e.cx(h[j-1],h[j]); }
    for i in (0..rows).rev() {
        let dst = &x[i+1..];
        let k = dst.len();
        // Merge the previous reflection and the next one before
        // touching the previous selector digit, now dst[0].
        // The last ladder left its selector live. Read it before
        // the next toggle to avoid a third threshold evaluation.
        if i+1<rows && k>cut { e.cx(sel,dst[cut]); }
        toggle(e,i,sel);
        for &b in &dst[1..k.min(cut)] { e.cx(sel,b); }
        if i+1<rows { toggle(e,i+1,sel); }
        e.cx(sel,dst[0]);
        // Adjacent masks differ by the source in the difference basis.
        for j in 0..k { e.cx(h[j],dst[j]); }
        if k>cut { e.cx(sel,h[cut]); }
        // Reverse an addition with virtual bottom digit sel. Omitting
        // the bottom sum leaves that digit intact and injects s*sel.
        e.reverse(|t|sum_ladder(t,h,dst,sel,src[0]));
        if k>cut { e.cx(sel,h[cut]); }
    }
    for j in 1..h.len() { e.cx(h[j-1],h[j]); }
    for &b in &x[1..n.min(cut+1)] { e.cx(sel,b); }
    toggle(e,0,sel);
    for (&a,&b) in h.iter().zip(&x[1..]) { e.cx(a,b); }
    e.sub_mod(h,&x[1..]);
    if rows<n-1 { e.add_mod(&h[..n-1-rows],&x[rows+1..]); }
    if cut<n {e.x(spare[1]);}
}

// Apply the threshold vector directly to the destinations. With a swap
// the destination is a temporary control bank between two Fredkin layers.
fn threshold_layer(e: &mut Emit, cc: &[u16], v: &[u16], dst: &[u16],
                   swap: Option<&[u16]>, pool: &[u16]) {
    let w=dst.len();
    let d=if swap.is_some() { &pool[..=w] } else { &[] };
    let wires=if d.is_empty() { [&pool[..1],dst].concat() } else { d.to_vec() };
    let toggle=|s: &mut Emit| {
        let transform=|t: &mut Emit| {
            for (j,&bit) in v.iter().enumerate().rev() {
                let h=1usize<<j;
                for lo in (0..=w).step_by(2*h) {
                    if lo+h<=w {
                        t.ccx(bit,wires[lo],wires[lo+h]);
                        t.cx(wires[lo+h],wires[lo]);
                    }
                }
            }
            for i in (0..w).rev() { t.cx(wires[i+1],wires[i]); }
        };
        s.reverse(transform);
        s.mcx_dirty(cc,wires[0],&pool[w+1..]);
        transform(s);
    };
    // The prefix at index zero is always one.
    let change=|s: &mut Emit| {
        toggle(s);
        s.mcx_dirty(cc,wires[0],&pool[w+1..]);
    };
    if let Some(a)=swap {
        for i in 0..w { e.cx(a[i],dst[i]); e.ccx(wires[i+1],dst[i],a[i]); }
        change(e);
        for i in 0..w { e.ccx(wires[i+1],dst[i],a[i]); e.cx(a[i],dst[i]); }
        change(e);
    } else { change(e); }
}

// Cache thresholds at multiples of a power of two. Reconstruct the
// requested intervening position along a single binary search path.
fn row_threshold(e: &mut Emit, v: &[u16], tab: &[u16], step: usize,
                 w: usize, index: usize, q: u16, dst: u16) {
    fn path(e: &mut Emit, v: &[u16], lo: u16, hi: Option<u16>, size: usize,
            x: usize, sp: &[u16], q: u16, dst: u16) {
        if x==0 { e.ccx(lo,q,dst); return; }
        let mid=size/2;
        let bit=v[mid.trailing_zeros() as usize];
        let t=sp[0];
        let fork=|s: &mut Emit| {
            if let Some(b)=hi { s.cx(b,lo); s.cx(b,t); }
            s.ccx(bit,lo,t);
            if let Some(b)=hi { s.cx(b,lo); }
        };
        fork(e);
        if x>=mid { path(e,v,t,hi,mid,x-mid,&sp[1..],q,dst); }
        else { path(e,v,lo,Some(t),mid,x,&sp[1..],q,dst); }
        e.reverse(fork);
    }
    let i=index/step;
    let n=w/step+1;
    path(e,v,tab[i],tab[..n].get(i+1).copied(),step,index%step,&tab[n..],q,dst);
}


// The low prefix has w-v untouched bits. Add (K-1) << (w-v)
// starting at digit four, with one carry per coefficient chunk.
// Route the dirty prefix at address v to slot zero. A second
// read after injecting the seed cancels every dirty contribution.
fn prefix_carry(e:&mut Emit,seed:u16,v:&[u16],bits:&[u16],out:u16,pool:&[u16]){
    let n=bits.len();
    let p=&pool[..=n];
    let route=|s:&mut Emit| {
        for i in (0..v.len()).rev(){
            let h=1<<i;
            for j in 0..h.min((n+1).saturating_sub(h)) {s.cswap(&[v[i]],p[j],p[h+j],&[]);}
        }
    };
    let read=|s:&mut Emit| {
        for i in 0..n {s.ccx(bits[i],p[i],p[i+1]);}
        route(s);s.cx(p[0],out);s.reverse(route);
        for i in (0..n).rev(){s.ccx(bits[i],p[i],p[i+1]);}
    };
    read(e);e.cx(seed,p[0]);read(e);e.cx(seed,p[0]);
}

fn short_reflect(e:&mut Emit,en:u16,v:&[u16],ext:&[u16],x:&[u16],work:&[u16],pool:&[u16]){
    let w=ext.len();
    let z=[&ext[4..],&x[..33]].concat();
    let rotate=|s:&mut Emit|s.barrel_rot_left(&[],&z,v,pool);
    e.crot_right(&[],&z,w,pool);rotate(e);
    let (lo,mid)=z.split_at(29);
    let (carry,high)=(work[0],work[1]);
    let low=[lo,&[carry]].concat();
    e.cadd_const_naf(&[en],&low,&[(28,false),(6,false),(2,true),(0,false)],pool);
    let pulse=|s:&mut Emit|prefix_carry(s,carry,v,mid,high,pool);
    pulse(e);
    e.cinc_hybrid(&[high],&x[33..],&work[2..],pool);
    pulse(e);
    masked_inc_eng(e,en,carry,mid,MaskEngine::Direct{v_reg:v,max_v:w},pool);
    // Carry iff updated low < 2^28 + 61.
    e.cx(en,carry);e.ccx(en,lo[28],carry);
    e.xs(&lo[6..28]);
    let ctl=[&[en,lo[28]],&lo[6..28]].concat();
    e.mcx_hybrid(&ctl,carry,&work[1..],pool);
    let more=[&ctl[..],&lo[2..6]].concat();
    e.mcx_hybrid(&more,carry,&work[1..],pool);
    e.xs(&lo[..2]);
    e.mcx_hybrid(&[&more[..],&lo[..2]].concat(),carry,&work[1..],pool);
    e.xs(&lo[..2]);e.xs(&lo[6..28]);
    e.reverse(rotate);e.crot_left(&[],&z,w,pool);
    for &q in x {e.cx(en,q);}
}

fn shifted_reflection(e: &mut Emit, en: u16, v: &[u16], ext: &[u16],
                      x: &[u16], clean: &[u16], pool: &[u16]) {
    let w=ext.len();
    let len=w+29;
    let data=[&ext[4..],x].concat();
    let chunks=(1..=len).find(|&c| c+1+len.div_ceil(c)+3<=clean.len()).unwrap();
    let width=len.div_ceil(chunks);
    let (flags,work)=clean.split_at(chunks+1);
    let block=|s: &mut Emit, index: usize, repay: bool| {
        let lo=width*index;
        let b=&data[lo..len.min(lo+width)];
        let k=b.len();
        let (a,tmp)=work.split_at(k);
        let tab: Vec<_>=(0..32).map(|i| if i<=w {
            (((0x1000003d0u64>>4)<<(w-i))>>lo)&((1u64<<k)-1)
        } else {0}).collect();
        let load=|t: &mut Emit| xor_anf_clean(t,en,v,a,&tab,tmp,tmp.len(),pool);
        load(s);
        let prev=|j: usize| if j==0 { flags[index] } else { a[j-1] };
        if repay { s.xs(b); }
        for j in 0..k {
            s.cx(a[j],b[j]);
            s.cx(a[j],prev(j));
            s.ccx(b[j],prev(j),a[j]);
        }
        s.cx(a[k-1],flags[index+1]);
        for j in (0..k).rev() {
            s.ccx(b[j],prev(j),a[j]);
            s.cx(a[j],prev(j));
            s.cx(if repay {a[j]} else {prev(j)}, b[j]);
        }
        if repay { s.xs(b); }
        s.reverse(load);
    };
    for j in 0..chunks { block(e,j,false); }
    e.cinc_hybrid(&[flags[chunks]],&data[len..],work,pool);
    for j in (0..chunks).rev() { block(e,j,true); }
    for &q in x { e.cx(en,q); }
}


// Store the active extension below X. Only the low rows depend on
// the valuation. All rows starting in X now have fixed destinations.
#[allow(clippy::too_many_arguments)]
fn aligned_case(e: &mut Emit, p: &WalkParams, g: u16, x: &[u16], a: &[u16], b: &[u16],
                free: &[u16], pool: &[u16], cap: usize, signed: bool, add: Option<u16>) {
    let m = x.len();
    let w = cap-1;
    let en = g;
    let bad = free[free.len()-4];
    let second = b[0];
    let v = [&a[..1],&free[free.len()-4..]].concat();
    let spare = &free[..free.len()-4];
    let ea: Vec<_> = a.iter().rev().take(w).copied().collect();
    let eb: Vec<_> = b.iter().rev().take(w).copied().collect();
    let eng = MaskEngine::Direct { v_reg: &v, max_v:w };
    let prep = |s: &mut Emit| {
        // The even-B branch has odd A. After borrowing A[0] in
        // place of B[0], both branches use the same implicit bit.
        // A rejected active input parks its enable in a count bit.
        // That bit is clean on valid inputs and guarded when inactive.
        let extra=a.len().abs_diff(b.len());
        if spare.len()>extra {
            let (pad,work)=spare.split_at(extra);
            let aa=if a.len()<b.len(){[a,pad].concat()}else{a.to_vec()};
            let bb=if b.len()<a.len(){[b,pad].concat()}else{b.to_vec()};
            let swap=|t:&mut Emit| {
                for (&u,&w) in aa[1..].iter().zip(&bb[1..]) {
                    t.cswap(&[second],u,w,pool);
                }
            };
            // Test both parities before reusing a[0] as the low tag.
            s.cx(g,bad);
            s.ccx(g,second,bad);
            s.zero_test_hybrid(&[g,second],&a[..cap],bad,work,pool);
            s.x(second);
            s.mcx_dirty(&[g,second,a[0]],bad,pool);
            s.zero_test_hybrid(&[g,second,a[0]],&b[1..cap],bad,work,pool);
            s.cx(bad,g);
            s.ccx(en,second,a[0]);
            swap(s);
            // The selected even part is now in aa in both sectors.
            s.reflected_shift(&aa,&v[1..],1,false,&[en],Some(work[0]),Some((&[en],work)),pool);
            s.cx(en,aa[0]);
            s.ccx(en,aa[0],work[0]);
            s.crot_right(&[work[0]],&aa[1..],1,pool);
            s.cx(work[0],*aa.last().unwrap());
            s.ccx(en,aa[0],work[0]);
            s.reverse(swap);
            return;
        }
        s.cx(g,bad);
        s.nonzero_test(&[g,second], &a[..cap], bad, pool);
        s.x(second);
        s.nonzero_test(&[g,second,a[0]], &b[1..cap], bad, pool);
        s.x(second);
        s.cx(bad,g);
        norm_implicit_tmp(s,&[en,second],a,&v,pool,spare.first().copied());
        s.x(second);
        s.ccx(en,second,a[0]);
        let rem = [&a[..1], &b[1..]].concat();
        norm_implicit_tmp(s,&[en,second],&rem,&v,pool,spare.first().copied());
    };
    prep(e);
    // Decode all guarded thresholds once per use. At each midpoint
    // choose the lower or upper endpoint predicate with one Fredkin
    // identity. Endpoint zero holds the requested branch enable.
    let stride=(0..=5).map(|b|1usize<<b)
        .find(|&step| 2+w/step+1+(step.trailing_zeros() as usize)<=spare.len());
    let fill_levels = |s: &mut Emit, cc: &[u16], tab: &[u16], stride: usize| {
        s.mcx_dirty(cc,tab[0],pool);
        for i in (stride.trailing_zeros() as usize..v.len()).rev() {
            let step = (1usize<<i)/stride;
            let w=w/stride;
            for mid in (step..=w).step_by(2*step) {
                if mid+step<=w {
                    s.cx(tab[mid+step],tab[mid-step]);
                    s.cx(tab[mid+step],tab[mid]);
                }
                s.ccx(v[i],tab[mid-step],tab[mid]);
                if mid+step<=w { s.cx(tab[mid+step],tab[mid-step]); }
            }
        }
    };
    let levels=|s: &mut Emit, cc: &[u16]| fill_levels(s,cc,&spare[2..],stride.unwrap());
    let cache = spare.len()>=w+3;
    // Exchange the first v digits, then right rotate X. E[..v]
    // contains the v least significant digits in ascending order.
    let shift = |s: &mut Emit, ext: &[u16], cc: &[u16]| {
        if cache {
            levels(s,cc);
            for j in 0..w { s.cswap(&[spare[j+3]],x[j],ext[j],pool); }
            s.reverse(|t| levels(t,cc));
        } else {
            threshold_layer(s,cc,&v,ext,Some(x),pool);
        }
        if let Some(&t) = spare.first() {
            s.right_clean(cc,x,&v,t,false,pool);
        } else { s.barrel_rot_right(cc,x,&v,pool); }
    };
    // After the fixed product the two branches need opposite
    // directions of the same low product and constant reflection.
    if p.c_p==0x1000003d1 && spare.len()>=a.len().abs_diff(b.len()) {
        let fixed=|s: &mut Emit, src: &[u16]| {
            if spare.len()<2+a.len().abs_diff(b.len()) {
                enabled_rows(s,en,src,x,m-1,&spare[a.len().abs_diff(b.len())..],pool,|t,i,q,_|t.ccx(en,x[i],q));
                return;
            }
            signed_rows(s,src,x,m-1,&spare[a.len().abs_diff(b.len())..],pool,|t,i,q| t.ccx(en,x[i],q));
        };
        let c=a.len().max(b.len());
        let extra=a.len().abs_diff(b.len());
        let (pad,tmp)=spare.split_at(extra);
        let mut aa=a[1..].to_vec();
        let mut bb=b[1..].to_vec();
        if a.len()<c { aa.extend_from_slice(pad); }
        if b.len()<c { bb.extend_from_slice(pad); }
        let ext:Vec<_>=aa.iter().rev().take(w).copied().collect();
        let swap=|s: &mut Emit| {
            for (&i,&j) in aa.iter().zip(&bb) { s.cswap(&[second],i,j,pool); }
        };
        e.x(second);
        // Plus is minus on a negated input. For odd B the extra
        // high digits must be the extension of the full negation.
        if let Some(mode)=add {
            // With odd B and v>0, divisibility by even A forces
            // X odd. At v=0 no extension bit is written.
            let c=if mode==NONE {vec![en]} else {vec![en,mode]};
            if let Some((&flag,work))=tmp.split_first() {
                e.mcx_dirty(&c,flag,pool);
                for &q in x { e.cx(flag,q); }
                e.cinc_hybrid(&[flag],x,work,pool);
                threshold_layer(e,&[flag,second],&v,&ext,None,pool);
                e.mcx_dirty(&c,flag,pool);
            } else {
                e.cneg_mod(&c,x,pool);
                threshold_layer(e,&[&c[..],&[second]].concat(),&v,&ext,None,pool);
            }
        }
        let outer=|s: &mut Emit, hi: &[u16]| {
            threshold_layer(s,&[en,second],&v,hi,Some(x),pool);
            if let Some(&t)=tmp.first(){s.right_clean(&[en,second],x,&v,t,false,pool);}
            else {s.barrel_rot_right(&[en,second],x,&v,pool);}
        };
        outer(e,&ext);
        fixed(e,&b[1..]);
        e.x(second);
        swap(e);
        let step=(0..=5).map(|b|1usize<<b)
            .find(|&l| 2+w/l+1+(l.trailing_zeros() as usize)<=tmp.len());
        let rotate=|s: &mut Emit| s.barrel_rot_right(&[],&ext,&v,pool);
        let low=|s: &mut Emit, cc: &[u16], full: bool| {
            let z=if full { [&ext[..],x].concat() } else { ext.clone() };
            if tmp.len()<2 {
                enabled_rows(s,en,&bb,&z,w.min(z.len()-1),tmp,pool,|t,i,q,d| {
                    emit_direct_gt_mcx(t,&v,w,w-1-i,&[cc,&[z[i]]].concat(),q,d);
                });
                return;
            }
            let run=|s:&mut Emit| {
                if let Some(l)=step { fill_levels(s,cc,&tmp[2..],l); }
                signed_rows(s,&bb,&z,w.min(z.len()-1),tmp,pool,|t,i,q| {
                    if let Some(l)=step { row_threshold(t,&v,&tmp[2..],l,w,w-i,z[i],q); }
                    else { emit_direct_gt_mcx(t,&v,w,w-1-i,&[cc,&[z[i]]].concat(),q,pool); }
                });
                if let Some(l)=step { s.reverse(|t| fill_levels(t,cc,&tmp[2..],l)); }
            };
            let skip=if full {2} else {1};
            if step.is_some() || tmp.len()<=skip {run(s);return;}
            // Keep a single threshold as the descending scan crosses
            // successive valuation boundaries. At each step the previous
            // selector is read on either side of the current one.
            let mut best=s.capture(run);
            let alt=s.capture(|s| {
                let flag=tmp[skip];
                let old=std::cell::Cell::new(0usize);
                let tick=|s:&mut Emit,j:usize| {
                    let zeros:Vec<_>=v.iter().enumerate().filter_map(|(i,&q)|(j>>i&1==0).then_some(q)).collect();
                    s.xs(&zeros);
                    s.mcx_hybrid(&[cc,&v].concat(),flag,&tmp[skip+1..],pool);
                    s.xs(&zeros);
                };
                let seek=|s:&mut Emit,j:usize| {
                    let k=old.replace(j);
                    for t in k.min(j)..k.max(j) {tick(s,t);}
                };
                s.mcx_dirty(cc,flag,pool);
                signed_rows(s,&bb,&z,w.min(z.len()-1),tmp,pool,|t,i,q|{
                    seek(t,w-i);t.ccx(flag,z[i],q);
                });
                tick(s,w);
            });
            if alt.iter().filter(|r|r[0]==OP_CCX).count()<best.iter().filter(|r|r[0]==OP_CCX).count(){best=alt;}
            s.play(&best);
        };
        let seed=|s: &mut Emit| {
            let cc=&[en,second];
            let d=&pool[..w];
            let read=|t: &mut Emit| {
                for j in 0..w {
                    if (0u64.wrapping_sub(p.c_p)>>j)&1==1 { t.cx(d[j],ext[j]); }
                }
            };
            read(s);
            threshold_layer(s,cc,&v,d,None,&pool[w..]);
            read(s);
            threshold_layer(s,cc,&v,d,None,&pool[w..]);
            rotate(s);
            s.reverse(|t| low(t,cc,false));
        };
        seed(e);
        low(e,&[en],true);
        if tmp.len()>=19 {
            shifted_reflection(e,en,&v,&ext,x,tmp,pool);
            e.reverse(rotate);
            threshold_layer(e,&[en],&v,&ext,None,pool);
        } else if tmp.len()>=2 {
            short_reflect(e,en,&v,&ext,x,tmp,pool);
            e.reverse(rotate);
            threshold_layer(e,&[en],&v,&ext,None,pool);
        } else {
            // A single rotation sends the right-aligned extension to
            // the bottom and the high v digits to the active prefix.
            let data=[x,&ext[..]].concat();
            let middle=|s:&mut Emit|s.barrel_rot_right(&[],&data,&v,pool);
            e.reverse(middle);
            for &q in &data[..m] { e.cx(en,q); }
            threshold_layer(e,&[en],&v,&data[m..],None,pool);
            assert!(e.bias_extended(&[en],&data[..m],&p.cm1_naf,pool,true,Some((&data[m..],eng))));
            middle(e);
            e.reverse(rotate);
        }
        seed(e);
        e.reverse(rotate);
        e.reverse(swap);
        e.reverse(|t| fixed(t,&a[1..]));
        let out: Vec<_>=bb.iter().rev().take(w).copied().collect();
        e.reverse(|t| outer(t,&out));
        if signed { threshold_layer(e,&[en,second,x[m-1]],&v,&out,None,pool); }
        e.reverse(prep);
        return;
    }


    let mul = |s: &mut Emit, src: &[u16], ext: &[u16], upper: u16| {
        if spare.len()>=2 && src.len()>=2 {
            let rotate = |t: &mut Emit| t.barrel_rot_right(&[],ext,&v,pool);
            rotate(s);
            let z = [ext,x].concat();
            if stride.is_some() { levels(s,&[en,upper]); }
            signed_rows(s,src,&z,z.len()-1,spare,pool,|t,i,sel| {
                if i>=w { t.ccx(en,z[i],sel); }
                else if let Some(step)=stride { row_threshold(t,&v,&spare[2..],step,w,w-i,z[i],sel); }
                else { emit_direct_gt_mcx(t,&v,w,w-1-i,&[en,upper,z[i]],sel,pool); }
            });
            if stride.is_some() { s.reverse(|t| levels(t,&[en,upper])); }
            s.reverse(rotate);
            return;
        }
        if src.len()*2>=m+w && pool.len()>=m+w+(m+w).saturating_sub(src.len())+2 {
            let rotate=|t: &mut Emit| t.barrel_rot_right(&[],ext,&v,pool);
            rotate(s);
            let z=[ext,x].concat();
            loan_rows(s,src,&z,pool,|t,i,sel,d| {
                if i>=w { t.ccx(en,z[i],sel); }
                else { emit_direct_gt_mcx(t,&v,w,w-1-i,&[en,upper,z[i]],sel,d); }
            },|_| {});
            s.reverse(rotate);
            return;
        }
        let row = |t: &mut Emit, q: u16, dst: &[u16], pos: Option<usize>| {
            let word = &src[..src.len().min(dst.len())];
            if let Some((&sel,rest)) = spare.split_first() {
                let toggle = |u: &mut Emit| {
                    if let Some(j) = pos {
                        emit_direct_gt_mcx(u,&v,w,j,&[en,upper,q],sel,pool);
                    } else { u.ccx(en,q,sel); }
                };
                toggle(t);
                if word.len() == dst.len() {
                    t.cadd_mod(&[sel],word,dst,pool);
                } else if let Some((&carry,clean)) = rest.split_first() {
                    t.cadd_asym_hybrid(&[sel],word,dst,carry,clean,pool);
                } else {
                    t.cx(sel,q);
                    t.cadd_asym_guarded(sel,&[sel],word,dst,q,pool);
                    t.cx(sel,q);
                }
                toggle(t);
            } else if let Some(j) = pos {
                // Use a dirty selector only inside an exact echo.
                let (pad,loans) = pool.split_at(dst.len()-word.len());
                let toggle = |u: &mut Emit| {
                    emit_direct_gt_mcx(u,&v,w,j,&[en,upper,q],loans[0],&loans[1..]);
                };
                echo_row(t,&[word,pad].concat(),dst,loans[0],toggle);
                if !pad.is_empty() {
                    t.reverse(|u| echo_row(u,pad,&dst[word.len()..],loans[0],toggle));
                }
            } else { cadd_asym_dirty_mc(t,&[en,q],word,dst,pool); }
        };
        for i in (0..m-1).rev() { row(s,x[i],&x[i+1..],None); }
        // Right-align the live low prefix against X, then restore
        // every inactive digit, including on disabled branches.
        let rotate = |t: &mut Emit| t.barrel_rot_right(&[],ext,&v,pool);
        rotate(s);
        let dst = [ext,x].concat();
        for j in 0..w { row(s,ext[w-1-j],&dst[w-j..],Some(j)); }
        s.reverse(rotate);
    };
    e.x(second);
    shift(e,&ea,&[en,second]);
    mul(e,&b[1..],&ea,second);
    e.x(second);

    // Select the active extension for the constant translation.
    let exchange = |s: &mut Emit| {
        for j in 0..w { s.cswap(&[second],ea[j],eb[j],pool); }
    };
    exchange(e);
    e.reverse(|s| shift(s,&ea,&[en]));
    if add != Some(NONE) {
        let flip = |s: &mut Emit, cc: &[u16]| {
            for &q in x { s.mcx_dirty(cc,q,pool); }
            threshold_layer(s,cc,&v,&ea,None,pool);
        };
        if let Some(t) = add { e.x(t); flip(e,&[en,t]); e.x(t); }
        else { flip(e,&[en]); }
    }
    let naf = if add.is_some() { &p.c_naf } else { &p.cm1_naf };
    if !e.bias_extended(&[en],x,naf,pool,true,Some((&ea,eng))) {
        for &(j,neg) in naf {
            if j>=m { continue; }
            let dec = |s: &mut Emit| dec_through_mask(s,en,&[en],&x[j..],&ea,eng,pool);
            if neg { e.reverse(dec); } else { dec(e); }
        }
    }
    if let Some(t) = add.filter(|&t| t!=NONE) {
        e.x(t);
        e.reverse(|s| dec_through_mask(s,en,&[en,t],x,&ea,eng,pool));
        e.x(t);
    }
    shift(e,&ea,&[en]);
    exchange(e);
    e.reverse(|s| mul(s,&a[1..],&eb,second));
    e.reverse(|s| shift(s,&eb,&[en,second]));
    if signed {
        threshold_layer(e,&[en,second,x[m-1]],&v,&eb,None,pool);
    }
    e.reverse(prep);
}

/// Unified single-pass `case123_replace` sharing `B_odd * X`, `P +/- Z`, and `A_odd^{-1} * X`
/// across both Branch 1 (`B` odd) and Branch 2 (`B` even, `A` odd)!
fn case123_unified(
    e: &mut Emit,
    p: &WalkParams,
    ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    add_b: Option<u16>,
    ctz_cap: usize,
    vlast_en_guarded: bool,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let lb = b_reg.len();
    let eff_la = la.min(ctz_cap);
    let eff_lb = lb.min(ctz_cap);
    let b_need = ceil_log2(eff_la.max(eff_lb));
    let mut pos = 0usize;
    let en_owned = ctrls.len() != 1;
    let en = if en_owned {
        let q = free_clean[pos];
        pos += 1;
        q
    } else {
        ctrls[0]
    };
    let br2 = free_clean[pos]; pos += 1;
    let always_add = add_b == Some(NONE);
    let nz_need = usize::from(add_b.filter(|&q| q != NONE).is_some());
    let max_direct_b = if OPT_DIRECT_B5.load(Ordering::Relaxed) { 5usize } else { 4usize };
    let use_direct_uni = b_need <= max_direct_b && free_clean.len() == pos + b_need + 1 + nz_need;
    if vlast_en_guarded {
        assert!(
            use_direct_uni && !en_owned && nz_need == 0,
            "case123_unified vlast_en_guarded requires Direct mode with 1 ctrl and nz=0"
        );
    }
    let (v_reg, in_e_opt, c_bit, clean_carry, carry, ov_bit, neg_z, extra) = if use_direct_uni {
        // Place `c_bit` (and optional `nz`) BEFORE `v_reg` so `free_clean.last()` is strictly `v_reg[last]`!
        let c_bit = free_clean[pos]; pos += 1;
        let neg_z = if let Some(q_add) = add_b.filter(|&q| q != NONE) {
            let nz = free_clean[pos]; pos += 1;
            Some((nz, q_add))
        } else {
            None
        };
        let v_reg = &free_clean[pos..pos + b_need]; pos += b_need;
        debug_assert_eq!(pos, free_clean.len());
        (v_reg, None, c_bit, false, a_reg[0], b_reg[0], neg_z, &free_clean[pos..])
    } else {
        let v_reg = &free_clean[pos..pos + b_need]; pos += b_need;
        let in_e = free_clean[pos]; pos += 1;
        let c_bit = free_clean[pos]; pos += 1;
        let clean_carry = free_clean.len() >= pos + nz_need + 2;
        let (carry, ov_bit) = if clean_carry {
            let c = free_clean[pos]; pos += 1;
            let o = free_clean[pos]; pos += 1;
            (c, o)
        } else {
            (a_reg[0], b_reg[0])
        };
        let (neg_z, extra) = if let Some(q_add) = add_b.filter(|&q| q != NONE) {
            let nz = free_clean[pos];
            pos += 1;
            (Some((nz, q_add)), &free_clean[pos..])
        } else {
            (None, &free_clean[pos..])
        };
        (v_reg, Some(in_e), c_bit, clean_carry, carry, ov_bit, neg_z, extra)
    };

    let e_a: Vec<u16> = (0..eff_la.saturating_sub(1)).map(|t| a_reg[la - 1 - t]).collect();
    let e_b: Vec<u16> = (0..eff_lb.saturating_sub(1)).map(|t| b_reg[lb - 1 - t]).collect();
    let max_ea = e_a.len();
    let max_eb = e_b.len();
    let max_e_ab = max_ea.max(max_eb);

    let add_excl_u: Vec<u16> = add_b.filter(|&q| q != NONE).into_iter().collect();
    let dpool = make_dirty(dirty, &[], &[ctrls, free_clean, x_reg, a_reg, b_reg, &add_excl_u]);

    // 1. Setup `en`, `br2 = en & !B[0]` (Branch 1 is `en & !br2`, saving 1 clean header wire!),
    //    normalize `A` (br1) or `B` (br2) into shared `v_reg`,
    //    then lease `a_reg[0]` (`carry`) & `b_reg[0]` (`ov_bit`) — both are `1` whenever `en == 1`!
    if en_owned {
        e.mcx_dirty(ctrls, en, &dpool);
    }
    e.x(b_reg[0]);
    e.ccx(en, b_reg[0], br2);
    e.x(b_reg[0]);
    if let Some((nz, q_add)) = neg_z {
        e.x(q_add);
        e.ccx(en, q_add, nz);
        e.x(q_add);
    }

    e.x(br2);
    e.right_clean(&[en, br2], a_reg, v_reg, c_bit, true, &dpool);
    e.x(br2);
    e.right_clean(&[br2], b_reg, v_reg, c_bit, true, &dpool);
    if !clean_carry {
        e.cx(en, carry);
        e.cx(en, ov_bit);
    }

    // Choose masking engine: Precomputed `mask[0..max_e_ab]`, zero-`in_e` `Direct`, or `Prefix`!
    let use_mask = !use_direct_uni && max_e_ab > 0 && extra.len() >= max_e_ab;
    let (eng, mcx_clean): (MaskEngine<'_>, &[u16]) = if use_direct_uni {
        (MaskEngine::Direct { v_reg, max_v: max_e_ab }, &[])
    } else if use_mask {
        let mask = &extra[..max_e_ab];
        let pref_tmp = &extra[max_e_ab..];
        let mut eq = EqPrefix::new(en, v_reg, pref_tmp, &dpool);
        e.cx(en, mask[0]);
        eq.emit_eq(e, 0, mask[0]);
        for t in 1..max_e_ab {
            e.cx(mask[t - 1], mask[t]);
            eq.emit_eq(e, t, mask[t]);
        }
        eq.finish(e);
        (MaskEngine::Precomputed { mask }, pref_tmp)
    } else {
        let n_pref = if b_need >= 2 { extra.len().min(b_need - 1) } else { 0 };
        let (pref, rest_c) = extra.split_at(n_pref);
        (MaskEngine::Prefix { v_reg, in_e: in_e_opt.unwrap(), pref, in_e_guarded: None, max_v: max_e_ab }, rest_c)
    };

    let wider = if clean_carry { [extra, &[carry, ov_bit]].concat() } else { extra.to_vec() };
    let row_eng = row_engine(eng, &wider);
    // At the low-product midpoint the row selector can be erased
    // and recomputed from the unchanged row bit. The overflow wire
    // is also idle if the high addition crosses directly into E.
    let mut mid_pref = vec![c_bit];
    if clean_carry { mid_pref.push(ov_bit); }
    if let MaskEngine::Prefix { pref, .. } = eng { mid_pref.extend_from_slice(pref); }
    let cross = row_engine(eng, &mid_pref);
    let through = |s: &mut Emit, xi: u16, hi: &[u16], ext: &[u16], second: bool| {
        s.ccx(en, xi, c_bit);
        if !second { s.cx(en, br2); }
        let dec = |t: &mut Emit| dec_through_mask(t, br2, &[en,carry], hi, ext, cross, &dpool);
        if second { dec(s); } else { s.reverse(dec); }
        if !second { s.cx(en, br2); }
        s.ccx(en, xi, c_bit);
    };
    let mut transient = Vec::from(in_e_opt.as_slice());
    if let MaskEngine::Prefix { pref, .. } = eng { transient.extend_from_slice(pref); }

    // Helper: apply `CCX(ctrl, mask[t], tgt[t])` (or `CX` if `ctrl == en_br`) across `e_slots`
    let flip_e_by = |e: &mut Emit, en_br: u16, ctrl: u16, e_slots: &[u16]| {
        let me = e_slots.len();
        if me == 0 { return; }
        match eng {
            MaskEngine::Direct { v_reg, max_v } => {
                for t in 0..me {
                    if ctrl == en_br {
                        emit_direct_gt_mcx(e, v_reg, max_v, t, &[en_br], e_slots[t], &dpool);
                    } else {
                        emit_direct_gt_mcx(e, v_reg, max_v, t, &[en_br, ctrl], e_slots[t], &dpool);
                    }
                }
            }
            MaskEngine::Precomputed { mask } => {
                for t in 0..me { e.ccx(ctrl, mask[t], e_slots[t]); }
            }
            MaskEngine::Prefix { v_reg, in_e, pref, max_v, .. } => {
                let mut eq = EqPrefix::new(en_br, v_reg, pref, &dpool);
                e.cx(en_br, in_e);
                eq.emit_eq(e, 0, in_e);
                for t in 0..me {
                    if t > 0 { eq.emit_eq(e, t, in_e); }
                    if ctrl == en_br {
                        e.cx(in_e, e_slots[t]);
                    } else {
                        e.ccx(ctrl, in_e, e_slots[t]);
                    }
                }
                for z in me..=max_v.max(me) { eq.emit_eq(e, z, in_e); }
                eq.finish(e);
            }
        }
    };

    let t1_full = mcx_clean.first().copied().or_else(|| if use_mask { in_e_opt } else { None });
    let tmp_t1_full = if !use_mask { in_e_opt } else { None };

    // 2. SHARED `B_odd * X` into `(X || E_a)` (only `br1 = en & !br2` propagates into `E_a`!):
    if lb > 1 {
        for i in (0..m_x).rev() {
            e.ccx(en, x_reg[i], c_bit);
            let rem_x = m_x - 1 - i;
            if rem_x == 0 {
                if max_ea > 0 {
                    e.x(br2);
                    e.ccx(br2, c_bit, ov_bit);
                    e.x(br2);
                    masked_add_off_eng_ex(e, en, ov_bit, true, &b_reg[1..lb], &e_a, 0, eng, &dpool);
                    e.x(br2);
                    e.ccx(br2, c_bit, ov_bit);
                    e.x(br2);
                }
            } else {
                let x_dst = &x_reg[i + 1..m_x];
                let use_lo = (lb - 1).min(rem_x);
                let b_lo = &b_reg[1..1 + use_lo];
                let b_hi = &b_reg[1 + use_lo..lb];
                if use_lo == rem_x && max_ea > 0 && !b_hi.is_empty() {
                    joined_add(e, en, c_bit, x_reg[i], br2, false, &b_reg[1..lb], x_dst, &e_a, row_eng, &dpool);
                } else if use_lo == rem_x {
                    e.cadd_cout_with_mid_clean1(
                        c_bit,
                        b_lo,
                        x_dst,
                        carry,
                        t1_full,
                        tmp_t1_full,
                        &dpool,
                        |e| {
                            if max_ea > 0 {
                                e.x(br2);
                                e.ccx(br2, carry, ov_bit);
                                e.x(br2);
                                masked_inc_eng(e, en, ov_bit, &e_a, eng, &dpool);
                                e.x(br2);
                                e.ccx(br2, carry, ov_bit);
                                e.x(br2);
                            }
                        },
                    );
                } else {
                    let (x_lo, x_hi) = x_dst.split_at(use_lo);
                    let need_mid = if clean_carry {
                        if max_ea > 0 { x_hi.len().saturating_sub(1) } else { x_hi.len().saturating_sub(2) }
                    } else {
                        x_hi.len().saturating_sub(1)
                    };
                    let (mid_clean, t1_slice) = mcx_clean.split_at(need_mid.min(mcx_clean.len()));
                    e.cadd_cout_with_mid_clean1(
                        c_bit,
                        b_lo,
                        x_lo,
                        carry,
                        t1_slice.first().copied(),
                        in_e_opt,
                        &dpool,
                        |e| {
                            if !use_mask && max_ea > 0 && x_hi.len() > 2*mid_clean.len()
                                && dpool.len() >= x_hi.len()+max_ea+max_e_ab+8 {
                                through(e, x_reg[i], x_hi, &e_a, false);
                            } else if clean_carry {
                                if max_ea > 0 {
                                    e.inc_mid(carry, x_hi, ov_bit, mid_clean, &dpool, &transient, |e| {
                                        if use_mask {
                                            let in_e = in_e_opt.unwrap();
                                            e.x(br2);
                                            e.ccx(br2, ov_bit, in_e);
                                            e.x(br2);
                                            masked_inc_eng(e, en, in_e, &e_a, eng, &dpool);
                                            e.x(br2);
                                            e.ccx(br2, ov_bit, in_e);
                                            e.x(br2);
                                        } else {
                                            masked_inc_eng_gated(e, en, ov_bit, Some((br2, true)), &e_a, eng, &dpool);
                                        }
                                    });
                                } else {
                                    e.cinc_hybrid(&[carry], x_hi, mid_clean, &dpool);
                                }
                            } else {
                                if max_ea > 0 {
                                    let mut cc_ov = Vec::with_capacity(x_hi.len() + 3);
                                    cc_ov.push(en);
                                    cc_ov.push(br2);
                                    cc_ov.push(carry);
                                    cc_ov.extend_from_slice(x_hi);
                                    e.x(br2);
                                    e.mcx_dirty(&cc_ov, ov_bit, &dpool);
                                    e.x(br2);
                                    masked_inc_eng(e, en, ov_bit, &e_a, eng, &dpool);
                                    e.x(br2);
                                    e.mcx_dirty(&cc_ov, ov_bit, &dpool);
                                    e.x(br2);
                                }
                                e.cinc_hybrid(&[en, carry], x_hi, mid_clean, &dpool);
                            }
                        },
                    );
                }
            }
            e.ccx(en, x_reg[i], c_bit);
        }
    }

    // 3. Branch 2 ONLY: shift `X` left by `b` into `(X || E_b[0..b])`!
    e.reverse(|s| s.right_clean(&[br2], x_reg, v_reg, c_bit, false, &dpool));
    if max_eb > 0 {
        match eng {
            MaskEngine::Direct { v_reg, max_v } => {
                for t in 0..max_eb {
                    emit_direct_gt_cswap(e, v_reg, max_v, t, &[br2], x_reg[t], e_b[t], &dpool);
                }
            }
            MaskEngine::Precomputed { mask } => {
                for t in 0..max_eb {
                    e.cswap(&[br2, mask[t]], x_reg[t], e_b[t], &dpool);
                }
            }
            MaskEngine::Prefix { v_reg, in_e, pref, .. } => {
                let mut eq = EqPrefix::new(br2, v_reg, pref, &dpool);
                e.cx(br2, in_e);
                eq.emit_eq(e, 0, in_e);
                for t in 0..max_eb {
                    if t > 0 { eq.emit_eq(e, t, in_e); }
                    e.cswap(&[in_e], x_reg[t], e_b[t], &dpool);
                }
                eq.emit_eq(e, max_eb, in_e);
                eq.finish(e);
            }
        }
    }

    // 4. SHARED `P +/- Z`:
    if !always_add {
        let flip_ctrl = neg_z.map_or(en, |(nz, _)| nz);
        for &q in x_reg { e.cx(flip_ctrl, q); }
        if max_ea > 0 {
            if let Some((nz, _)) = neg_z {
                e.x(br2);
                e.ccx(br2, nz, ov_bit);
                e.x(br2);
                flip_e_by(e, en, ov_bit, &e_a);
                e.x(br2);
                e.ccx(br2, nz, ov_bit);
                e.x(br2);
            } else {
                e.x(br2);
                match eng {
                    MaskEngine::Direct { v_reg, max_v } => {
                        for t in 0..max_ea {
                            emit_direct_gt_mcx(e, v_reg, max_v, t, &[en, br2], e_a[t], &dpool);
                        }
                    }
                    MaskEngine::Precomputed { mask } => {
                        for t in 0..max_ea { e.ccx(br2, mask[t], e_a[t]); }
                    }
                    MaskEngine::Prefix { v_reg, in_e, pref, .. } => {
                        let mut eq = EqPrefix::new_guarded(en, br2, v_reg, pref, &dpool);
                        e.ccx(en, br2, in_e);
                        eq.emit_eq(e, 0, in_e);
                        for t in 0..max_ea {
                            if t > 0 { eq.emit_eq(e, t, in_e); }
                            e.cx(in_e, e_a[t]);
                        }
                        eq.emit_eq(e, max_ea, in_e);
                        eq.finish(e);
                    }
                }
                e.x(br2);
            }
        }
        if max_eb > 0 {
            if let Some((nz, _)) = neg_z {
                e.ccx(br2, nz, ov_bit);
                flip_e_by(e, br2, ov_bit, &e_b);
                e.ccx(br2, nz, ov_bit);
            } else {
                flip_e_by(e, br2, br2, &e_b);
            }
        }
    }
    let mut dpool_x = dpool.clone();
    dpool_x.extend_from_slice(&a_reg[1..]);
    dpool_x.extend_from_slice(&b_reg[1..]);
    let apply_naf_step = |e: &mut Emit, step_ctrl: u16, pos: usize, is_neg: bool| {
        if pos >= m_x { return; }
        let x_tail = &x_reg[pos..m_x];
        if !is_neg {
            e.dec_mid(step_ctrl, x_tail, carry, mcx_clean, &dpool_x, &transient, |e| {
                if max_ea > 0 {
                    e.x(br2);
                    e.ccx(br2, carry, ov_bit);
                    e.x(br2);
                    masked_dec_eng(e, en, ov_bit, &e_a, eng, &dpool);
                    e.x(br2);
                    e.ccx(br2, carry, ov_bit);
                    e.x(br2);
                }
                if max_eb > 0 {
                    e.ccx(br2, carry, ov_bit);
                    masked_dec_eng(e, br2, ov_bit, &e_b, eng, &dpool);
                    e.ccx(br2, carry, ov_bit);
                }
            });
        } else {
            e.inc_mid(step_ctrl, x_tail, carry, mcx_clean, &dpool_x, &transient, |e| {
                if max_ea > 0 {
                    e.x(br2);
                    e.ccx(br2, carry, ov_bit);
                    e.x(br2);
                    masked_inc_eng(e, en, ov_bit, &e_a, eng, &dpool);
                    e.x(br2);
                    e.ccx(br2, carry, ov_bit);
                    e.x(br2);
                }
                if max_eb > 0 {
                    e.ccx(br2, carry, ov_bit);
                    masked_inc_eng(e, br2, ov_bit, &e_b, eng, &dpool);
                    e.ccx(br2, carry, ov_bit);
                }
            });
        }
    };
    let naf = if always_add || neg_z.is_some() { &p.c_naf } else { &p.cm1_naf };
    let odd = always_add || neg_z.is_some();
    if m_x > 10 && naf.starts_with(&[(32,false),(10,false),(6,true),(4,false)])
        && (if odd { naf[4..] == [(0,false)] } else { naf.len() == 4 })
    {
        // Subtract 976 or 977 on ten low bits, with one shared borrow.
        // After subtraction the borrow is [low >= 48] or [low >= 47].
        let lo = &x_reg[..10];
        let ext = [lo, &[c_bit]].concat();
        e.csub_const_naf_hybrid(&[en], &ext, &naf[1..], mcx_clean, &dpool_x);
        if let Some((nz,_)) = neg_z {
            e.cinc_hybrid(&[nz], &ext, mcx_clean, &dpool_x);
        }
        apply_naf_step(e, c_bit, 10, false);
        e.cx(en, c_bit);
        e.xs(&lo[6..]);
        e.mcx_hybrid(&[&[en][..], &lo[6..]].concat(), c_bit, mcx_clean, &dpool_x);
        e.mcx_hybrid(&[&[en][..], &lo[4..]].concat(), c_bit, mcx_clean, &dpool_x);
        if odd {
            if let Some((nz,_)) = neg_z { e.cx(nz, en); }
            e.x(lo[4]);
            e.mcx_hybrid(&[&[en][..], lo].concat(), c_bit, mcx_clean, &dpool_x);
            e.x(lo[4]);
            if let Some((nz,_)) = neg_z { e.cx(nz, en); }
        }
        e.xs(&lo[6..]);
        apply_naf_step(e, en, 32, false);
    } else if always_add {
        for &(pos, is_neg) in &p.c_naf {
            apply_naf_step(e, en, pos, is_neg);
        }
    } else if let Some((nz, _)) = neg_z {
        for &(pos, is_neg) in &p.c_naf {
            apply_naf_step(e, en, pos, is_neg);
        }
        // Add +1 when `nz == 1` (`P - Z = ~Z - c_p + 1`)
        apply_naf_step(e, nz, 0, true);
    } else {
        for &(pos, is_neg) in &p.cm1_naf {
            apply_naf_step(e, en, pos, is_neg);
        }
    }
    // Exact `W == n + 1` bit-`n` flip (can occur in Branch 2 or Branch 1 if `m_x + max_e > p.n`):
    if m_x + max_ea > p.n {
        let t_n = p.n - m_x;
        e.x(br2);
        match eng {
            MaskEngine::Direct { v_reg, max_v } => {
                emit_direct_gt_mcx(e, v_reg, max_v, t_n, &[en, br2], e_a[t_n], &dpool);
            }
            MaskEngine::Precomputed { mask } => { e.ccx(br2, mask[t_n], e_a[t_n]); }
            MaskEngine::Prefix { v_reg, in_e, pref, .. } => {
                let mut eq = EqPrefix::new_guarded(en, br2, v_reg, pref, &dpool);
                e.ccx(en, br2, in_e);
                for z in 0..=t_n { eq.emit_eq(e, z, in_e); }
                e.cx(in_e, e_a[t_n]);
                for z in (0..=t_n).rev() { eq.emit_eq(e, z, in_e); }
                e.ccx(en, br2, in_e);
                eq.finish(e);
            }
        }
        e.x(br2);
    }
    if m_x + max_eb > p.n {
        let t_n = p.n - m_x;
        match eng {
            MaskEngine::Direct { v_reg, max_v } => {
                emit_direct_gt_mcx(e, v_reg, max_v, t_n, &[br2], e_b[t_n], &dpool);
            }
            MaskEngine::Precomputed { mask } => { e.ccx(br2, mask[t_n], e_b[t_n]); }
            MaskEngine::Prefix { v_reg, in_e, pref, .. } => {
                let mut eq = EqPrefix::new(br2, v_reg, pref, &dpool);
                e.cx(br2, in_e);
                for z in 0..=t_n { eq.emit_eq(e, z, in_e); }
                e.cx(in_e, e_b[t_n]);
                for z in (0..=t_n).rev() { eq.emit_eq(e, z, in_e); }
                e.cx(br2, in_e);
                eq.finish(e);
            }
        }
    }

    // 5. Branch 1 ONLY: shift `(X || E_a)` right by `a` (`E_a[0..a]` returns to `0^a`!)
    if max_ea > 0 {
        e.x(br2);
        match eng {
            MaskEngine::Direct { v_reg, max_v } => {
                for t in 0..max_ea {
                    emit_direct_gt_cswap(e, v_reg, max_v, t, &[en, br2], x_reg[t], e_a[t], &dpool);
                }
            }
            MaskEngine::Precomputed { mask } => {
                for t in 0..max_ea {
                    e.cswap(&[br2, mask[t]], x_reg[t], e_a[t], &dpool);
                }
            }
            MaskEngine::Prefix { v_reg, in_e, pref, .. } => {
                let mut eq = EqPrefix::new_guarded(en, br2, v_reg, pref, &dpool);
                e.ccx(en, br2, in_e);
                eq.emit_eq(e, 0, in_e);
                for t in 0..max_ea {
                    if t > 0 { eq.emit_eq(e, t, in_e); }
                    e.cswap(&[in_e], x_reg[t], e_a[t], &dpool);
                }
                eq.emit_eq(e, max_ea, in_e);
                eq.finish(e);
            }
        }
        e.x(br2);
    }
    // `v_reg` is guaranteed `0` whenever `en == 0` UNLESS `vlast_en_guarded` (in which case guard on `&[en, br2]`)!
    e.x(br2);
    if vlast_en_guarded {
        e.right_clean(&[en, br2], x_reg, v_reg, c_bit, false, &dpool);
    } else {
        e.right_clean(&[br2], x_reg, v_reg, c_bit, false, &dpool);
    }
    e.x(br2);

    // 6. SHARED `A_odd^{-1} * X` (only `br2` propagates into `E_b`!):
    if la > 1 {
        for i in 0..m_x {
            e.ccx(en, x_reg[i], c_bit);
            let rem_x = m_x - 1 - i;
            if rem_x == 0 {
                if max_eb > 0 {
                    e.ccx(br2, c_bit, ov_bit);
                    masked_sub_off_eng_ex(e, br2, ov_bit, true, &a_reg[1..la], &e_b, 0, eng, &dpool);
                    e.ccx(br2, c_bit, ov_bit);
                }
            } else {
                let x_dst = &x_reg[i + 1..m_x];
                let use_lo = (la - 1).min(rem_x);
                let a_lo = &a_reg[1..1 + use_lo];
                let a_hi = &a_reg[1 + use_lo..la];
                if use_lo == rem_x && max_eb > 0 && !a_hi.is_empty() {
                    e.reverse(|s| joined_add(s, en, c_bit, x_reg[i], br2, true, &a_reg[1..la], x_dst, &e_b, row_eng, &dpool));
                } else if use_lo == rem_x {
                    e.csub_cout_with_mid_clean1(
                        c_bit,
                        a_lo,
                        x_dst,
                        carry,
                        t1_full,
                        tmp_t1_full,
                        &dpool,
                        |e| {
                            if max_eb > 0 {
                                e.ccx(br2, carry, ov_bit);
                                masked_dec_eng(e, br2, ov_bit, &e_b, eng, &dpool);
                                e.ccx(br2, carry, ov_bit);
                            }
                        },
                    );
                } else {
                    let (x_lo, x_hi) = x_dst.split_at(use_lo);
                    let need_mid = if clean_carry {
                        if max_eb > 0 { x_hi.len().saturating_sub(1) } else { x_hi.len().saturating_sub(2) }
                    } else {
                        x_hi.len().saturating_sub(1)
                    };
                    let (mid_clean, t1_slice) = mcx_clean.split_at(need_mid.min(mcx_clean.len()));
                    e.csub_cout_with_mid_clean1(
                        c_bit,
                        a_lo,
                        x_lo,
                        carry,
                        t1_slice.first().copied(),
                        in_e_opt,
                        &dpool,
                        |e| {
                            if !use_mask && max_eb > 0 && x_hi.len() > 2*mid_clean.len()
                                && dpool.len() >= x_hi.len()+max_eb+max_e_ab+8 {
                                through(e, x_reg[i], x_hi, &e_b, true);
                            } else if clean_carry {
                                if max_eb > 0 {
                                    e.dec_mid(carry, x_hi, ov_bit, mid_clean, &dpool, &transient, |e| {
                                        if use_mask {
                                            let in_e = in_e_opt.unwrap();
                                            e.ccx(br2, ov_bit, in_e);
                                            masked_dec_eng(e, br2, in_e, &e_b, eng, &dpool);
                                            e.ccx(br2, ov_bit, in_e);
                                        } else {
                                            masked_dec_eng_gated(e, br2, ov_bit, Some((br2, false)), &e_b, eng, &dpool);
                                        }
                                    });
                                } else {
                                    e.cdec_hybrid(&[carry], x_hi, mid_clean, &dpool);
                                }
                            } else {
                                if max_eb > 0 {
                                    e.zero_test(&[br2, carry], x_hi, ov_bit, &dpool);
                                    masked_dec_eng(e, br2, ov_bit, &e_b, eng, &dpool);
                                    e.zero_test(&[br2, carry], x_hi, ov_bit, &dpool);
                                }
                                e.cdec_hybrid(&[en, carry], x_hi, mid_clean, &dpool);
                            }
                        },
                    );
                }
            }
            e.ccx(en, x_reg[i], c_bit);
        }
        // 6(b). Branch 2 ONLY: `j = 0 .. max_eb - 1` inside `E_b`!
        if max_eb > 1 {
            for j in 0..max_eb - 1 {
                // Every live destination has index > j, so its own
                // threshold already implies j < v.
                e.ccx(br2, e_b[j], c_bit);
                let use_a = (la - 1).min(max_eb - 1 - j);
                if use_a > 0 {
                    masked_sub_off_eng(e, br2, c_bit, &a_reg[1..1 + use_a], &e_b, j + 1, row_eng, &dpool);
                }
                e.ccx(br2, e_b[j], c_bit);
            }
        }
    }

    // 6(c). Branch 2 ONLY: sign-bit cleanup on `E_b[0..b]`!
    if sign_cleanup && max_eb > 0 {
        e.ccx(br2, x_reg[m_x - 1], ov_bit);
        flip_e_by(e, br2, ov_bit, &e_b);
        e.ccx(br2, x_reg[m_x - 1], ov_bit);
    }

    // 7. Uncompute `mask`, release leased `ov_bit`/`carry`, un-normalize `B`/`A`, uncompute `neg_z`, `br2`, `br1`, `en`!
    if use_mask {
        let mask = &extra[..max_e_ab];
        let pref_tmp = &extra[max_e_ab..];
        let mut eq = EqPrefix::new(en, v_reg, pref_tmp, &dpool);
        for t in (1..max_e_ab).rev() {
            eq.emit_eq(e, t, mask[t]);
            e.cx(mask[t - 1], mask[t]);
        }
        eq.emit_eq(e, 0, mask[0]);
        e.cx(en, mask[0]);
        eq.finish(e);
    }
    if !clean_carry {
        e.cx(en, ov_bit);
        e.cx(en, carry);
    }
    e.reverse(|s| s.right_clean(&[br2], b_reg, v_reg, c_bit, true, &dpool));
    e.x(br2);
    e.reverse(|s| s.right_clean(&[en, br2], a_reg, v_reg, c_bit, true, &dpool));
    e.x(br2);
    if let Some((nz, q_add)) = neg_z {
        e.x(q_add);
        e.ccx(en, q_add, nz);
        e.x(q_add);
    }
    e.x(b_reg[0]);
    e.ccx(en, b_reg[0], br2);
    e.x(b_reg[0]);
    if en_owned {
        e.mcx_dirty(ctrls, en, &dpool);
    }
}

/// Branch 1 (`B` odd, `A = 2^a * A_odd`, `0 <= a < la`):
fn case123_branch1(
    e: &mut Emit,
    p: &WalkParams,
    en_ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    add_b: Option<u16>,
    ctz_cap: usize,
    vlast_en_guarded: bool,
) {
    let la = a_reg.len();
    let eff_la = la.min(ctz_cap);
    let en = free_clean[0];
    let rest = &free_clean[1..];
    let nz_need = if add_b.filter(|&q| q != NONE).is_some() { 1usize } else { 0 };
    let n_loan = if OPT_OUTER_CTRL_LOAN.load(Ordering::Relaxed) && en_ctrls.len() >= 2 {
        en_ctrls.len() - 1
    } else {
        0
    };
    if eff_la >= 2
        && free_clean.len() >= 1 + nz_need
        && (free_clean.len() + n_loan) >= 2 + nz_need
        && (eff_la - 1) < x_reg.len()
    {
        branch1_chunked(e, p, en_ctrls, x_reg, a_reg, b_reg, free_clean, dirty, add_b, ctz_cap, vlast_en_guarded);
        return;
    }

    // Fallback for tight levels (`rest.len() < b_need + 3`):
    // Iterate constant `a_val` in `0 .. eff_la` (needs ONLY `1` clean helper `en`, leasing `b_reg[0]` when `rest` is empty).
    let rest_gen = rest.len().saturating_sub(usize::from(vlast_en_guarded));
    for a_val in 0..eff_la {
        // Compute `en_a = all(en_ctrls) & (a_reg[0..a_val] == 0) & (a_reg[a_val] == 1)` directly into `en`!
        e.xs(&a_reg[..a_val]);
        let mut cc = Vec::with_capacity(en_ctrls.len() + a_val + 1);
        cc.extend_from_slice(en_ctrls);
        cc.extend_from_slice(&a_reg[..a_val]);
        cc.push(a_reg[a_val]);
        e.mcx_dirty(&cc, en, dirty);
        e.xs(&a_reg[..a_val]);

        // Now `en == 1` iff Branch 1 AND `ctz(A) == a_val`!
        let (tc, need_guard_tc) = if rest_gen > 0 {
            (rest[0], false)
        } else {
            e.cx(en, b_reg[0]);
            (b_reg[0], true)
        };
        branch1_const_a_body(e, p, en, a_val, x_reg, a_reg, b_reg, tc, need_guard_tc, dirty, add_b);
        if need_guard_tc {
            e.cx(en, b_reg[0]);
        }

        // Uncompute `en` back to `0` (`a_reg` has been restored to original!)
        e.xs(&a_reg[..a_val]);
        e.mcx_dirty(&cc, en, dirty);
        e.xs(&a_reg[..a_val]);
    }
}

/// Exact Branch 1 body for a compile-time constant `a_val` (`0 <= a_val < la`).
/// `en == 1` guarantees `B` odd, `a_reg[0..a_val] == 0`, `a_reg[a_val] == 1`.
/// If `need_guard_tc == true`, `tc` is `0` whenever `en == 1` (may be dirty when `en == 0`), so any
/// gate controlled on `tc` MUST also be controlled on `en`!
fn branch1_const_a_body(
    e: &mut Emit,
    p: &WalkParams,
    en: u16,
    a_val: usize,
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    tc: u16,
    need_guard_tc: bool,
    dirty: &[u16],
    add_b: Option<u16>,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let lb = b_reg.len();

    // 1. Shift `a_reg` right by `a_val`: now `a_reg[0..la - a_val] = A_odd` (with `a_reg[0] == 1`),
    //    and `e_slice = &a_reg[la - a_val .. la]` are `a_val` clean zeros!
    if a_val > 0 {
        e.crot_right(&[en], a_reg, a_val, dirty);
    }
    let e_slice = &a_reg[la - a_val..la];
    let a_odd = &a_reg[..la - a_val];
    let mut xe: Vec<u16> = Vec::with_capacity(m_x + a_val);
    xe.extend_from_slice(x_reg);
    xe.extend_from_slice(e_slice);
    let w_tot = m_x + a_val;

    let add_excl: Vec<u16> = add_b.filter(|&q| q != NONE).into_iter().collect();
    let dpool = make_dirty(dirty, &[], &[&[en, tc], &xe, a_odd, b_reg, &add_excl]);

    // Helper: controlled asym-add `(en, bit) -> dst += src` using `tc` (safe even if `tc` dirty when `en == 0`)
    let cadd_asym_safe = |e: &mut Emit, c2: &[u16], src: &[u16], dst: &[u16]| {
        if need_guard_tc {
            e.cadd_asym_guarded(en, c2, src, dst, tc, &dpool);
        } else {
            e.cadd_asym(c2, src, dst, tc, &dpool);
        }
    };

    // 2. `(X || E) <- (B * X) mod 2^{m_x + a_val}`:
    //    For `i = m_x - 1` down to `0`: if `en & X[i]`: `xe[i + 1 .. w_tot] += B[1..lb]`.
    if lb > 1 {
        for i in (0..m_x).rev() {
            let dst = &xe[i + 1..w_tot];
            if dst.is_empty() { continue; }
            let use_b = (lb - 1).min(dst.len());
            cadd_asym_safe(e, &[en, x_reg[i]], &b_reg[1..1 + use_b], dst);
        }
    }

    // 3. `(X || E) <- (P +/- (X || E)) mod 2^{m_x + a_val}`:
    if add_b == Some(NONE) {
        e.csub_const_naf(&[en], &xe, &p.c_naf, &dpool);
    } else if let Some(q_add) = add_b {
        e.x(q_add);
        for &q in &xe { e.ccx(en, q_add, q); }
        e.x(q_add);
        e.csub_const_naf(&[en], &xe, &p.c_naf, &dpool);
        e.x(q_add);
        e.cinc_dirty(&[en, q_add], &xe, &dpool);
        e.x(q_add);
    } else {
        for &q in &xe { e.cx(en, q); }
        e.csub_const_naf(&[en], &xe, &p.cm1_naf, &dpool);
    }
    if w_tot > p.n {
        e.cx(en, xe[p.n]);
    }

    // 4. Shift `(X || E)` right by `a_val` -> bottom `a_val` bits (known 0!) move into `E` (`e_slice` = `0^{a_val}`!),
    //    and top `m_x` bits land in `x_reg[0..m_x]`!
    if a_val > 0 {
        // Exact 2-step shift: CSWAP `x_reg[j]` with `e_slice[j]` for `j < a_val`, then rotate `x_reg` right by `a_val`!
        // Wait: check! Suppose `m_x = 5, a_val = 2`: `xe = [x0, x1, x2, x3, x4, e0, e1]` with `x0 == 0, x1 == 0`.
        // Swap `x0 <-> e0`, `x1 <-> e1`: `x = [e0, e1, x2, x3, x4]`, `e = [0, 0]`.
        // Rotate `x` right by `2`: `x = [x2, x3, x4, e0, e1]`! EXACT!
        // Note: `a_val < la <= m_x`? CHECK! Could `a_val >= m_x`?
        // In `W1`: `la <= k <= 127`, `m_x >= m - 1 >= 129`, so `a_val < la < m_x` ALWAYS!
        // What about in `N = 16`? `la <= 7`, `m_x >= 9`, so `a_val < m_x` ALWAYS!
        assert!(a_val < m_x, "branch1_const_a_body: a_val={} >= m_x={}", a_val, m_x);
        for j in 0..a_val {
            e.cswap(&[en], x_reg[j], e_slice[j], &dpool);
        }
        e.crot_right(&[en], x_reg, a_val, &dpool);
    }

    // 5. In-place exact odd division `X <- A_odd^{-1} * X mod 2^{m_x}`:
    //    For `i = 0 .. m_x - 1`: if `en & X[i]`: `X[i+1..m_x] -= A_odd[1..]`.
    if a_odd.len() > 1 {
        for i in 0..m_x - 1 {
            let dst = &x_reg[i + 1..m_x];
            let use_a = (a_odd.len() - 1).min(dst.len());
            if use_a == 0 { continue; }
            let src = &a_odd[1..1 + use_a];
            if need_guard_tc {
                e.csub_asym_guarded(en, &[en, x_reg[i]], src, dst, tc, &dpool);
            } else {
                e.csub_asym(&[en, x_reg[i]], src, dst, tc, &dpool);
            }
        }
    }

    // 6. Un-normalize `a_reg` left by `a_val`!
    if a_val > 0 {
        e.crot_left(&[en], a_reg, a_val, dirty);
    }
}

// Carry across the static/dynamic boundary without materializing a clean
// row enable. The lower sum uses a borrowed copy of en AND row.
fn joined_borrowed_row(
    e: &mut Emit, en: u16, row: u16, src: &[u16], lo: &[u16], hi: &[u16],
    eng: MaskEngine<'_>, pool: &[u16],
) {
    joined_controls(e, &[en,row], src, lo, hi, eng, pool);
}

fn packed_core(
    e: &mut Emit, cc: &[u16], a: &[u16], b: &[u16], off: usize,
    eng: MaskEngine<'_>, pool: &[u16],
) {
    if cc.len() == 2 {
        masked_core(e, cc[0], Some(cc[1]), true, a, b, off, off+b.len(), eng, pool);
        return;
    }
    let MaskEngine::Direct { v_reg, max_v } = eng else { unreachable!() };
    for i in 1..a.len() { e.ccx(b[i-1], a[i-1], a[i]); }
    for i in (0..a.len()).rev() {
        let controls = [cc, &[a[i]]].concat();
        emit_direct_gt_mcx(e, v_reg, max_v, off+i, &controls, b[i], pool);
        if i > 0 { e.ccx(b[i-1], a[i-1], a[i]); }
    }
}

fn joined_controls(
    e: &mut Emit, cc: &[u16], src: &[u16], lo: &[u16], hi: &[u16],
    eng: MaskEngine<'_>, pool: &[u16],
) {
    let k = lo.len();
    let n = k + hi.len();
    let end = n.min(src.len());
    let (pad, rest) = pool.split_at(n - end);
    let a = [&src[..end], pad].concat();
    let b = [lo, hi].concat();
    masked_linear(e, &a, &b, false);
    for i in 0..k { e.ccx(b[i], a[i], a[i+1]); }
    packed_core(e, cc, &a[k..], hi, 0, eng, rest);
    e.ccx(b[k-1], a[k-1], a[k]);
    e.finish_borrowed_sum(cc, &a[..k], lo, rest[0], &rest[1..], None);
    // The lower difference ladder was already undone through index k-1.
    for i in (k-1).max(1)..n-1 { e.cx(a[i], a[i+1]); }
    for i in 1..n { e.cx(a[i], b[i]); }
    if !pad.is_empty() {
        let dst = &hi[end-k..];
        masked_linear(e, pad, dst, false);
        e.reverse(|s| packed_core(s, cc, pad, dst, end-k, eng, rest));
        masked_linear(e, pad, dst, true);
    }
}

// When the midpoint carry is set on an enabled row, the row selector
// is necessarily one. Its complement can then hold the overflow flag.
fn add_with_masked_overflow(
    e: &mut Emit, en: u16, row: u16, a: &[u16], lo: &[u16], hi: &[u16],
    carry: u16, ext: &[u16], eng: MaskEngine<'_>, dirty: &[u16], sub: bool,
) {
    let add = |s: &mut Emit| {
        s.cadd_cout_with_mid(&[en,row], a, lo, carry, dirty, |t| {
            t.cinc_dirty(&[en,carry], hi, dirty);
            t.zero_test(&[en,carry], hi, row, dirty);
            masked_inc_eng_gated(t, en, carry, Some((row,true)), ext, eng, dirty);
            t.zero_test(&[en,carry], hi, row, dirty);
        });
    };
    if sub { e.reverse(add); } else { add(e); }
}

// A decrement on a fixed word followed by v active high bits. Conjugate
// the inverse dirty addition by simultaneous complements of both words.
// The fixed low writes need no external enable, since the two ladders
// cancel on every sector where the complement is absent.
fn dec_through_mask(
    e: &mut Emit, en: u16, ctrl: &[u16], low: &[u16], high: &[u16],
    eng: MaskEngine<'_>, pool: &[u16],
) {
    let k = low.len();
    let b = [low, high].concat();
    let (a, rest) = pool.split_at(b.len());
    let flip = |s: &mut Emit| {
        s.mcx_dirty(ctrl, a[0], rest);
        s.mcx_dirty(ctrl, a[1], rest);
        s.mcx_dirty(ctrl, b[0], rest);
    };
    let core = |s: &mut Emit| {
        for i in 0..k { s.ccx(b[i], a[i], a[i+1]); }
        masked_core(s, en, None, false, &a[k..], high, 0, high.len(), eng, rest);
        for i in (0..k).rev() {
            s.ccx(b[i], a[i], a[i+1]);
            s.cx(a[i], b[i]);
        }
    };
    masked_linear(e, a, &b, false);
    flip(e);
    e.reverse(core);
    flip(e);
    core(e);
    masked_linear(e, a, &b, true);
}

// The residual valuation has one implicit digit. After all even shifts,
// rem[0] distinguishes a trailing one from a trailing 10. In the second
// case shift only the suffix, erasing its known wrapped one.
fn norm_implicit(e: &mut Emit, en: &[u16], rem: &[u16], v: &[u16], pool: &[u16]) {
    norm_implicit_tmp(e,en,rem,v,pool,None);
}

fn norm_implicit_tmp(e: &mut Emit, en: &[u16], rem: &[u16], v: &[u16], pool: &[u16], tmp: Option<u16>) {
    let rotate = |s: &mut Emit, cc: &[u16], bits: &[u16], step: usize| {
        if let Some(t) = tmp {
            s.mcx_dirty(cc,t,pool);
            s.crot_right(&[t],bits,step,pool);
            s.mcx_dirty(cc,t,pool);
        } else { s.crot_right(cc,bits,step,pool); }
    };
    for i in (1..v.len()).rev() {
        let step = 1usize << i;
        e.zero_test(en, &rem[..step], v[i], pool);
        rotate(e,&[en,&[v[i]]].concat(),rem,step);
    }
    e.mcx_dirty(en, rem[0], pool);
    let odd = [en,&rem[..1]].concat();
    rotate(e,&odd,&rem[1..],1);
    e.mcx_dirty(&odd, *rem.last().unwrap(), pool);
}

// No persistent carry wire. A short source borrows a high word for
// its padding and cancels that word at its own offset.
fn implicit_rows(
    e: &mut Emit, en: &[u16], src: &[u16], dst: &[u16], rows: usize,
    high: &[u16], eng: MaskEngine<'_>, pool: &[u16],
) {
    if let MaskEngine::Direct { v_reg,max_v }=eng {
        let w=high.len();
        let n=dst.len()+w;
        if n>=32 && src.len()*2>=n && pool.len()>=n+n.saturating_sub(src.len())+2
            && (w==0 || w==max_v && w<1usize<<v_reg.len() && v_reg.len()<=5 && rows>=w) {
            // A right rotation by v puts inactive digits first,
            // followed by dst and then the v live high digits.
            let z=[high,dst].concat();
            let rotate=|s: &mut Emit| s.barrel_rot_left(&[],&z,v_reg,pool);
            if w>0 { e.reverse(rotate); }
            loan_rows(e,src,&z,pool,|s,i,sel,d| {
                if i<w {
                    emit_direct_gt_mcx(s,v_reg,w,w-1-i,&[en,&[z[i]]].concat(),sel,d);
                } else if i>=rows {
                    // Retain dst[0..rows] and the active high part.
                    // The two tests are disjoint on 0 <= v <= w.
                    let k=i-rows;
                    if k<w {
                        s.mcx_dirty(&[en,&[z[i]]].concat(),sel,d);
                        emit_direct_gt_mcx(s,v_reg,w,w-1-k,&[en,&[z[i]]].concat(),sel,d);
                    }
                    if i>=dst.len() {
                        emit_direct_gt_mcx(s,v_reg,w,w-1-(i-dst.len()),&[en,&[z[i]]].concat(),sel,d);
                    }
                } else { s.mcx_dirty(&[en,&[z[i]]].concat(),sel,d); }
            },|_| {});
            if w>0 { rotate(e); }
            return;
        }
    }
    let upper = |s: &mut Emit, row: u16, off: usize| {
        if en.len() == 1 {
            masked_add_off_eng_ex(s, en[0], row, true, src, high, off, eng, pool);
        } else {
            let b = &high[off..];
            let a = &src[..b.len()];
            masked_linear(s, a, b, false);
            packed_core(s, &[en, &[row]].concat(), a, b, off, eng, pool);
            masked_linear(s, a, b, true);
        }
    };
    for j in (0..high.len().saturating_sub(1)).rev() { upper(e, high[j], j+1); }
    for i in (0..rows).rev() {
        let row = dst[i];
        let cc = [en, &[row]].concat();
        let low = &dst[i+1..];
        if high.is_empty() {
            cadd_asym_dirty_mc(e, &cc, &src[..src.len().min(low.len())], low, pool);
        } else if low.is_empty() {
            upper(e, row, 0);
        } else if src.len() >= low.len() {
            joined_controls(e, &cc, src, low, high, eng, pool);
        } else {
            let (pad, rest) = pool.split_at(low.len()-src.len());
            let padded = [src, pad].concat();
            joined_controls(e, &cc, &padded, low, high, eng, rest);
            e.reverse(|s| joined_controls(s, &cc, pad, &low[src.len()..], high, eng, rest));
        }
    }
}

fn pick_chunk_blo(span: usize, f: usize, nz: usize) -> usize {
    let b_max = ceil_log2(span).max(1);
    let direct_b5 = OPT_DIRECT_B5.load(Ordering::Relaxed);
    let f6_single = direct_b5 && OPT_F6_SINGLE_CHUNK.load(Ordering::Relaxed);
    if f6_single && f == 6 + nz && b_max >= 5 {
        return 5;
    }
    // `f in 2+nz ..= 5+nz`: `leased_cbit` + `MaskEngine::Direct` (`b_lo = f - 1 - nz <= 4`, ZERO `in_e`!)
    if f <= 5 + nz {
        return f.saturating_sub(1 + nz).min(4).min(b_max).max(1);
    }
    // `f >= 6+nz`: `clean_cbit` (`en, c_bit, [nz], v_reg[b_lo]` = `2 + nz + b_lo`)
    if b_max <= 4 {
        return b_max;
    }
    let avail = f.saturating_sub(2 + nz);
    let b_tree = (avail / 2).min(b_max);
    let b_lo = if b_tree < 5 {
        avail.min(5).min(b_max).max(b_tree)
    } else {
        b_tree
    };
    b_lo.max(1)
}

/// True iff lending an `en`-guarded wire as `free_clean.last()` (`new_fc_len` total) lands strictly
/// in `v_reg[last]` (either `case123_unified` `Direct` mode when `OPT_DIRECT_B5` is enabled, or chunked mode)!
fn can_lend_vlast(new_fc_len: usize, eff_ctz: usize) -> bool {
    let direct_b5 = OPT_DIRECT_B5.load(Ordering::Relaxed);
    let max_direct_b = if direct_b5 { 5usize } else { 4usize };
    let b_max_u = ceil_log2(eff_ctz).max(1);
    let hdr_uni = (if b_max_u <= max_direct_b { 2 } else { 3 }) + b_max_u;
    if direct_b5 && b_max_u <= max_direct_b && new_fc_len == hdr_uni {
        return true;
    }
    if new_fc_len >= hdr_uni {
        return false;
    }
    let b_max_b2 = ceil_log2(eff_ctz.saturating_sub(1)).max(1);
    if new_fc_len >= 2 && new_fc_len <= 5 {
        (new_fc_len - 1) <= b_max_b2
    } else if new_fc_len == 6 {
        let need_b = if direct_b5 && OPT_F6_SINGLE_CHUNK.load(Ordering::Relaxed) { 5 } else { 4 };
        need_b <= b_max_b2
    } else if new_fc_len == 7 {
        5 <= b_max_b2
    } else {
        false
    }
}

/// Per-chunk clean-wire allocator for `branch1_chunked` & `branch2_chunked` supporting both baseline
/// static allocation and Cut 4 per-chunk `b_chunk = ceil_log2(span)` shrinking with `vlast_en_guarded` safety.
struct ChunkAlloc<'a> {
    leased_cbit: bool,
    clean_cbit_opt: Option<u16>,
    leased_in_e: bool,
    clean_in_e_opt: Option<u16>,
    v_reg: &'a [u16],
    pref: &'a [u16],
    extra_d: &'a [u16],
}

fn alloc_chunk_wires<'a>(
    pool: &'a [u16],
    f_tot: usize,
    nz_need: usize,
    b_lo: usize,
    span: usize,
    n_en_guarded: usize,
) -> ChunkAlloc<'a> {
    let direct_b5 = OPT_DIRECT_B5.load(Ordering::Relaxed);
    let per_chunk = OPT_PER_CHUNK_B.load(Ordering::Relaxed);
    let max_direct_b = if direct_b5 { 5usize } else { 4usize };
    let avail = pool.len();
    let avail_gen = avail.saturating_sub(n_en_guarded);

    if !per_chunk {
        let f6_single = direct_b5 && OPT_F6_SINGLE_CHUNK.load(Ordering::Relaxed) && f_tot == 6 + nz_need && b_lo == 5;
        let leased_cbit = f6_single || (f_tot <= 5 + nz_need && b_lo == f_tot.saturating_sub(1 + nz_need));
        let mut pos = 0usize;
        let clean_cbit_opt = if !leased_cbit {
            let q = pool[pos]; pos += 1; Some(q)
        } else {
            None
        };
        let use_direct = leased_cbit || b_lo == 1 || (b_lo <= max_direct_b && f_tot == 2 + nz_need + b_lo);
        let leased_in_e = !use_direct && b_lo >= 2 && f_tot == 2 + nz_need + b_lo;
        let clean_in_e_opt = if !use_direct && !leased_in_e {
            let q = pool[pos]; pos += 1; Some(q)
        } else {
            None
        };
        let v_reg = &pool[pos..pos + b_lo]; pos += b_lo;
        let extra = &pool[pos..];
        let pref = if (clean_in_e_opt.is_some() || leased_in_e) && b_lo >= 2 && !extra.is_empty() {
            &extra[..extra.len().min(b_lo - 1)]
        } else {
            &[]
        };
        let extra_d = if n_en_guarded > 0 { &[] } else { &extra[pref.len()..] };
        return ChunkAlloc { leased_cbit, clean_cbit_opt, leased_in_e, clean_in_e_opt, v_reg, pref, extra_d };
    }

    let b_c = ceil_log2(span).max(1).min(b_lo);
    let has_clean_cbit = avail_gen >= 1 && (avail - 1) >= b_c;
    let mut pos = 0usize;
    let clean_cbit_opt = if has_clean_cbit {
        let q = pool[pos]; pos += 1; Some(q)
    } else {
        None
    };
    let leased_cbit = clean_cbit_opt.is_none();
    let rem_tot = avail - pos;
    let rem_gen = avail_gen - pos;
    let (leased_in_e, clean_in_e_opt, pref): (bool, Option<u16>, &[u16]) = if leased_cbit || b_c <= 2 {
        (false, None, &[])
    } else if rem_gen >= 1 && (rem_tot - 1) >= b_c {
        let q = pool[pos]; pos += 1;
        let n_pref = (rem_gen - 1).min(rem_tot - 1 - b_c).min(b_c - 1);
        let pr = &pool[pos..pos + n_pref]; pos += n_pref;
        (false, Some(q), pr)
    } else if b_c <= max_direct_b {
        (false, None, &[])
    } else {
        (true, None, &[])
    };
    let v_reg = &pool[pos..pos + b_c];
    pos += b_c;
    let extra_d = if pos < avail_gen { &pool[pos..avail_gen] } else { &[] };
    ChunkAlloc { leased_cbit, clean_cbit_opt, leased_in_e, clean_in_e_opt, v_reg, pref, extra_d }
}

/// Chunked dynamic Branch 1 (`B` odd, `A = 2^{base + r} * A_odd`):
/// Leases `b_reg[0]` (`= 1` when `en == 1`) as `carry`, and `a_rem[0]` (`= 1` when `en == 1` after norm) as
/// `c_bit` (for tight `f` with `MaskEngine::Direct`, `b_lo in 1..=5`) or `in_e` (`Prefix`)!
fn branch1_chunked(
    e: &mut Emit,
    p: &WalkParams,
    en_ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    add_b: Option<u16>,
    ctz_cap: usize,
    vlast_en_guarded: bool,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let eff_la = la.min(ctz_cap);
    let lb = b_reg.len();
    let always_add = add_b == Some(NONE);
    let nz_need = if add_b.filter(|&q| q != NONE).is_some() { 1usize } else { 0 };
    let loan_ctrls: &[u16] = if OPT_OUTER_CTRL_LOAN.load(Ordering::Relaxed) && en_ctrls.len() >= 2 {
        &en_ctrls[..en_ctrls.len() - 1]
    } else {
        &[]
    };
    let mut fc_eff: Vec<u16> = Vec::with_capacity(free_clean.len() + loan_ctrls.len());
    fc_eff.extend_from_slice(free_clean);
    for &q in loan_ctrls {
        debug_assert!(!free_clean.contains(&q) && !x_reg.contains(&q) && !a_reg.contains(&q) && !b_reg.contains(&q));
        fc_eff.push(q);
    }
    let n_en_guarded = usize::from(vlast_en_guarded) + loan_ctrls.len();
    let b_lo = pick_chunk_blo(eff_la, fc_eff.len(), nz_need);
    let direct_x_ctrl = OPT_ALT_TOGGLE_ADD.load(Ordering::Relaxed);
    // The other odd low bit can hold one more CTZ digit. After
    // normalization the newly exposed odd low bit serves as carry.
    let widen = direct_x_ctrl && OPT_DIRECT_B5.load(Ordering::Relaxed)
        && fc_eff.len() == 1 + nz_need + b_lo && b_lo < 5
        && m_x + eff_la <= p.n
        && make_dirty(dirty, &[], &[en_ctrls, &fc_eff, x_reg, a_reg, b_reg, add_b.as_slice()])
            .len() >= 2usize << b_lo;
    let implicit = widen && b_lo < 4 && eff_la > (2usize << b_lo)
        && make_dirty(dirty, &[], &[en_ctrls, &fc_eff, x_reg, a_reg, b_reg, add_b.as_slice()])
            .len() >= m_x + eff_la + 32;
    let chunk_s = 1usize << (b_lo + usize::from(widen) + usize::from(implicit));

    let en = fc_eff[0];
    let mut base_pos = 1usize;
    let neg_z = if let Some(q_add) = add_b.filter(|&q| q != NONE) {
        let nz = fc_eff[base_pos];
        base_pos += 1;
        Some((nz, q_add))
    } else {
        None
    };
    let pool = &fc_eff[base_pos..];
    let avail_gen = pool.len().saturating_sub(n_en_guarded);
    let odd_low = b_reg[0];
    let add_excl: Vec<u16> = add_b.filter(|&q| q != NONE).into_iter().collect();

    let md = make_dirty(dirty,&[],&[en_ctrls,x_reg,a_reg,b_reg,free_clean,add_b.as_slice()]);
    let hoist = ctz_cap==20 && la>ctz_cap && (4..=16).contains(&chunk_s) && (!vlast_en_guarded || free_clean.len()>1)
        && 2*(la+1-ctz_cap)>=m_x && md.len()>=m_x+ctz_cap+en_ctrls.len()+8;
    let mut base = 0usize;
    while base < eff_la {
        let hi = (base + chunk_s).min(eff_la);
        let span = hi - base;
        if span == 1 {
            let extra_s1 = if avail_gen > 1 { &pool[1..avail_gen] } else { &[] };
            let used_s1: Vec<u16> = fc_eff.iter().copied().filter(|q| !extra_s1.contains(q)).collect();
            let dpool_s1 = make_dirty(dirty, extra_s1, &[en_ctrls, &used_s1, x_reg, a_reg, b_reg, &add_excl]);
            e.xs(&a_reg[..base]);
            let mut cc = Vec::with_capacity(en_ctrls.len() + base + 1);
            cc.extend_from_slice(en_ctrls);
            cc.extend_from_slice(&a_reg[..base]);
            cc.push(a_reg[base]);
            e.mcx_dirty(&cc, en, &dpool_s1);
            e.xs(&a_reg[..base]);
            if avail_gen > 0 {
                branch1_const_a_body(e, p, en, base, x_reg, a_reg, b_reg, pool[0], false, &dpool_s1, add_b);
            } else {
                e.cx(en, b_reg[0]);
                branch1_const_a_body(e, p, en, base, x_reg, a_reg, b_reg, b_reg[0], true, &dpool_s1, add_b);
                e.cx(en, b_reg[0]);
            }
            e.xs(&a_reg[..base]);
            e.mcx_dirty(&cc, en, &dpool_s1);
            e.xs(&a_reg[..base]);
            base = hi;
            continue;
        }

        let packed = implicit && span > (2usize << b_lo);
        let extended = widen && span > 1usize << b_lo;
        let wide_pool;
        let ca = if extended {
            wide_pool = if packed { [&[a_reg[base]][..], pool, &[odd_low]].concat() }
                else { [pool, &[odd_low]].concat() };
            ChunkAlloc { leased_cbit: true, clean_cbit_opt: None, leased_in_e: false,
                clean_in_e_opt: None, v_reg: &wide_pool, pref: &[], extra_d: &[] }
        } else {
            alloc_chunk_wires(pool, fc_eff.len(), nz_need, b_lo, span, n_en_guarded)
        };
        let leased_cbit = ca.leased_cbit;
        let clean_cbit_opt = ca.clean_cbit_opt;
        let leased_in_e = ca.leased_in_e;
        let clean_in_e_opt = ca.clean_in_e_opt;
        let v_reg = ca.v_reg;
        let pref = ca.pref;
        let mut used_fc: Vec<u16> = Vec::with_capacity(base_pos + 2 + v_reg.len() + pref.len() + n_en_guarded);
        used_fc.extend_from_slice(&fc_eff[..base_pos]);
        if let Some(q) = clean_cbit_opt { used_fc.push(q); }
        if let Some(q) = clean_in_e_opt { used_fc.push(q); }
        used_fc.extend_from_slice(v_reg);
        used_fc.extend_from_slice(pref);
        if n_en_guarded > 0 { used_fc.extend_from_slice(&pool[avail_gen..]); }
        let dpool = make_dirty(dirty, ca.extra_d, &[en_ctrls, &used_fc, x_reg, a_reg, b_reg, &add_excl]);

        let toggle_en = |e: &mut Emit| {
            e.xs(&a_reg[..base]);
            let mut cc0 = Vec::with_capacity(en_ctrls.len() + base);
            cc0.extend_from_slice(en_ctrls);
            cc0.extend_from_slice(&a_reg[..base]);
            e.mcx_dirty(&cc0, en, &dpool);
            e.xs(&a_reg[..base]);
            if hi < la {
                e.xs(&a_reg[..hi]);
                let mut cc1 = Vec::with_capacity(en_ctrls.len() + hi);
                cc1.extend_from_slice(en_ctrls);
                cc1.extend_from_slice(&a_reg[..hi]);
                e.mcx_dirty(&cc1, en, &dpool);
                e.xs(&a_reg[..hi]);
            }
        };
        toggle_en(e);
        for &q_loan in loan_ctrls {
            if v_reg.contains(&q_loan) {
                e.cx(en, q_loan);
            }
        }
        if let Some((nz, q_add)) = neg_z {
            e.x(q_add);
            e.ccx(en, q_add, nz);
            e.x(q_add);
        }
        // Lease `b_reg[0]` (`= 1` when `en == 1`) as `carry` (`0` when `en == 1`, dirty when `en == 0`)!
        e.cx(en, odd_low);

        let a_rem = &a_reg[base..la];
        let len_rem = a_rem.len();
        let max_ed = span - 1;
        let e_dyn: Vec<u16> = (0..max_ed).map(|t| a_rem[len_rem - 1 - t]).collect();
        let mut xe_static: Vec<u16> = Vec::with_capacity(m_x + base);
        xe_static.extend_from_slice(x_reg);
        xe_static.extend_from_slice(&a_reg[..base]);
        let m_s = xe_static.len();

        let mut dpool_xs = dpool.clone();
        dpool_xs.extend_from_slice(&a_rem[1..]);
        dpool_xs.extend_from_slice(&b_reg[1..]);

        // 1. Normalize `a_rem` right by `r = ctz(a_rem) in [0, span)`, then lease `a_rem[0]` if needed!
        if packed {
            norm_implicit(e, &[en], a_rem, v_reg, &dpool);
        } else {
            e.ctz_and_norm_right(&[en], a_rem, v_reg, &dpool);
            if leased_cbit || leased_in_e { e.cx(en, a_rem[0]); }
        }
        let c_bit = clean_cbit_opt.unwrap_or(a_rem[0]);
        let carry = if extended { c_bit } else { odd_low };
        let in_e_opt = if leased_in_e { Some(a_rem[0]) } else { clean_in_e_opt };
        let in_e_guarded = if leased_in_e { Some(en) } else { None };
        let eng = if let Some(in_e) = in_e_opt {
            MaskEngine::Prefix { v_reg, in_e, pref, in_e_guarded, max_v: span - 1 }
        } else {
            MaskEngine::Direct { v_reg, max_v: span - 1 }
        };
        let c_ctrls: &[u16] = if leased_cbit { &[en, c_bit] } else { &[c_bit] };

        // 2. `(xe_static || e_dyn) <- (B * X) mod 2^{m_s + r}` (`m_x` iterations!)
        if (packed || hoist && matches!(eng,MaskEngine::Direct { .. })) && lb > 1 {
            implicit_rows(e, &[en], &b_reg[1..], &xe_static, m_x, &e_dyn, eng, &dpool);
        } else if lb > 1 {
            for i in (0..m_x).rev() {
                let rem_s = m_s - 1 - i;
                if rem_s == 0 {
                    if leased_cbit && direct_x_ctrl {
                        masked_add_off_eng_ex(e, en, x_reg[i], true, &b_reg[1..lb], &e_dyn, 0, eng, &dpool);
                    } else {
                        e.ccx(en, x_reg[i], c_bit);
                        masked_add_off_eng_ex(e, en, c_bit, leased_cbit, &b_reg[1..lb], &e_dyn, 0, eng, &dpool);
                        e.ccx(en, x_reg[i], c_bit);
                    }
                } else {
                    let dst = &xe_static[i + 1..m_s];
                    let use_lo = (lb - 1).min(rem_s);
                    let b_lo_s = &b_reg[1..1 + use_lo];
                    let b_hi = &b_reg[1 + use_lo..lb];
                    if use_lo == rem_s && leased_cbit && direct_x_ctrl && !b_hi.is_empty()
                        && max_ed.saturating_sub(b_hi.len()) < dpool.len() {
                        joined_borrowed_row(e, en, x_reg[i], &b_reg[1..lb], dst, &e_dyn, eng, &dpool);
                    } else if use_lo == rem_s {
                        if leased_cbit && direct_x_ctrl {
                            if !b_hi.is_empty() {
                                masked_add_off_eng_ex(e, en, x_reg[i], true, b_hi, &e_dyn, 0, eng, &dpool);
                            }
                            e.cadd_cout_with_mid(&[en, x_reg[i]], b_lo_s, dst, carry, &dpool, |e| {
                                masked_inc_eng(e, en, carry, &e_dyn, eng, &dpool);
                            });
                        } else {
                            e.ccx(en, x_reg[i], c_bit);
                            if !b_hi.is_empty() {
                                masked_add_off_eng_ex(e, en, c_bit, leased_cbit, b_hi, &e_dyn, 0, eng, &dpool);
                            }
                            e.cadd_cout_with_mid(c_ctrls, b_lo_s, dst, carry, &dpool, |e| {
                                masked_inc_eng(e, en, carry, &e_dyn, eng, &dpool);
                            });
                            e.ccx(en, x_reg[i], c_bit);
                        }
                    } else {
                        let (x_lo, x_hi) = dst.split_at(use_lo);
                        if extended {
                            add_with_masked_overflow(e, en, x_reg[i], b_lo_s, x_lo, x_hi,
                                carry, &e_dyn, eng, &dpool, false);
                        } else if leased_cbit && direct_x_ctrl {
                            e.cadd_cout_with_mid(&[en, x_reg[i]], b_lo_s, x_lo, carry, &dpool, |e| {
                                e.cinc_dirty_cout_multi(&[en, carry], x_hi, c_bit, &dpool);
                                masked_inc_eng(e, en, c_bit, &e_dyn, eng, &dpool);
                                e.zero_test(&[en, carry], x_hi, c_bit, &dpool);
                            });
                        } else {
                            e.ccx(en, x_reg[i], c_bit);
                            e.cadd_cout_with_mid(c_ctrls, b_lo_s, x_lo, carry, &dpool, |e| {
                                e.ccx(en, x_reg[i], c_bit);
                                e.cinc_dirty_cout_multi(&[en, carry], x_hi, c_bit, &dpool);
                                masked_inc_eng(e, en, c_bit, &e_dyn, eng, &dpool);
                                e.zero_test(&[en, carry], x_hi, c_bit, &dpool);
                                e.ccx(en, x_reg[i], c_bit);
                            });
                            e.ccx(en, x_reg[i], c_bit);
                        }
                    }
                }
            }
        }

        // 3. `P +/- (xe_static || e_dyn)`
        if !always_add {
            let flip_ctrl = neg_z.map_or(en, |(nz, _)| nz);
            for &q in &xe_static { e.cx(flip_ctrl, q); }
            if let Some(in_e) = in_e_opt {
                let mut eq = if leased_in_e {
                    EqPrefix::new_guarded(en, flip_ctrl, v_reg, pref, &dpool)
                } else {
                    EqPrefix::new(flip_ctrl, v_reg, pref, &dpool)
                };
                e.cx(flip_ctrl, in_e);
                eq.emit_eq(e, 0, in_e);
                for t in 0..max_ed {
                    if t > 0 { eq.emit_eq(e, t, in_e); }
                    if leased_in_e { e.ccx(en, in_e, e_dyn[t]); } else { e.cx(in_e, e_dyn[t]); }
                }
                eq.emit_eq(e, max_ed, in_e);
                eq.finish(e);
            } else {
                for t in 0..max_ed {
                    emit_direct_gt_mcx(e, v_reg, span - 1, t, &[flip_ctrl], e_dyn[t], &dpool);
                }
            }
        }
        let apply_naf = |e: &mut Emit, step_ctrl: u16, pos_b: usize, is_neg: bool| {
            if pos_b >= m_s { return; }
            let x_tail = &xe_static[pos_b..m_s];
            if packed {
                let dec = |s: &mut Emit| dec_through_mask(s, en, &[step_ctrl], x_tail, &e_dyn, eng, &dpool);
                if is_neg { e.reverse(dec); } else { dec(e); }
            } else if !is_neg {
                e.cdec_dirty_bout(step_ctrl, x_tail, carry, &dpool_xs);
                masked_dec_eng(e, en, carry, &e_dyn, eng, &dpool);
                let mut cc1 = Vec::with_capacity(x_tail.len() + 1);
                cc1.push(step_ctrl);
                cc1.extend_from_slice(x_tail);
                e.mcx_dirty(&cc1, carry, &dpool_xs);
            } else {
                e.cinc_dirty_cout(step_ctrl, x_tail, carry, &dpool_xs);
                masked_inc_eng(e, en, carry, &e_dyn, eng, &dpool);
                e.zero_test(&[step_ctrl], x_tail, carry, &dpool_xs);
            }
        };
        let naf = if add_b.is_some() { &p.c_naf } else { &p.cm1_naf };
        if hoist && matches!(eng,MaskEngine::Direct { .. })
            && e.bias_extended(&[en],&xe_static,naf,&dpool,true,Some((&e_dyn,eng))) {
            if let Some((nz,_)) = neg_z { apply_naf(e,nz,0,true); }
        } else if always_add {
            for &(pb, is_neg) in &p.c_naf { apply_naf(e, en, pb, is_neg); }
        } else if let Some((nz, _)) = neg_z {
            for &(pb, is_neg) in &p.c_naf { apply_naf(e, en, pb, is_neg); }
            apply_naf(e, nz, 0, true);
        } else {
            for &(pb, is_neg) in &p.cm1_naf { apply_naf(e, en, pb, is_neg); }
        }
        if m_s > p.n {
            apply_naf(e, en, p.n, true);
        } else if m_s + max_ed > p.n {
            let t_n = p.n - m_s;
            if in_e_opt.is_some() {
                e.cx(en, c_bit);
                e.cx(en, carry);
                masked_add_off_eng_ex(e, en, c_bit, leased_cbit, &[carry], &e_dyn, t_n, eng, &dpool);
                e.cx(en, carry);
                e.cx(en, c_bit);
            } else {
                emit_direct_gt_mcx(e, v_reg, span - 1, t_n, &[en], e_dyn[t_n], &dpool);
            }
        }

        // 4. Right shift `(xe_static || e_dyn)` by `base + r` (`e_dyn` and `a_reg[0..base]` return to `0`!)
        if let Some(in_e) = in_e_opt {
            let mut eq = if leased_in_e {
                EqPrefix::new_guarded(en, en, v_reg, pref, &dpool)
            } else {
                EqPrefix::new(en, v_reg, pref, &dpool)
            };
            e.cx(en, in_e);
            eq.emit_eq(e, 0, in_e);
            for t in 0..max_ed {
                if t > 0 { eq.emit_eq(e, t, in_e); }
                if leased_in_e { e.cswap(&[en, in_e], xe_static[t], e_dyn[t], &dpool); } else { e.cswap(&[in_e], xe_static[t], e_dyn[t], &dpool); }
            }
            eq.emit_eq(e, max_ed, in_e);
            eq.finish(e);
        } else {
            for t in 0..max_ed {
                emit_direct_gt_cswap(e, v_reg, span - 1, t, &[en], xe_static[t], e_dyn[t], &dpool);
            }
        }
        e.barrel_rot_right(&[en], &xe_static, v_reg, &dpool);
        if base > 0 {
            e.crot_right(&[en], &xe_static, base, &dpool);
        }

        // One inverse after the loop suffices on disjoint valuation blocks.
        if !hoist && packed {
            e.reverse(|s| implicit_rows(s, &[en], &a_rem[1..], x_reg, m_x-1, &[], eng, &dpool));
        } else if !hoist && len_rem > 1 {
            for i in 0..m_x - 1 {
                let dst = &x_reg[i + 1..m_x];
                let use_a = (len_rem - 1).min(dst.len());
                if leased_cbit && direct_x_ctrl {
                    e.csub_asym_guarded(en, &[en, x_reg[i]], &a_rem[1..1 + use_a], dst, carry, &dpool);
                } else {
                    e.ccx(en, x_reg[i], c_bit);
                    e.csub_asym_guarded(en, c_ctrls, &a_rem[1..1 + use_a], dst, carry, &dpool);
                    e.ccx(en, x_reg[i], c_bit);
                }
            }
        }

        // 6. Release leased `a_rem[0]`, un-normalize `a_rem`, release leased `b_reg[0]`, uncompute `nz` & `en`
        if packed {
            e.reverse(|s| norm_implicit(s, &[en], a_rem, v_reg, &dpool));
        } else {
            if leased_cbit || leased_in_e { e.cx(en, a_rem[0]); }
            e.un_ctz_and_norm_right(&[en], a_rem, v_reg, &dpool);
        }
        e.cx(en, odd_low);
        if let Some((nz, q_add)) = neg_z {
            e.x(q_add);
            e.ccx(en, q_add, nz);
            e.x(q_add);
        }
        for &q_loan in loan_ctrls {
            if v_reg.contains(&q_loan) {
                e.cx(en, q_loan);
            }
        }
        toggle_en(e);
        base = hi;
    }
    if hoist { e.reverse(|s| marker_mul(s,en_ctrls,x_reg,a_reg,0,ctz_cap,&md,Some((en,false)))); }
}

/// Branch 2 (`A` odd, `B = 2^b * B_odd`, `1 <= b < lb`):
///   1. Normalize `B` right by `b` -> `E[0..b]` are `b` clean zeros (`B_odd` is zero-padded in `b_reg[0..lb-b]`).
///   2. `X <- (B_odd * X) mod 2^{m_x}` (`0` touches on `E`!).
///   3. Shift `X` left by `b` into `(X || E[0..b])` (`barrel_rot_left(X, b)` + `CSWAP(X[t], E[t])`).
///   4. `(X || E[0..b]) <- (P - (X || E[0..b])) mod 2^{m_x + b}` (incl. `W == n + 1` bit-`n` flip!).
///   5. `(X || E[0..b]) <- A^{-1} * (X || E[0..b]) mod 2^{m_x + b}`.
///   6. If `sign_cleanup`: `for t < b: CCX(in_e, X[m_x - 1], E[t])` clears `1^b -> 0^b` when `y < 0`!
///   7. Un-normalize `B` left by `b`.
fn case123_branch2(
    e: &mut Emit,
    p: &WalkParams,
    en_ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    add_b: Option<u16>,
    ctz_cap: usize,
    vlast_en_guarded: bool,
) {
    let _m_x = x_reg.len();
    let lb = b_reg.len();
    let eff_lb = lb.min(ctz_cap);
    let en = free_clean[0];
    let rest = &free_clean[1..];
    let nz_need = if add_b.filter(|&q| q != NONE).is_some() { 1usize } else { 0 };
    let n_loan = if OPT_OUTER_CTRL_LOAN.load(Ordering::Relaxed) && en_ctrls.len() >= 2 {
        en_ctrls.len() - 1
    } else {
        0
    };
    if eff_lb >= 3
        && free_clean.len() >= 1 + nz_need
        && (free_clean.len() + n_loan) >= 2 + nz_need
        && (eff_lb - 1) < x_reg.len()
    {
        branch2_chunked(e, p, en_ctrls, x_reg, a_reg, b_reg, free_clean, dirty, sign_cleanup, add_b, ctz_cap, vlast_en_guarded);
        return;
    }

    // Tight-tail constant-`b_val` fallback (`1 <= b_val < eff_lb`, needs ONLY `1` clean helper `en` + conditional `a_reg[0]`!)
    let rest_gen = rest.len().saturating_sub(usize::from(vlast_en_guarded));
    for b_val in 1..eff_lb {
        // Compute `en_b = all(en_ctrls) & (b_reg[1..b_val] == 0) & (b_reg[b_val] == 1)` directly into `en`!
        // Note: `b_reg[0]` is ALREADY flipped to `1` by caller (`en_ctrls` contains `b_reg[0]`)!
        e.xs(&b_reg[1..b_val]);
        let mut cc = Vec::with_capacity(en_ctrls.len() + b_val);
        cc.extend_from_slice(en_ctrls);
        cc.extend_from_slice(&b_reg[1..b_val]);
        cc.push(b_reg[b_val]);
        e.mcx_dirty(&cc, en, dirty);
        e.xs(&b_reg[1..b_val]);

        let (tc, need_guard_tc) = if rest_gen > 0 {
            (rest[0], false)
        } else {
            e.cx(en, a_reg[0]);
            (a_reg[0], true)
        };
        branch2_const_b_body(e, p, en, b_val, x_reg, a_reg, b_reg, tc, need_guard_tc, dirty, sign_cleanup, add_b);
        if need_guard_tc {
            e.cx(en, a_reg[0]);
        }

        e.xs(&b_reg[1..b_val]);
        e.mcx_dirty(&cc, en, dirty);
        e.xs(&b_reg[1..b_val]);
    }
}

fn branch2_const_b_body(
    e: &mut Emit,
    p: &WalkParams,
    en: u16,
    b_val: usize,
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    tc: u16,
    need_guard_tc: bool,
    dirty: &[u16],
    sign_cleanup: bool,
    add_b: Option<u16>,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let lb = b_reg.len();
    assert!(b_val >= 1 && b_val < lb && b_val < m_x);

    // Remember caller flipped `b_reg[0]` (`X(b_reg[0])`), so before rotating `b_reg`, temporarily restore `b_reg[0] = 0`!
    e.cx(en, b_reg[0]);
    e.crot_right(&[en], b_reg, b_val, dirty);
    let b_odd = &b_reg[..lb - b_val];
    let e_slice = &b_reg[lb - b_val..lb];
    let mut xe: Vec<u16> = Vec::with_capacity(m_x + b_val);
    xe.extend_from_slice(x_reg);
    xe.extend_from_slice(e_slice);
    let w_tot = m_x + b_val;

    let add_excl: Vec<u16> = add_b.filter(|&q| q != NONE).into_iter().collect();
    let dpool = make_dirty(dirty, &[], &[&[en, tc], &xe, a_reg, b_odd, &add_excl]);

    let cadd_asym_safe = |e: &mut Emit, c2: &[u16], src: &[u16], dst: &[u16]| {
        if need_guard_tc {
            e.cadd_asym_guarded(en, c2, src, dst, tc, &dpool);
        } else {
            e.cadd_asym(c2, src, dst, tc, &dpool);
        }
    };

    // 2. `X <- (B_odd * X) mod 2^{m_x}` (`0` touches on `e_slice`!)
    if b_odd.len() > 1 {
        for i in (0..m_x).rev() {
            let dst = &x_reg[i + 1..m_x];
            if dst.is_empty() { continue; }
            let use_b = (b_odd.len() - 1).min(dst.len());
            cadd_asym_safe(e, &[en, x_reg[i]], &b_odd[1..1 + use_b], dst);
        }
    }

    // 3. Shift `X` left by `b_val` into `(X || E)`:
    //    Rotate `X` left by `b_val` (`[x_{m-b}..x_{m-1}, x_0..x_{m-b-1}]`), then CSWAP `X[j]` with `E[j]` (`0..b_val`)!
    //    Now `X = [0^b, x_0..x_{m-b-1}]` and `E = [x_{m-b}..x_{m-1}]`, so `(X || E) == (X << b_val) mod 2^{m_x + b_val}`!
    e.crot_left(&[en], x_reg, b_val, &dpool);
    for j in 0..b_val {
        e.cswap(&[en], x_reg[j], e_slice[j], &dpool);
    }

    // 4. `(X || E) <- (P +/- (X || E)) mod 2^{m_x + b_val}` (incl. bit `p.n` flip when `w_tot > p.n`!)
    if add_b == Some(NONE) {
        e.csub_const_naf(&[en], &xe, &p.c_naf, &dpool);
    } else if let Some(q_add) = add_b {
        e.x(q_add);
        for &q in &xe { e.ccx(en, q_add, q); }
        e.x(q_add);
        e.csub_const_naf(&[en], &xe, &p.c_naf, &dpool);
        e.x(q_add);
        e.cinc_dirty(&[en, q_add], &xe, &dpool);
        e.x(q_add);
    } else {
        for &q in &xe { e.cx(en, q); }
        e.csub_const_naf(&[en], &xe, &p.cm1_naf, &dpool);
    }
    if w_tot > p.n {
        e.cx(en, xe[p.n]);
    }

    // 5. `(X || E) <- A^{-1} * (X || E) mod 2^{m_x + b_val}`:
    if la > 1 {
        for i in 0..w_tot - 1 {
            let dst = &xe[i + 1..w_tot];
            let use_a = (la - 1).min(dst.len());
            if use_a == 0 { continue; }
            let src = &a_reg[1..1 + use_a];
            if need_guard_tc {
                e.csub_asym_guarded(en, &[en, xe[i]], src, dst, tc, &dpool);
            } else {
                e.csub_asym(&[en, xe[i]], src, dst, tc, &dpool);
            }
        }
    }

    // 6. Sign-bit cleanup on `E`: when `y < 0`, `E == 1^{b_val}` and `X[m_x - 1] == 1`!
    if sign_cleanup {
        for &eq in e_slice {
            e.ccx(en, x_reg[m_x - 1], eq);
        }
    }

    // 7. Un-normalize `b_reg` left by `b_val` and restore `b_reg[0] = 1` (caller's flipped state)!
    e.crot_left(&[en], b_reg, b_val, dirty);
    e.cx(en, b_reg[0]);
}

/// Chunked dynamic Branch 2 (`A` odd, `B = 2^{base + r} * B_odd`, `base >= 1`):
/// Leases `a_reg[0]` (`= 1` when `en == 1`) as `carry` (`en`-guarded!), reducing clean header to
/// `3 + nz` (`b_lo = 1`) or `2 + b_lo + nz` (`MaskEngine::Direct`)!
fn branch2_chunked(
    e: &mut Emit,
    p: &WalkParams,
    en_ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    free_clean: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    add_b: Option<u16>,
    ctz_cap: usize,
    vlast_en_guarded: bool,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let lb = b_reg.len();
    let eff_lb = lb.min(ctz_cap);
    let always_add = add_b == Some(NONE);
    let nz_need = if add_b.filter(|&q| q != NONE).is_some() { 1usize } else { 0 };
    let loan_ctrls: &[u16] = if OPT_OUTER_CTRL_LOAN.load(Ordering::Relaxed) && en_ctrls.len() >= 2 {
        &en_ctrls[..en_ctrls.len() - 1]
    } else {
        &[]
    };
    let mut fc_eff: Vec<u16> = Vec::with_capacity(free_clean.len() + loan_ctrls.len());
    fc_eff.extend_from_slice(free_clean);
    for &q in loan_ctrls {
        debug_assert!(!free_clean.contains(&q) && !x_reg.contains(&q) && !a_reg.contains(&q) && !b_reg.contains(&q));
        fc_eff.push(q);
    }
    let n_en_guarded = usize::from(vlast_en_guarded) + loan_ctrls.len();
    let b_lo = pick_chunk_blo(eff_lb - 1, fc_eff.len(), nz_need);
    let direct_x_ctrl = OPT_ALT_TOGGLE_ADD.load(Ordering::Relaxed);
    // The other odd low bit can hold one more CTZ digit. After
    // normalization the newly exposed odd low bit serves as carry.
    let widen = direct_x_ctrl && OPT_DIRECT_B5.load(Ordering::Relaxed)
        && fc_eff.len() == 1 + nz_need + b_lo && b_lo < 5
        && m_x + eff_lb - 1 <= p.n
        && make_dirty(dirty, &[], &[en_ctrls, &fc_eff, x_reg, a_reg, b_reg, add_b.as_slice()])
            .len() >= 2usize << b_lo;
    let implicit = widen && b_lo < 4 && eff_lb - 1 > (2usize << b_lo)
        && make_dirty(dirty, &[], &[en_ctrls, &fc_eff, x_reg, a_reg, b_reg, add_b.as_slice()])
            .len() >= m_x + eff_lb + 32;
    let chunk_s = 1usize << (b_lo + usize::from(widen) + usize::from(implicit));

    let en = fc_eff[0];
    let mut base_pos = 1usize;
    let neg_z = if let Some(q_add) = add_b.filter(|&q| q != NONE) {
        let nz = fc_eff[base_pos];
        base_pos += 1;
        Some((nz, q_add))
    } else {
        None
    };
    let pool = &fc_eff[base_pos..];
    let avail_gen = pool.len().saturating_sub(n_en_guarded);
    let odd_low = a_reg[0];
    let add_excl: Vec<u16> = add_b.filter(|&q| q != NONE).into_iter().collect();

    let md = make_dirty(dirty,&[],&[en_ctrls,x_reg,a_reg,b_reg,free_clean,add_b.as_slice()]);
    let hoist = ctz_cap==20 && lb>ctz_cap && (4..=16).contains(&chunk_s) && (!vlast_en_guarded || free_clean.len()>1)
        && 2*(lb+1-ctz_cap)>=m_x && md.len()>=m_x+ctz_cap+en_ctrls.len()+8;
    if hoist { marker_mul(e,en_ctrls,x_reg,&b_reg[1..],0,ctz_cap-1,&md,Some((en,false))); }
    let mut base = 1usize;
    while base < eff_lb {
        let hi = (base + chunk_s).min(eff_lb);
        let span = hi - base;
        if span == 1 {
            let extra_s1 = if avail_gen > 1 { &pool[1..avail_gen] } else { &[] };
            let used_s1: Vec<u16> = fc_eff.iter().copied().filter(|q| !extra_s1.contains(q)).collect();
            let dpool_s1 = make_dirty(dirty, extra_s1, &[en_ctrls, &used_s1, x_reg, a_reg, b_reg, &add_excl]);
            e.xs(&b_reg[1..base]);
            let mut cc = Vec::with_capacity(en_ctrls.len() + base);
            cc.extend_from_slice(en_ctrls);
            cc.extend_from_slice(&b_reg[1..base]);
            cc.push(b_reg[base]);
            e.mcx_dirty(&cc, en, &dpool_s1);
            e.xs(&b_reg[1..base]);
            if avail_gen > 0 {
                branch2_const_b_body(e, p, en, base, x_reg, a_reg, b_reg, pool[0], false, &dpool_s1, sign_cleanup, add_b);
            } else {
                e.cx(en, a_reg[0]);
                branch2_const_b_body(e, p, en, base, x_reg, a_reg, b_reg, a_reg[0], true, &dpool_s1, sign_cleanup, add_b);
                e.cx(en, a_reg[0]);
            }
            e.xs(&b_reg[1..base]);
            e.mcx_dirty(&cc, en, &dpool_s1);
            e.xs(&b_reg[1..base]);
            base = hi;
            continue;
        }

        let packed = implicit && span > (2usize << b_lo);
        let extended = widen && span > 1usize << b_lo;
        let wide_pool;
        let ca = if extended {
            wide_pool = if packed { [&[b_reg[base]][..], pool, &[odd_low]].concat() }
                else { [pool, &[odd_low]].concat() };
            ChunkAlloc { leased_cbit: true, clean_cbit_opt: None, leased_in_e: false,
                clean_in_e_opt: None, v_reg: &wide_pool, pref: &[], extra_d: &[] }
        } else {
            alloc_chunk_wires(pool, fc_eff.len(), nz_need, b_lo, span, n_en_guarded)
        };
        let leased_cbit = ca.leased_cbit;
        let clean_cbit_opt = ca.clean_cbit_opt;
        let leased_in_e = ca.leased_in_e;
        let clean_in_e_opt = ca.clean_in_e_opt;
        let v_reg = ca.v_reg;
        let pref = ca.pref;
        let mut used_fc: Vec<u16> = Vec::with_capacity(base_pos + 2 + v_reg.len() + pref.len() + n_en_guarded);
        used_fc.extend_from_slice(&fc_eff[..base_pos]);
        if let Some(q) = clean_cbit_opt { used_fc.push(q); }
        if let Some(q) = clean_in_e_opt { used_fc.push(q); }
        used_fc.extend_from_slice(v_reg);
        used_fc.extend_from_slice(pref);
        if n_en_guarded > 0 { used_fc.extend_from_slice(&pool[avail_gen..]); }
        let dpool = make_dirty(dirty, ca.extra_d, &[en_ctrls, &used_fc, x_reg, a_reg, b_reg, &add_excl]);

        let toggle_en = |e: &mut Emit| {
            e.xs(&b_reg[1..base]);
            let mut cc0 = Vec::with_capacity(en_ctrls.len() + base - 1);
            cc0.extend_from_slice(en_ctrls);
            cc0.extend_from_slice(&b_reg[1..base]);
            e.mcx_dirty(&cc0, en, &dpool);
            e.xs(&b_reg[1..base]);
            if hi < lb {
                e.xs(&b_reg[1..hi]);
                let mut cc1 = Vec::with_capacity(en_ctrls.len() + hi - 1);
                cc1.extend_from_slice(en_ctrls);
                cc1.extend_from_slice(&b_reg[1..hi]);
                e.mcx_dirty(&cc1, en, &dpool);
                e.xs(&b_reg[1..hi]);
            }
        };
        toggle_en(e);
        for &q_loan in loan_ctrls {
            if v_reg.contains(&q_loan) {
                e.cx(en, q_loan);
            }
        }
        if let Some((nz, q_add)) = neg_z {
            e.x(q_add);
            e.ccx(en, q_add, nz);
            e.x(q_add);
        }
        e.cx(en, b_reg[0]);
        e.cx(en, odd_low);

        let b_rem = &b_reg[base..lb];
        let len_rem = b_rem.len();
        let max_ed = span - 1;
        let e_dyn: Vec<u16> = (0..max_ed).map(|t| b_rem[len_rem - 1 - t]).collect();
        let mut xe_static: Vec<u16> = Vec::with_capacity(m_x + base);
        xe_static.extend_from_slice(x_reg);
        xe_static.extend_from_slice(&b_reg[..base]);
        let m_s = xe_static.len();

        let mut dpool_xs = dpool.clone();
        dpool_xs.extend_from_slice(&a_reg[1..]);
        dpool_xs.extend_from_slice(&b_rem[1..]);

        // 1. Normalize `b_rem` right by `r = ctz(b_rem) in [0, span)`, then lease `b_rem[0]` if needed!
        if packed {
            norm_implicit(e, &[en], b_rem, v_reg, &dpool);
        } else {
            e.ctz_and_norm_right(&[en], b_rem, v_reg, &dpool);
            if leased_cbit || leased_in_e { e.cx(en, b_rem[0]); }
        }
        let c_bit = clean_cbit_opt.unwrap_or(b_rem[0]);
        let carry = if extended { c_bit } else { odd_low };
        let in_e_opt = if leased_in_e { Some(b_rem[0]) } else { clean_in_e_opt };
        let in_e_guarded = if leased_in_e { Some(en) } else { None };
        let eng = if let Some(in_e) = in_e_opt {
            MaskEngine::Prefix { v_reg, in_e, pref, in_e_guarded, max_v: span - 1 }
        } else {
            MaskEngine::Direct { v_reg, max_v: span - 1 }
        };
        let c_ctrls: &[u16] = if leased_cbit { &[en, c_bit] } else { &[c_bit] };

        // The normalized product is shared when the marker fits.
        if !hoist && packed {
            implicit_rows(e, &[en], &b_rem[1..], x_reg, m_x-1, &[], eng, &dpool);
        } else if !hoist && len_rem > 1 {
            for i in (0..m_x).rev() {
                let dst = &x_reg[i + 1..m_x];
                if dst.is_empty() { continue; }
                let use_b = (len_rem - 1).min(dst.len());
                if leased_cbit && direct_x_ctrl {
                    e.cadd_asym_guarded(en, &[en, x_reg[i]], &b_rem[1..1 + use_b], dst, carry, &dpool);
                } else {
                    e.ccx(en, x_reg[i], c_bit);
                    e.cadd_asym_guarded(en, c_ctrls, &b_rem[1..1 + use_b], dst, carry, &dpool);
                    e.ccx(en, x_reg[i], c_bit);
                }
            }
        }

        // 3. Left shift `(e_dyn || b_reg[0..base] || x_reg)` by `base + r`!
        e.crot_left(&[en], &xe_static, base, &dpool);
        e.barrel_rot_left(&[en], &xe_static, v_reg, &dpool);
        if let Some(in_e) = in_e_opt {
            let mut eq = if leased_in_e {
                EqPrefix::new_guarded(en, en, v_reg, pref, &dpool)
            } else {
                EqPrefix::new(en, v_reg, pref, &dpool)
            };
            e.cx(en, in_e);
            eq.emit_eq(e, 0, in_e);
            for t in 0..max_ed {
                if t > 0 { eq.emit_eq(e, t, in_e); }
                if leased_in_e { e.cswap(&[en, in_e], xe_static[t], e_dyn[t], &dpool); } else { e.cswap(&[in_e], xe_static[t], e_dyn[t], &dpool); }
            }
            eq.emit_eq(e, max_ed, in_e);
            eq.finish(e);
        } else {
            for t in 0..max_ed {
                emit_direct_gt_cswap(e, v_reg, span - 1, t, &[en], xe_static[t], e_dyn[t], &dpool);
            }
        }

        // 4. `P +/- (xe_static || e_dyn)`
        if !always_add {
            let flip_ctrl = neg_z.map_or(en, |(nz, _)| nz);
            for &q in &xe_static { e.cx(flip_ctrl, q); }
            if let Some(in_e) = in_e_opt {
                let mut eq = if leased_in_e {
                    EqPrefix::new_guarded(en, flip_ctrl, v_reg, pref, &dpool)
                } else {
                    EqPrefix::new(flip_ctrl, v_reg, pref, &dpool)
                };
                e.cx(flip_ctrl, in_e);
                eq.emit_eq(e, 0, in_e);
                for t in 0..max_ed {
                    if t > 0 { eq.emit_eq(e, t, in_e); }
                    if leased_in_e { e.ccx(en, in_e, e_dyn[t]); } else { e.cx(in_e, e_dyn[t]); }
                }
                eq.emit_eq(e, max_ed, in_e);
                eq.finish(e);
            } else {
                for t in 0..max_ed {
                    emit_direct_gt_mcx(e, v_reg, span - 1, t, &[flip_ctrl], e_dyn[t], &dpool);
                }
            }
        }
        let apply_naf = |e: &mut Emit, step_ctrl: u16, pos_b: usize, is_neg: bool| {
            if pos_b >= m_s { return; }
            let x_tail = &xe_static[pos_b..m_s];
            if packed {
                let dec = |s: &mut Emit| dec_through_mask(s, en, &[step_ctrl], x_tail, &e_dyn, eng, &dpool);
                if is_neg { e.reverse(dec); } else { dec(e); }
            } else if !is_neg {
                e.cdec_dirty_bout(step_ctrl, x_tail, carry, &dpool_xs);
                masked_dec_eng(e, en, carry, &e_dyn, eng, &dpool);
                let mut cc1 = Vec::with_capacity(x_tail.len() + 1);
                cc1.push(step_ctrl);
                cc1.extend_from_slice(x_tail);
                e.mcx_dirty(&cc1, carry, &dpool_xs);
            } else {
                e.cinc_dirty_cout(step_ctrl, x_tail, carry, &dpool_xs);
                masked_inc_eng(e, en, carry, &e_dyn, eng, &dpool);
                e.zero_test(&[step_ctrl], x_tail, carry, &dpool_xs);
            }
        };
        let naf = if add_b.is_some() { &p.c_naf } else { &p.cm1_naf };
        if hoist && matches!(eng,MaskEngine::Direct { .. })
            && e.bias_extended(&[en],&xe_static,naf,&dpool,true,Some((&e_dyn,eng))) {
            if let Some((nz,_)) = neg_z { apply_naf(e,nz,0,true); }
        } else if always_add {
            for &(pb, is_neg) in &p.c_naf { apply_naf(e, en, pb, is_neg); }
        } else if let Some((nz, _)) = neg_z {
            for &(pb, is_neg) in &p.c_naf { apply_naf(e, en, pb, is_neg); }
            apply_naf(e, nz, 0, true);
        } else {
            for &(pb, is_neg) in &p.cm1_naf { apply_naf(e, en, pb, is_neg); }
        }
        if m_s > p.n {
            apply_naf(e, en, p.n, true);
        } else if m_s + max_ed > p.n {
            let t_n = p.n - m_s;
            if in_e_opt.is_some() {
                e.cx(en, c_bit);
                e.cx(en, carry);
                masked_add_off_eng_ex(e, en, c_bit, leased_cbit, &[carry], &e_dyn, t_n, eng, &dpool);
                e.cx(en, carry);
                e.cx(en, c_bit);
            } else {
                emit_direct_gt_mcx(e, v_reg, span - 1, t_n, &[en], e_dyn[t_n], &dpool);
            }
        }

        // 5. `(xe_static || e_dyn) <- A^{-1} * (xe_static || e_dyn) mod 2^{m_s + r}`
        if (packed || hoist && matches!(eng,MaskEngine::Direct { .. })) && la > 1 {
            e.reverse(|s| implicit_rows(s, &[en], &a_reg[1..], &xe_static, m_s, &e_dyn, eng, &dpool));
        } else if la > 1 {
            for i in 0..m_s {
                let rem_s = m_s - 1 - i;
                if rem_s == 0 {
                    if leased_cbit && direct_x_ctrl {
                        masked_sub_off_eng_ex(e, en, xe_static[i], true, &a_reg[1..la], &e_dyn, 0, eng, &dpool);
                    } else {
                        e.ccx(en, xe_static[i], c_bit);
                        masked_sub_off_eng_ex(e, en, c_bit, leased_cbit, &a_reg[1..la], &e_dyn, 0, eng, &dpool);
                        e.ccx(en, xe_static[i], c_bit);
                    }
                } else {
                    let dst = &xe_static[i + 1..m_s];
                    let use_lo = (la - 1).min(rem_s);
                    let a_lo = &a_reg[1..1 + use_lo];
                    let a_hi = &a_reg[1 + use_lo..la];
                    if use_lo == rem_s && leased_cbit && direct_x_ctrl && !a_hi.is_empty()
                        && max_ed.saturating_sub(a_hi.len()) < dpool.len() {
                        e.reverse(|s| joined_borrowed_row(s, en, xe_static[i], &a_reg[1..la], dst, &e_dyn, eng, &dpool));
                    } else if use_lo == rem_s {
                        if leased_cbit && direct_x_ctrl {
                            if !a_hi.is_empty() {
                                masked_sub_off_eng_ex(e, en, xe_static[i], true, a_hi, &e_dyn, 0, eng, &dpool);
                            }
                            e.csub_cout_with_mid(&[en, xe_static[i]], a_lo, dst, carry, &dpool, |e| {
                                masked_dec_eng(e, en, carry, &e_dyn, eng, &dpool);
                            });
                        } else {
                            e.ccx(en, xe_static[i], c_bit);
                            if !a_hi.is_empty() {
                                masked_sub_off_eng_ex(e, en, c_bit, leased_cbit, a_hi, &e_dyn, 0, eng, &dpool);
                            }
                            e.csub_cout_with_mid(c_ctrls, a_lo, dst, carry, &dpool, |e| {
                                masked_dec_eng(e, en, carry, &e_dyn, eng, &dpool);
                            });
                            e.ccx(en, xe_static[i], c_bit);
                        }
                    } else {
                        let (x_lo, x_hi) = dst.split_at(use_lo);
                        if extended {
                            add_with_masked_overflow(e, en, xe_static[i], a_lo, x_lo, x_hi,
                                carry, &e_dyn, eng, &dpool, true);
                        } else if leased_cbit && direct_x_ctrl {
                            e.csub_cout_with_mid(&[en, xe_static[i]], a_lo, x_lo, carry, &dpool, |e| {
                                e.cdec_dirty_bout_multi(&[en, carry], x_hi, c_bit, &dpool);
                                masked_dec_eng(e, en, c_bit, &e_dyn, eng, &dpool);
                                let mut cc1 = Vec::with_capacity(x_hi.len() + 2);
                                cc1.push(en);
                                cc1.push(carry);
                                cc1.extend_from_slice(x_hi);
                                e.mcx_dirty(&cc1, c_bit, &dpool);
                            });
                        } else {
                            e.ccx(en, xe_static[i], c_bit);
                            e.csub_cout_with_mid(c_ctrls, a_lo, x_lo, carry, &dpool, |e| {
                                e.ccx(en, xe_static[i], c_bit);
                                e.cdec_dirty_bout_multi(&[en, carry], x_hi, c_bit, &dpool);
                                masked_dec_eng(e, en, c_bit, &e_dyn, eng, &dpool);
                                let mut cc1 = Vec::with_capacity(x_hi.len() + 2);
                                cc1.push(en);
                                cc1.push(carry);
                                cc1.extend_from_slice(x_hi);
                                e.mcx_dirty(&cc1, c_bit, &dpool);
                                e.ccx(en, xe_static[i], c_bit);
                            });
                            e.ccx(en, xe_static[i], c_bit);
                        }
                    }
                }
            }
            if let Some(in_e) = in_e_opt {
                if max_ed > 1 {
                    for j in 0..max_ed - 1 {
                        let toggle_cbit_j = |e: &mut Emit| {
                            let mut eq = if leased_in_e {
                                EqPrefix::new_guarded(en, en, v_reg, pref, &dpool)
                            } else {
                                EqPrefix::new(en, v_reg, pref, &dpool)
                            };
                            let write_cb = |e: &mut Emit| {
                                if leased_in_e {
                                    e.mcx_dirty(&[en, in_e, e_dyn[j]], c_bit, &dpool);
                                } else {
                                    e.ccx(in_e, e_dyn[j], c_bit);
                                }
                            };
                            if j + 1 <= max_ed - j {
                                e.cx(en, in_e);
                                for z in 0..=j { eq.emit_eq(e, z, in_e); }
                                write_cb(e);
                                for z in (0..=j).rev() { eq.emit_eq(e, z, in_e); }
                                e.cx(en, in_e);
                            } else {
                                for z in j + 1..=max_ed { eq.emit_eq(e, z, in_e); }
                                write_cb(e);
                                for z in (j + 1..=max_ed).rev() { eq.emit_eq(e, z, in_e); }
                            }
                            eq.finish(e);
                        };
                        toggle_cbit_j(e);
                        let rem_e = max_ed - 1 - j;
                        let use_a = (la - 1).min(rem_e);
                        if use_a > 0 {
                            masked_sub_off_eng(e, en, c_bit, &a_reg[1..1 + use_a], &e_dyn, j + 1, eng, &dpool);
                        }
                        toggle_cbit_j(e);
                    }
                }
            } else if max_ed > 1 {
                for j in 0..max_ed - 1 {
                    emit_direct_gt_mcx(e, v_reg, span - 1, j, &[en, e_dyn[j]], c_bit, &dpool);
                    let rem_e = max_ed - 1 - j;
                    let use_a = (la - 1).min(rem_e);
                    if use_a > 0 {
                        masked_sub_off_eng_ex(e, en, c_bit, leased_cbit, &a_reg[1..1 + use_a], &e_dyn, j + 1, eng, &dpool);
                    }
                    emit_direct_gt_mcx(e, v_reg, span - 1, j, &[en, e_dyn[j]], c_bit, &dpool);
                }
            }
        }

        // 6. Sign-bit cleanup on `b_reg[0..base]` and `e_dyn[0..r]`
        if sign_cleanup {
            for &q in &b_reg[..base] {
                e.ccx(en, x_reg[m_x - 1], q);
            }
            if let Some(in_e) = in_e_opt {
                e.ccx(en, x_reg[m_x - 1], c_bit);
                let mut eq = if leased_in_e {
                    EqPrefix::new_guarded(en, c_bit, v_reg, pref, &dpool)
                } else {
                    EqPrefix::new(c_bit, v_reg, pref, &dpool)
                };
                e.cx(c_bit, in_e);
                eq.emit_eq(e, 0, in_e);
                for t in 0..max_ed {
                    if t > 0 { eq.emit_eq(e, t, in_e); }
                    if leased_in_e { e.ccx(en, in_e, e_dyn[t]); } else { e.cx(in_e, e_dyn[t]); }
                }
                eq.emit_eq(e, max_ed, in_e);
                eq.finish(e);
                e.ccx(en, x_reg[m_x - 1], c_bit);
            } else {
                for t in 0..max_ed {
                    emit_direct_gt_mcx(e, v_reg, span - 1, t, &[en, x_reg[m_x - 1]], e_dyn[t], &dpool);
                }
            }
        }

        // 7. Release leased `b_rem[0]`, un-normalize `b_rem`, release `a_reg[0]` (`carry`) & restore `b_reg[0] = 1`, uncompute `nz` & `en`
        if packed {
            e.reverse(|s| norm_implicit(s, &[en], b_rem, v_reg, &dpool));
        } else {
            if leased_cbit || leased_in_e { e.cx(en, b_rem[0]); }
            e.un_ctz_and_norm_right(&[en], b_rem, v_reg, &dpool);
        }
        e.cx(en, odd_low);
        e.cx(en, b_reg[0]);
        if let Some((nz, q_add)) = neg_z {
            e.x(q_add);
            e.ccx(en, q_add, nz);
            e.x(q_add);
        }
        for &q_loan in loan_ctrls {
            if v_reg.contains(&q_loan) {
                e.cx(en, q_loan);
            }
        }
        toggle_en(e);
        base = hi;
    }
}


// =================================================================================================
// LAYER 2: `WalkConfig`, Exact `Q_hi` / `divmod_inplace` / `compute_T_hat`, Coupled `(W1, W2)` Core,
//          and Clean-Room `emit_t_final`!
// =================================================================================================

#[derive(Clone, Copy, Debug)]
pub struct WalkConfig {
    /// Max `ctz` width inside `case123_replace_ex_cap` (`usize::MAX` for exact N=16; `24` for N=256).
    pub ctz_cap: usize,
    /// Per-level tail `ctz` widths for `k = 122, 123, 124, 125, 126, 127` (`[16; 6]` for 627-B).
    pub ctz_tail: [usize; 6],
    /// First level using tail `d_cap_c = 19` (`122` for v_lim=127 default; `123` for Q=626 k_tail=123).
    pub k_tail_start: usize,
    /// Max `d = k - bl(T)` handled in Band A `compute_T_hat` (`usize::MAX` for exact N=16; `24` for N=256).
    pub d_cap: usize,
    /// Max `d = k - bl(T)` handled in tight Band C `compute_T_hat` (`usize::MAX` for exact N=16; `20` for N=256).
    pub d_cap_c: usize,
    /// Levels `2..=k_fast_w1` use single-call Band A in `W1` (`0` for exact N=16; `103` for N=256).
    pub k_fast_w1: usize,
    /// Levels `2..=k_fast_w2` use single-call Band A in `W2` (`0` for exact N=16; `103` for N=256).
    pub k_fast_w2: usize,
}

impl WalkConfig {
    pub fn exact() -> Self {
        Self {
            ctz_cap: usize::MAX,
            ctz_tail: [usize::MAX; 6],
            k_tail_start: usize::MAX,
            d_cap: usize::MAX,
            d_cap_c: usize::MAX,
            k_fast_w1: 0,
            k_fast_w2: 0,
        }
    }

    pub fn n256_fast() -> Self {
        Self {
            ctz_cap: 24,
            ctz_tail: [16, 16, 16, 16, 16, 16],
            k_tail_start: 122,
            d_cap: 24,
            d_cap_c: 20,
            k_fast_w1: 103,
            k_fast_w2: 103,
        }
    }

    pub fn n256_q626_c20_k122() -> Self {
        Self { ctz_tail: [20, 20, 20, 20, 20, 20], k_tail_start: 122, ..Self::n256_fast() }
    }

    pub fn n256_q626_c20_k123() -> Self {
        Self { ctz_tail: [24, 20, 20, 20, 20, 20], k_tail_start: 123, ..Self::n256_fast() }
    }

    pub fn n256_q626_c18_k122() -> Self {
        Self { ctz_tail: [18, 18, 18, 18, 18, 18], k_tail_start: 122, ..Self::n256_fast() }
    }

    pub fn n256_q626_c18_k123() -> Self {
        Self { ctz_tail: [24, 18, 18, 18, 18, 18], k_tail_start: 123, ..Self::n256_fast() }
    }

    pub fn n256_q626_tail(ctz_tail: [usize; 6], k_tail_start: usize) -> Self {
        Self { ctz_tail, k_tail_start, ..Self::n256_fast() }
    }

    #[inline]
    pub fn ctz_for(&self, _p: &WalkParams, k: usize) -> usize {
        if self.ctz_cap == usize::MAX {
            usize::MAX
        } else if k >= 122 && k <= 127 {
            self.ctz_cap.min(self.ctz_tail[k - 122])
        } else if k > 127 {
            self.ctz_cap.min(self.ctz_tail[5])
        } else {
            self.ctz_cap
        }
    }

    #[inline]
    pub fn d_cap_c_for(&self, _p: &WalkParams, k: usize) -> usize {
        if self.d_cap_c == usize::MAX {
            usize::MAX
        } else if k >= self.k_tail_start {
            self.d_cap_c.min(19)
        } else if k > 103 {
            self.d_cap_c.min(20)
        } else {
            self.d_cap_c
        }
    }
}

impl WalkParams {
    #[inline] pub fn b_t_final(&self, j: usize) -> u16 { self.bit_base + j as u16 }
    #[inline] pub fn b_fire1(&self, k: usize) -> u16 { self.bit_base + self.v_lim as u16 + 4 * (k - 1) as u16 }
    #[inline] pub fn b_ov(&self, k: usize) -> u16 { self.bit_base + self.v_lim as u16 + 4 * (k - 1) as u16 + 1 }
    #[inline] pub fn b_sbit(&self, k: usize) -> u16 { self.bit_base + self.v_lim as u16 + 4 * (k - 1) as u16 + 2 }
    #[inline] pub fn b_fire2(&self, k: usize) -> u16 { self.bit_base + self.v_lim as u16 + 4 * (k - 1) as u16 + 3 }

    /// Return `P >> shift` for `P = 2^n - c_p` as `u128` (requires `n - shift <= 128`).
    pub fn p_shr_u128(&self, shift: usize) -> u128 {
        assert!(shift <= self.n && self.n - shift <= 128, "p_shr_u128 overflow: n={} shift={}", self.n, shift);
        let bits = self.n - shift;
        if bits == 0 { return 0; }
        let pow2 = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
        // `P = 2^n - c_p = (2^n - 1) - (c_p - 1)`.
        // Floor `(2^n - c_p) / 2^shift = (2^{n-shift} - 1) - floor((c_p - 1) / 2^shift)`?
        // Check: `2^n - c_p = (2^{n-shift} - 1)*2^shift + (2^shift - c_p)`.
        // Wait: if `c_p <= 2^shift`: `floor((2^shift - c_p) / 2^shift) = 0`, so `(P >> shift) = 2^{n-shift} - 1`!
        // In general: `c_sub = (c_p - 1) >> shift` if `shift < 64` else `0`!
        // Check with `c_p = 15, shift = 3`: `2^3 = 8`, `P = 65521 = 8190 * 8 + 1`, `65521 >> 3 = 8190 = (8191) - 1`,
        // and `(15 - 1) >> 3 = 14 >> 3 = 1`!
        // Check with `c_p = 15, shift = 4`: `65521 >> 4 = 4095 = 4095 - 0`, `(14 >> 4) = 0`!
        // Check with `c_p = 15, shift = 0`: `65521 = 65535 - 14`, `(14 >> 0) = 14`!
        let c_sub = if shift < 64 { ((self.c_p - 1) >> shift) as u128 } else { 0u128 };
        pow2 - c_sub
    }

    /// Reversed `t` register slice at level `k` (`t[j] = r_lanes[n - 1 - j]` for `0 <= j < k`).
    pub fn t_reg(&self, k: usize) -> Vec<u16> {
        (0..k).map(|j| self.r_lanes[self.n - 1 - j]).collect()
    }
}

/// Minimal signed NAF representation of `val` (`sum (-1)^is_neg * 2^pos == val`).
pub fn to_naf_u64(mut val: u64) -> Vec<(usize, bool)> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    while val > 0 {
        if val & 1 == 1 {
            let neg = (val & 3) == 3;
            out.push((pos, neg));
            if neg {
                val = (val + 1) >> 1;
            } else {
                val = (val - 1) >> 1;
            }
        } else {
            val >>= 1;
        }
        pos += 1;
    }
    out
}

impl<'a> Emit<'a> {
    // Complementing the addend and then the enabled sum yields a-b.
    fn difference(&mut self, en: u16, a: &[u16], b: &[u16], pool: &[u16]) {
        self.xs(a);
        self.cadd_mod(&[en],a,b,pool);
        self.xs(a);
        for &v in b { self.cx(en,v); }
    }

    /// Controlled 2's complement negation: `if all(ctrls): reg <- (-reg) mod 2^{reg.len()}`.
    pub fn cneg_mod(&mut self, ctrls: &[u16], reg: &[u16], dirty: &[u16]) {
        if reg.is_empty() { return; }
        for &q in reg {
            self.mcx_dirty(ctrls, q, dirty);
        }
        self.cinc_dirty(ctrls, reg, dirty);
    }

    /// Controlled addition of compile-time constant `val` into `reg` mod `2^{reg.len()}`.
    pub fn cadd_const_u64(&mut self, ctrls: &[u16], reg: &[u16], val: u64, dirty: &[u16]) {
        if val == 0 || reg.is_empty() { return; }
        let naf = to_naf_u64(val);
        self.cadd_const_naf(ctrls, reg, &naf, dirty);
    }

    pub fn csub_const_u64(&mut self, ctrls: &[u16], reg: &[u16], val: u64, dirty: &[u16]) {
        if val == 0 || reg.is_empty() { return; }
        let naf = to_naf_u64(val);
        self.csub_const_naf(ctrls, reg, &naf, dirty);
    }

    /// Compare `win >= (2^{lt - 1} + t_lo)` (where `t_lo` has length `lt - 1`, MSB of divisor is known `1`!)
    /// and XOR result into `out`, controlled on `ctrls`!
    /// Requires `win.len() == lt || win.len() == lt + 1`, and when `all(ctrls) == 1`: `win < 2 * (2^{lt-1} + t_lo)`.
    /// Does NOT touch any qubit representing the MSB of the divisor!
    pub fn cge_norm_div(&mut self, ctrls: &[u16], win: &[u16], t_lo: &[u16], out: u16, dirty: &[u16]) {
        let lt = t_lo.len() + 1;
        assert!(win.len() == lt || win.len() == lt + 1);
        let mut cc = Vec::with_capacity(ctrls.len() + 2);
        if win.len() == lt + 1 {
            // `win >= D` <=> `win[lt] == 1` OR (`win[lt] == 0 && win[lt - 1] == 1 && win[0..lt-1] >= t_lo`)
            cc.extend_from_slice(ctrls);
            cc.push(win[lt]);
            self.mcx_dirty(&cc, out, dirty);
            self.x(win[lt]);
            cc.push(win[lt - 1]);
            if t_lo.is_empty() {
                self.mcx_dirty(&cc, out, dirty);
            } else {
                self.cge(&cc, &win[..lt - 1], t_lo, out, dirty);
            }
            self.x(win[lt]);
        } else {
            // `win.len() == lt`: `win >= 2^{lt-1} + t_lo` <=> `win[lt - 1] == 1 && win[0..lt-1] >= t_lo`
            cc.extend_from_slice(ctrls);
            cc.push(win[lt - 1]);
            if t_lo.is_empty() {
                self.mcx_dirty(&cc, out, dirty);
            } else {
                self.cge(&cc, &win[..lt - 1], t_lo, out, dirty);
            }
        }
    }

    /// Subtract `(2^{lt - 1} + t_lo)` from `win` (`len == lt` or `lt + 1`) controlled on `ctrls`
    /// with ZERO extra clean carry qubit (and ZERO reads of divisor MSB)!
    pub fn csub_norm_div(&mut self, ctrls: &[u16], t_lo: &[u16], win: &[u16], dirty: &[u16]) {
        let lt = t_lo.len() + 1;
        assert!(win.len() == lt || win.len() == lt + 1);
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        if win.len() == lt {
            // Subtract `2^{lt - 1}` (flips `win[lt - 1]`), then subtract `t_lo` with borrow into `win[lt - 1]` (ZERO `clt`!)
            self.mcx_dirty(ctrls, win[lt - 1], dirty);
            if !t_lo.is_empty() {
                self.csub_cout(ctrls, t_lo, &win[..lt - 1], win[lt - 1], dirty);
            }
        } else {
            // `win.len() == lt + 1`:
            // 1. Subtract `2^{lt - 1}` from `[win[lt - 1], win[lt]]`:
            self.x(win[lt - 1]);
            cc.extend_from_slice(ctrls);
            cc.push(win[lt - 1]);
            self.mcx_dirty(&cc, win[lt], dirty);
            self.x(win[lt - 1]);
            self.mcx_dirty(ctrls, win[lt - 1], dirty);
            // 2. Subtract `t_lo` from `win[..lt - 1]` with zero-ancilla 2-bit borrow into `[win[lt - 1], win[lt]]` (ZERO `clt`s!)
            if !t_lo.is_empty() {
                self.csub_cout2(ctrls, t_lo, &win[..lt - 1], win[lt - 1], win[lt], dirty);
            }
        }
    }

    pub fn cadd_norm_div(&mut self, ctrls: &[u16], t_lo: &[u16], win: &[u16], dirty: &[u16]) {
        self.reverse(|e| e.csub_norm_div(ctrls, t_lo, win, dirty));
    }

    // One MAJ ladder for both the quotient predicate and subtraction.
    // cin is zero when enabled. sel, if supplied, is globally clean.
    fn div_step(&mut self, en: u16, q: u16, a: &[u16], win: &[u16],
                cin: u16, sel: Option<u16>, norm: bool, dirty: &[u16]) {
        let n = a.len();
        let (b, hi) = win.split_at(n);
        let prev = |i| if i == 0 { cin } else { a[i-1] };
        self.xs(b);
        for i in 0..n {
            self.cx(a[i], b[i]);
            self.cx(a[i], prev(i));
            self.ccx(b[i], prev(i), a[i]);
        }
        let borrow = a[n-1];
        if norm {
            let mut cc = vec![en, hi[0], borrow];
            if hi.len() == 2 {
                self.ccx(en, hi[1], q);
                self.x(hi[1]);
                cc.push(hi[1]);
            }
            self.x(borrow);
            self.mcx_dirty(&cc, q, dirty);
            self.x(borrow);
            if hi.len() == 2 { self.x(hi[1]); }
        } else {
            self.cx(en, q);
            self.zero_test(&[en,borrow], hi, q, dirty);
        }
        let d = sel.unwrap_or(dirty[0]);
        if sel.is_some() { self.ccx(en, q, d); }
        let mut sub = if sel.is_some() { vec![d] } else { vec![en,q] };
        if norm {
            if hi.len() == 2 {
                self.x(hi[0]);
                sub.push(hi[0]);
                self.mcx_dirty(&sub, hi[1], dirty);
                sub.pop();
                self.x(hi[0]);
            }
            self.mcx_dirty(&sub, hi[0], dirty);
            sub.push(borrow);
            if hi.len() == 2 {
                self.x(hi[0]);
                sub.push(hi[0]);
                self.mcx_dirty(&sub, hi[1], dirty);
                sub.pop();
                self.x(hi[0]);
            }
            self.mcx_dirty(&sub, hi[0], dirty);
        } else {
            sub.push(borrow);
            self.cdec_dirty(&sub, hi, dirty);
        }
        // prev(i) holds a_i XOR carry_i until the corresponding UMA.
        if sel.is_none() {
            for i in 0..n {
                self.ccx(d, prev(i), b[i]);
                self.cx(d, b[i]);
            }
            self.ccx(en, q, d);
        }
        for i in (0..n).rev() {
            self.ccx(b[i], prev(i), a[i]);
            self.ccx(d, prev(i), b[i]);
            self.cx(a[i], prev(i));
            self.cx(a[i], b[i]);
        }
        self.ccx(en, q, d);
        if sel.is_none() { for &bit in b { self.cx(d, bit); } }
        self.xs(b);
    }

    // Non-restoring division. A selected subtraction complements the
    // dirty padding, so its high bias is P+1 instead of -P. The extra
    // ones are precisely the previous quotient digits, repaid below.
    fn signed_div(&mut self, en: u16, x: &[u16], d: &[u16], q: &[u16],
                  sel: u16, pool: &[u16], guarded: bool) {
        let n = d.len();
        let m = q.len();
        let l = x.len();
        let (pad,loans) = pool.split_at(l-n);
        let word = [d,pad].concat();
        let first = l-n-1;
        debug_assert!(m>first && m<l && (!guarded || m==first+1));
        let toggle = |e: &mut Self,s: usize| {
            if s+1==m { e.x(sel); } else { e.ccx(en,q[s+1],sel); }
        };
        // Here x includes one extra top zero. Until D fits in the
        // trial window, the quotient bit is necessarily zero.
        // Cache the fits predicates in the still vacant quotient.
        // Only their differences are retained on disabled inputs.
        let prefix=|u:&mut Self,s:usize| {
            let a=d[l-s-1];
            u.x(a);
            if s==first+1 { u.cx(a,q[s]); }
            else { u.ccx(a,q[s-1],q[s]); }
            u.x(a);
        };
        for s in first+1..m { prefix(self,s); }
        for s in (first+1..m).rev() {
            let k = l-s;
            toggle(self,s);
            for &b in &x[s..] { self.cx(sel,b); }
            self.add_mod(&word[..k],&x[s..]);
            for &b in &x[s..] { self.cx(sel,b); }
            toggle(self,s);
            self.x(x[l-1]);
            prefix(self,s);
            if s==first+1 {
                self.zero_test(&[en,x[l-1]],&d[k-1..],q[s],pool);
            } else {
                // q[s-1] is only conditionally clean. Use a guarded
                // tap and restore it before reading the next prefix.
                self.x(d[k-1]);
                self.mcx_dirty(&[en,x[l-1],q[s-1],d[k-1]],q[s],pool);
                self.x(d[k-1]);
            }
            self.x(x[l-1]);
        }
        // Successive source masks differ by one adjacent difference.
        toggle(self,first);
        for j in 0..=n {
            if j<n { self.cx(sel,x[first+j]); }
            self.cx(word[j],x[first+j]);
        }
        for j in (1..l).rev() { self.cx(word[j-1],word[j]); }
        let enable = |e: &mut Self| {
            if guarded { for &v in &d[..n-1] { e.cx(v,en); } }
        };
        for s in (0..=first).rev() {
            let b = &x[s..];
            let k = b.len();
            if s<first {
                if guarded {
                    for &v in &b[1..=n] { self.cx(sel,v); }
                    toggle(self,s+1);
                    toggle(self,s);
                    for &v in &b[..n] { self.cx(sel,v); }
                } else {
                    self.cx(sel,b[n]);
                    toggle(self,s);
                    for &v in &b[1..n] { self.cx(sel,v); }
                    toggle(self,s+1);
                    self.cx(sel,b[0]);
                }
                enable(self);
                for j in 0..k { self.cx(word[j],b[j]); }
            }
            self.cx(sel,word[n]);
            for j in 1..k { self.ccx(b[j-1],word[j-1],word[j]); }
            for j in (1..k).rev() {
                self.cx(word[j],b[j]);
                self.ccx(b[j-1],word[j-1],word[j]);
            }
            self.cx(word[0],b[0]);
            self.cx(sel,word[n]);
            enable(self);
            // The masked high digit holds sign XOR sel.
            self.ccx(en,b[n],q[s]);
            self.cx(en,q[s]);
            self.ccx(en,sel,q[s]);
        }
        enable(self);
        for j in 1..l { self.cx(word[j-1],word[j]); }
        for j in 0..l { self.cx(word[j],x[j]); }
        for &v in &x[..n] { self.cx(sel,v); }
        toggle(self,0);
        self.ccx(en,q[0],sel);
        self.x(sel);
        self.cadd_mod(&[sel],&word,x,loans);
        self.x(sel);
        self.cadd_mod(&[sel],pad,&x[n..],loans);
        self.ccx(en,q[0],sel);
        if guarded {
            // A dirty selector on disabled inputs reverses every sign.
            self.csub_mod(&[sel],&word,x,loans);
            self.cadd_mod(&[sel],pad,&x[n..],loans);
            self.cinc_dirty(&[sel],&x[n..],pool);
        }
        if m==first+1 {
            self.x(x[l-1]);
            self.csub_mod(&[en],&[&q[1..],&[sel]].concat(),&x[n..],pool);
        } else {
            self.csub_mod(&[en],&q[1..first+2],&x[n..],pool);
        }
    }

    // In the exact single-divisor branches the enable certifies the
    // physical leading one. Lend it as cin and keep the selector clean.
    fn divmod_with_leading_one(&mut self, en: u16, x: &[u16], divisor: &[u16],
                               q: &[u16], sel: Option<u16>, dirty: &[u16]) {
        let (&msb, low) = divisor.split_last().unwrap();
        let extra: Vec<_> = sel.into_iter().collect();
        let pool = make_dirty(dirty, &[], &[&[en], x, divisor, q, &extra]);
        if low.len() < 12 || pool.is_empty() {
            self.divmod_inplace_norm(&[en],x,low,q,sel,dirty);
            return;
        }
        self.cx(en,msb);
        for s in (0..q.len()).rev() {
            if s+1+divisor.len()==x.len() && pool.len()>=s+2 {
                if let Some(tmp) = sel.filter(|_|s>=3) {
                    self.cx(en,msb);
                    self.signed_div(en,x,divisor,&q[..=s],tmp,&pool,false);
                    return;
                } else if sel.is_none() && s>=3 {
                    self.signed_div(en,x,&[low,&[en]].concat(),&q[..=s],msb,&pool,true);
                    self.cx(en,msb);
                    return;
                }
            }
            if s + divisor.len() > x.len() { continue; }
            let end = (s + divisor.len() + 1).min(x.len());
            self.div_step(en,q[s],low,&x[s..end],msb,sel,true,&pool);
        }
        self.cx(en,msb);
    }

    /// Zero-extra-ancilla in-place restoring division:
    /// When `all(ctrls) == 1`: `(X = t + q * D, 0^{lq}) -> (t, q)` where `0 <= t < D`, `0 <= q < 2^{lq}`,
    /// `D = 2^{j - 1} + d_lo` (`j >= 2`, MSB `D[j - 1] == 1`!).
    /// Its exact reverse `play_rev(divmod_inplace)` maps `(t, q) -> (t + q * D, 0^{lq})`!
    pub fn divmod_inplace_norm(
        &mut self,
        ctrls: &[u16],
        x_reg: &[u16],
        d_lo: &[u16],
        q_reg: &[u16],
        and_bit: Option<u16>,
        dirty: &[u16],
    ) {
        let j = d_lo.len() + 1;
        let lx = x_reg.len();
        let lq = q_reg.len();
        let ab_excl: Vec<u16> = and_bit.into_iter().collect();
        let dpool = make_dirty(dirty, &[], &[ctrls, x_reg, d_lo, q_reg, &ab_excl]);
        let mut c_sub = Vec::with_capacity(ctrls.len() + 1);
        for s in (0..lq).rev() {
            if s + j > lx { continue; }
            let hi = (s + j + 1).min(lx);
            let win = &x_reg[s..hi];
            if let (Some(cin), [en]) = (and_bit, ctrls) {
                if d_lo.len() >= 12 && !dpool.is_empty() {
                    self.div_step(*en, q_reg[s], d_lo, win, cin, None, true, &dpool);
                    continue;
                }
            }
            self.cge_norm_div(ctrls, win, d_lo, q_reg[s], &dpool);
            c_sub.clear();
            c_sub.extend_from_slice(ctrls);
            c_sub.push(q_reg[s]);
            if let Some(ab) = and_bit {
                self.mcx_dirty(&c_sub, ab, &dpool);
                self.csub_norm_div(&[ab], d_lo, win, &dpool);
                self.mcx_dirty(&c_sub, ab, &dpool);
            } else {
                self.csub_norm_div(&c_sub, d_lo, win, &dpool);
            }
        }
    }

    /// Zero-extra-ancilla in-place restoring division for ANY unnormalized divisor `d_reg` (`>= 2`):
    /// When `all(ctrls) == 1`: `(X = t + q * D, 0^{lq}) -> (t, q)` where `0 <= t < D`, `0 <= q < 2^{lq}`,
    /// `D = d_reg` (`ld >= 2` bits, unknown leading zeros!), `lx = x_reg.len() >= ld`.
    /// Requires `ok_bit` (1 clean bit) disjoint from `ctrls, x_reg, d_reg, q_reg`.
    /// Optional `and_bit` (1 clean bit) drops every 2-ctrl `csub_mod`/`csub_asym` (`6n` CCX) to 1-ctrl (`3n + 2` CCX)!
    pub fn divmod_inplace_any_d(
        &mut self,
        ctrls: &[u16],
        x_reg: &[u16],
        d_reg: &[u16],
        q_reg: &[u16],
        ok_bit: u16,
        and_bit: Option<u16>,
        dirty: &[u16],
    ) {
        let ld = d_reg.len();
        let lx = x_reg.len();
        let lq = q_reg.len();
        assert!(lx >= ld && ld >= 1);
        let ab_excl: Vec<u16> = and_bit.into_iter().collect();
        let dpool = make_dirty(dirty, &[], &[ctrls, x_reg, d_reg, q_reg, &[ok_bit], &ab_excl]);
        let mut c_sub = Vec::with_capacity(ctrls.len() + 2);
        if let ([en],Some(top)) = (ctrls,and_bit) {
            if ld>=12 && lq>=4 && lq<lx && lx-ld<lq && dpool.len()>=lq+3 {
                self.signed_div(*en,&[x_reg,&[top]].concat(),d_reg,q_reg,ok_bit,&dpool,false);
                return;
            }
        }
        for s in (0..lq).rev() {
            if s >= lx { continue; }
            let hi_len = lx - s;
            if hi_len <= ld {
                // `D << s` fits in `lx` bits iff `d_reg[hi_len..ld] == 0`:
                self.zero_test(ctrls, &d_reg[hi_len..ld], ok_bit, &dpool);
                if let Some(cin) = and_bit {
                    if hi_len >= 12 && !dpool.is_empty() {
                        self.div_step(ok_bit, q_reg[s], &d_reg[..hi_len], &x_reg[s..], cin, None, false, &dpool);
                        self.zero_test(ctrls, &d_reg[hi_len..ld], ok_bit, &dpool);
                        continue;
                    }
                }
                self.cge(&[ok_bit], &x_reg[s..lx], &d_reg[..hi_len], q_reg[s], &dpool);
                if let Some(ab) = and_bit {
                    self.ccx(ok_bit, q_reg[s], ab);
                    self.csub_mod(&[ab], &d_reg[..hi_len], &x_reg[s..lx], &dpool);
                    self.ccx(ok_bit, q_reg[s], ab);
                } else {
                    self.csub_mod(&[ok_bit, q_reg[s]], &d_reg[..hi_len], &x_reg[s..lx], &dpool);
                }
                self.zero_test(ctrls, &d_reg[hi_len..ld], ok_bit, &dpool);
            } else {
                // `hi_len > ld`: `D << s` always fits in `x_reg[s..lx]` (`hi_len` bits vs `ld` bits)!
                // `x_reg[s..lx] >= D` <=> `x_reg[s + ld .. lx] != 0` OR (`x_reg[s + ld .. lx] == 0 && x_reg[s..s+ld] >= D`)!
                if let [en] = ctrls {
                    if s>=3 && s+1+ld==lx && dpool.len()>=s+2 {
                        self.signed_div(*en,x_reg,d_reg,&q_reg[..=s],ok_bit,&dpool,false);
                        return;
                    }
                    if ld >= 6 && !dpool.is_empty() {
                        self.div_step(*en, q_reg[s], d_reg, &x_reg[s..], ok_bit, and_bit, false, &dpool);
                        continue;
                    }
                }
                let top = &x_reg[s + ld..lx];
                self.nonzero_test(ctrls, top, q_reg[s], &dpool);
                self.zero_test(ctrls, top, ok_bit, &dpool);
                self.cge(&[ok_bit], &x_reg[s..s + ld], d_reg, q_reg[s], &dpool);
                self.zero_test(ctrls, top, ok_bit, &dpool);
                c_sub.clear();
                c_sub.extend_from_slice(ctrls);
                c_sub.push(q_reg[s]);
                if let Some(ab) = and_bit {
                    self.mcx_dirty(&c_sub, ab, &dpool);
                    self.csub_asym(&[ab], d_reg, &x_reg[s..lx], ok_bit, &dpool);
                    self.mcx_dirty(&c_sub, ab, &dpool);
                } else {
                    self.csub_asym(&c_sub, d_reg, &x_reg[s..lx], ok_bit, &dpool);
                }
            }
        }
    }
}

/// Zero-`R_div` Gray-code QROM XOR: `if en: tgt ^= table[addr]` (`table.len() == 1 << addr.len()`).
/// If `c_bit_guarded == true`, `c_bit` is `0` when `en == 1` and may be dirty when `en == 0`.
/// Uses full `EqPrefix` when `extra_clean.len() >= b - 1`, partial outer+inner `EqPrefix` when
/// `1 <= extra_clean.len() < b - 1`, and direct 1-pass `mcx_dirty` when `tgt.len() == 1`!
fn gray_qrom_xor(
    e: &mut Emit,
    en: u16,
    addr: &[u16],
    tgt: &[u16],
    table: &[u64],
    c_bit: u16,
    c_bit_guarded: bool,
    extra_clean: &[u16],
    dirty: &[u16],
) {
    gray_qrom_xor_ex(e, en, addr, tgt, table, c_bit, c_bit_guarded, extra_clean, false, dirty);
}

// Deposit one product into selected output bits. Conjugation by a
// CX fanout cancels the pivot's incoming value, even on dirty targets.
fn xor_product_word(e: &mut Emit, a: u16, b: u16, tgt: &[u16], word: u64) {
    let i = word.trailing_zeros() as usize;
    if i >= tgt.len() { return; }
    let pivot = tgt[i];
    let fanout = |s: &mut Emit| {
        for j in i+1..tgt.len() {
            if word >> j & 1 != 0 { s.cx(pivot, tgt[j]); }
        }
    };
    fanout(e);
    e.ccx(a, b, pivot);
    fanout(e);
}

// Deposit p*base XOR p*x*diff with a shared pivot. Only use the
// expansion when at most three additional CX pay for one saved CCX.
fn paired_word(e: &mut Emit, p: u16, x: u16, t: &[u16], base: u64, diff: u64) -> bool {
    let common = base & diff;
    if common == 0 || (diff & !base).count_ones() > 4 { return false; }
    let k = common.trailing_zeros() as usize;
    if k >= t.len() { return false; }
    let q = t[k];
    let fan = |s: &mut Emit, word: u64| {
        for (j, &r) in t.iter().enumerate() {
            if j != k && word >> j & 1 != 0 { s.cx(q, r); }
        }
    };
    fan(e, common);
    e.cx(p, q);
    fan(e, diff & !base);
    e.ccx(p, x, q);
    fan(e, diff);
    for (j, &r) in t.iter().enumerate() {
        if (base & !diff) >> j & 1 != 0 { e.cx(p, r); }
    }
    true
}

// Move a product lane directly between sibling address digits. The
// initial lane contents may be arbitrary. Restore the address before
// visiting the child. Each transition saves one CCX for two CX.
fn next_product(e: &mut Emit, prod: u16, d: u16, prev: &mut Option<u16>, x: u16) {
    if let Some(y) = *prev {
        e.cx(y, x);
        e.ccx(prod, x, d);
        e.cx(y, x);
    } else {
        e.ccx(prod, x, d);
    }
    *prev = Some(x);
}

// Evaluate F = F0 XOR x*(F0 XOR F1), recursing on the two cofactors.
// Reuse each product lane after its subtree has been uncomputed.
fn xor_anf_clean(
    e: &mut Emit, enable: u16, a: &[u16], tgt: &[u16], table: &[u64],
    clean: &[u16], global: usize, dirty: &[u16],
) {
    fn visit(
        e: &mut Emit, en: u16, prod: u16, guarded: bool, a: &[u16], tgt: &[u16],
        f: &[u64], clean: &[u16], global: usize, dirty: &[u16],
    ) {
        if f.iter().all(|&v| v == 0) { return; }
        if a.is_empty() {
            if guarded {
                xor_product_word(e, en, prod, tgt, f[0]);
                return;
            }
            for (i,&q) in tgt.iter().enumerate() {
                if f[0] >> i & 1 != 0 {
                    e.cx(prod, q);
                }
            }
            return;
        }
        if clean.is_empty() {
            assert!(!guarded);
            xor_anf_dirty(e, Some(prod), a, tgt, f, dirty);
            return;
        }
        let (&d, more) = clean.split_first().unwrap();
        let pair = !guarded && paired_word(e, prod, a[0], tgt, f[0], f[0] ^ f[1]);
        if !pair { visit(e, en, prod, guarded, &[], tgt, &f[..1], clean, global, dirty); }
        let mut prev = None;
        for i in usize::from(pair)..a.len() {
            let half = 1usize << i;
            let diff: Vec<_> = (0..half).map(|j| f[j] ^ f[half+j]).collect();
            if diff.iter().all(|&v| v == 0) { continue; }
            if i == 0 && !guarded && diff[0].count_ones() <= 5 {
                xor_product_word(e, prod, a[i], tgt, diff[0]);
                continue;
            }
            next_product(e, prod, d, &mut prev, a[i]);
            visit(e, en, d, global == 0, &a[..i], tgt, &diff, more, global.saturating_sub(1), dirty);
        }
        if let Some(x) = prev { e.ccx(prod, x, d); }
    }
    let pool = if clean.len() >= a.len() {clean} else {&clean[..global]};
    visit(e, enable, enable, false, a, tgt, table, pool, global, dirty);
}

#[allow(clippy::too_many_arguments)]
fn gray_qrom_xor_ex(
    e: &mut Emit,
    en: u16,
    addr: &[u16],
    tgt: &[u16],
    table: &[u64],
    c_bit: u16,
    c_bit_guarded: bool,
    extra_clean: &[u16],
    extra_guarded: bool,
    dirty: &[u16],
) {
    let b = addr.len();
    assert_eq!(table.len(), 1usize << b);
    let dpool = make_dirty(dirty, &[], &[&[en, c_bit], addr, tgt, extra_clean]);
    if (2..=12).contains(&b) && dpool.len() >= b {
        // A global clean product needs only CX taps. A conditionally clean
        // product can have arbitrary off-sector contents, so guard its taps.
        let mut clean = Vec::new();
        if !c_bit_guarded { clean.push(c_bit); }
        if !extra_guarded { clean.extend_from_slice(extra_clean); }
        let global = clean.len();
        if c_bit_guarded { clean.push(c_bit); }
        if extra_guarded { clean.extend_from_slice(extra_clean); }
        if b>=7 && global>0 && tgt.len()<=12 {
            xor_anf_bank(e,Some(en),addr,tgt,table,&dpool,&clean[..global]);
        } else if clean.len() < b && global == 0 {
            xor_anf_dirty(e, Some(en), addr, tgt, table, &dpool);
        } else {
            xor_anf_clean(e, en, addr, tgt, table, &clean, global, &dpool);
        }
        return;
    }
    if b == 0 {
        let v = table[0];
        for (j, &q) in tgt.iter().enumerate() {
            if (v >> j) & 1 == 1 {
                e.cx(en, q);
            }
        }
        return;
    }
    // 1. Full prefix tree (`extra_clean.len() >= b - 1`, works even if `c_bit_guarded` or `extra_guarded`!):
    if extra_clean.len() >= b.saturating_sub(1) {
        let pref = &extra_clean[..b - 1];
        let mut eq = if extra_guarded {
            EqPrefix::new_guarded(en, en, addr, pref, &dpool)
        } else {
            EqPrefix::new(en, addr, pref, &dpool)
        };
        for idx in 0..(1usize << b) {
            let v = table[idx];
            if v == 0 { continue; }
            if v.count_ones() == 1 {
                let bit = v.trailing_zeros() as usize;
                eq.emit_eq(e, idx, tgt[bit]);
            } else {
                eq.emit_eq(e, idx, c_bit);
                for (j, &q) in tgt.iter().enumerate() {
                    if (v >> j) & 1 == 1 {
                        if c_bit_guarded { e.ccx(en, c_bit, q); } else { e.cx(c_bit, q); }
                    }
                }
                eq.emit_eq(e, idx, c_bit);
            }
        }
        eq.finish(e);
        return;
    }
    // 2. Partial prefix tree (`1 <= m_c < b - 1`): outer Gray-code over `addr[m_c..b]` into `outer_bit`,
    //    inner `EqPrefix` over `addr[0..m_c]` using `inner_pref` (`m_c - 1` bits) -> amortizes `mcx_dirty` by `2^{m_c}`!
    //    Note: for 1-bit `tgt` (`tgt.len() == 1`), `m_c == 1` pays `2 * 2^{b-1} = 2^b` `mcx(b)` vs fallback #3's
    //    single-pass `~0.5 * 2^b` `mcx(b+1)` (`1.7x` cheaper!), so require `m_c >= 2` when `tgt.len() == 1`!
    let m_c = extra_clean.len();
    if m_c >= 2 || (m_c == 1 && tgt.len() >= 2) {
        let b_out = b - m_c;
        let addr_in = &addr[..m_c];
        let addr_out = &addr[m_c..b];
        let outer_bit = extra_clean[0];
        let inner_pref = &extra_clean[1..m_c];
        let n_in = 1usize << m_c;
        let mut cur_mask = 0usize;
        let mut cc = Vec::with_capacity(b_out + 1);
        cc.push(en);
        cc.extend_from_slice(addr_out);
        for step in 0..(1usize << b_out) {
            let hi = step ^ (step >> 1);
            let base = hi << m_c;
            if table[base..base + n_in].iter().all(|&v| v == 0) {
                continue;
            }
            let want_mask = (!hi) & ((1usize << b_out) - 1);
            let diff = cur_mask ^ want_mask;
            for i in 0..b_out {
                if (diff >> i) & 1 == 1 { e.x(addr_out[i]); }
            }
            cur_mask = want_mask;
            e.mcx_dirty(&cc, outer_bit, &dpool);
            let mut eq = if extra_guarded {
                EqPrefix::new_guarded(en, outer_bit, addr_in, inner_pref, &dpool)
            } else {
                EqPrefix::new(outer_bit, addr_in, inner_pref, &dpool)
            };
            for lo in 0..n_in {
                let v = table[base | lo];
                if v == 0 { continue; }
                if v.count_ones() == 1 {
                    let bit = v.trailing_zeros() as usize;
                    eq.emit_eq(e, lo, tgt[bit]);
                } else {
                    eq.emit_eq(e, lo, c_bit);
                    for (j, &q) in tgt.iter().enumerate() {
                        if (v >> j) & 1 == 1 {
                            if c_bit_guarded { e.ccx(en, c_bit, q); } else { e.cx(c_bit, q); }
                        }
                    }
                    eq.emit_eq(e, lo, c_bit);
                }
            }
            eq.finish(e);
            e.mcx_dirty(&cc, outer_bit, &dpool);
        }
        for i in 0..b_out {
            if (cur_mask >> i) & 1 == 1 { e.x(addr_out[i]); }
        }
        return;
    }
    // 3. Zero-clean-prefix Gray-code fallback (with 1-pass `mcx_dirty` when `v.count_ones() == 1`!):
    let mut cur_mask = 0usize; // bit `i` == 1 means `addr[i]` currently X-flipped
    let mut cc = Vec::with_capacity(b + 1);
    cc.push(en);
    cc.extend_from_slice(addr);
    for step in 0..(1usize << b) {
        let idx = step ^ (step >> 1);
        let v = table[idx];
        if v == 0 { continue; }
        let want_mask = (!idx) & ((1usize << b) - 1);
        let diff = cur_mask ^ want_mask;
        for i in 0..b {
            if (diff >> i) & 1 == 1 {
                e.x(addr[i]);
            }
        }
        cur_mask = want_mask;
        if v.count_ones() == 1 {
            let bit = v.trailing_zeros() as usize;
            e.mcx_dirty(&cc, tgt[bit], &dpool);
        } else {
            e.mcx_dirty(&cc, c_bit, &dpool);
            for (j, &q) in tgt.iter().enumerate() {
                if (v >> j) & 1 == 1 {
                    if c_bit_guarded {
                        e.ccx(en, c_bit, q);
                    } else {
                        e.cx(c_bit, q);
                    }
                }
            }
            e.mcx_dirty(&cc, c_bit, &dpool);
        }
    }
    for i in 0..b {
        if (cur_mask >> i) & 1 == 1 {
            e.x(addr[i]);
        }
    }
}

/// Shared compile-time segment coefficient optimizer for Path 3 `QROM-MAC` (`emit_q_hi_into_rem` & `eval_q_hi_hw`).
/// Minimizes worst-case hardware rounding spread `max(exact + lin - quad) - min(exact + lin - quad)` over a tiny
/// neighborhood of Chebyshev `(b_0, c_0)` while preserving every hardware borrow/range invariant (`0` extra gates!).
fn qrom_mac_seg_coeffs(
    p_hi: u128,
    w: usize,
    lo: usize,
    seg_bits: usize,
    c_w: usize,
    is_quad: bool,
    s: usize,
    quad_pairs: &[(usize, usize, usize)],
) -> (u64, u64, u64) {
    let b_lo = lo + 1;
    let h_len = w - b_lo;
    let max_prod = (1u64 << b_lo) - 1;
    let max_rem = (1u64 << w) - 1;
    let hi_msb = 1u64 << (h_len - 1);
    let dx_max = (1usize << lo) - 1;
    let c_max_val = if is_quad { (1u64 << c_w) - 1 } else { 0 };
    let eval_hw_lin = |b_s: u64, dx: usize| -> u64 {
        let mut acc = 0u64;
        for i in 0..lo {
            if (dx >> i) & 1 == 1 {
                acc += (b_s >> (lo - i)) + ((b_s >> (lo - 1 - i)) & 1);
            }
        }
        acc
    };
    let eval_hw_quad = |c_s: u64, dx: usize| -> u64 {
        let mut acc = 0u64;
        for &(i, j, sh) in quad_pairs {
            if ((dx >> i) & 1 == 1) && ((dx >> j) & 1 == 1) {
                acc += (c_s >> sh) + if sh >= 1 { (c_s >> (sh - 1)) & 1 } else { 0 };
            }
        }
        acc
    };
    const U0: f64 = 0.06698729810778067;
    const U1: f64 = 0.5;
    const U2: f64 = 0.9330127018922193;
    let x0 = ((1u128 << seg_bits) + s as u128) << lo;
    let (mut b0, c0): (u64, u64) = if is_quad {
        let l_f = (1u64 << lo) as f64;
        let x0_f = x0 as f64;
        let p_f = p_hi as f64;
        let y0 = p_f / (x0_f + U0 * l_f);
        let y1 = p_f / (x0_f + U1 * l_f);
        let y2 = p_f / (x0_f + U2 * l_f);
        let d01 = (y1 - y0) / (U1 - U0);
        let d12 = (y2 - y1) / (U2 - U1);
        let c_f = (d12 - d01) / (U2 - U0);
        let b_f = -(d01 - c_f * (U0 + U1));
        ((b_f.round().max(0.0) as u64).min(max_prod), (c_f.round().max(0.0) as u64).min(c_max_val))
    } else {
        let xm = (x0 as f64) + ((1u64 << (lo - 1)) as f64);
        let slope = (p_hi as f64) / (xm * xm);
        (((slope * ((1u64 << lo) as f64)).round() as u64).min(max_prod), 0)
    };
    while b0 > 0 && eval_hw_lin(b0, dx_max) > max_prod {
        b0 -= 1;
    }
    static CACHE: std::sync::OnceLock<
        std::sync::Mutex<std::collections::HashMap<(u128, usize, bool, usize), (u64, u64, u64)>>,
    > = std::sync::OnceLock::new();
    let cache = CACHE.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
    let key = (p_hi, w, is_quad, s);
    if let Some(&hit) = cache.lock().unwrap().get(&key) {
        return hit;
    }
    let exacts: Vec<u64> = (0..=dx_max).map(|dx| (p_hi / (x0 + dx as u128)) as u64).collect();
    let (b_lo_rng, b_hi_rng, c_lo_rng, c_hi_rng) = if lo <= 10 {
        (
            b0.saturating_sub(4),
            (b0 + 4).min(max_prod),
            if is_quad { c0.saturating_sub(2) } else { 0 },
            if is_quad { (c0 + 2).min(c_max_val) } else { 0 },
        )
    } else {
        (b0, b0, c0, c0)
    };
    let mut best: Option<(u64, u64, u64, u64)> = None;
    for b_cand in b_lo_rng..=b_hi_rng {
        if eval_hw_lin(b_cand, dx_max) > max_prod { continue; }
        let lins: Vec<u64> = (0..=dx_max).map(|dx| eval_hw_lin(b_cand, dx)).collect();
        for c_cand in c_lo_rng..=c_hi_rng {
            let mut ok = true;
            let mut mn = u64::MAX;
            let mut mx = 0u64;
            let mut max_net = 0u64;
            for dx in 0..=dx_max {
                let lin = lins[dx];
                let quad = if is_quad { eval_hw_quad(c_cand, dx) } else { 0 };
                if lin < quad { ok = false; break; }
                let net = lin - quad;
                if net > max_prod { ok = false; break; }
                if net > max_net { max_net = net; }
                let cand = exacts[dx].saturating_add(net);
                if cand < mn { mn = cand; }
                if cand > mx { mx = cand; }
            }
            if !ok { continue; }
            let a_s = mx.min(max_rem);
            let a_lo = a_s & max_prod;
            let a_hi = a_s >> b_lo;
            if a_hi < hi_msb || (a_hi == hi_msb && a_lo < max_net) { continue; }
            let spread = mx - mn;
            if best.map_or(true, |b| spread < b.0) {
                best = Some((spread, a_s, b_cand, c_cand));
            }
        }
    }
    let (_, a_s, b_s, c_s) = best.expect("qrom_mac_seg_coeffs: no valid (b,c)");
    let res = (a_s, b_s, c_s);
    cache.lock().unwrap().insert(key, res);
    res
}

/// Exact hardware replica of `emit_q_hi_into_rem` (`Q_hi(r_hi)` for Path 1/2 exact restoring vs Path 3 linear/Chebyshev quadratic).
/// Used by `domain_audit` to test the exact shipped hardware `Q_hi` across all 131,072 real secp256k1 adds.
pub fn eval_q_hi_hw(p_hi: u128, w: usize, r_lo_val: u64, can_restoring: bool) -> u64 {
    let var_bits = w - 1;
    let r_full = (1u128 << var_bits) | (r_lo_val as u128);
    if var_bits <= 8 || can_restoring || w < 10 {
        return (p_hi / r_full) as u64;
    }
    let is_quad = w >= 15;
    let lo = if is_quad { (2 * w - 5) / 3 } else { w / 2 };
    let seg_bits = var_bits - lo;
    let b_lo = lo + 1;
    let chunk = w - 1 - b_lo;
    let dx_max = (1usize << lo) - 1;
    let s = (r_lo_val >> lo) as usize;
    let dx_q = (r_lo_val & (dx_max as u64)) as usize;
    let c_w: usize = if is_quad {
        let denom = (1u128 << (w - 1)) as f64;
        let c_max_est = ((p_hi as f64) * ((1u64 << (2 * lo)) as f64) / (denom * denom * denom)).ceil() as u64 + 2;
        ((64 - c_max_est.leading_zeros()) as usize).clamp(1, chunk)
    } else {
        0
    };
    let mut quad_pairs: Vec<(usize, usize, usize)> = Vec::new();
    if is_quad {
        for i in 0..lo {
            for j in i..lo {
                let sh = 2 * lo - i - j - usize::from(i != j);
                if sh <= c_w {
                    quad_pairs.push((i, j, sh));
                }
            }
        }
    }
    let (a_s, b_s, c_s) = qrom_mac_seg_coeffs(p_hi, w, lo, seg_bits, c_w, is_quad, s, &quad_pairs);
    let mut lin_q = 0u64;
    for i in 0..lo {
        if (dx_q >> i) & 1 == 1 {
            lin_q += (b_s >> (lo - i)) + ((b_s >> (lo - 1 - i)) & 1);
        }
    }
    let mut quad_q = 0u64;
    if is_quad {
        for &(i, j, sh) in &quad_pairs {
            if ((dx_q >> i) & 1 == 1) && ((dx_q >> j) & 1 == 1) {
                quad_q += (c_s >> sh) + if sh >= 1 { (c_s >> (sh - 1)) & 1 } else { 0 };
            }
        }
    }
    a_s - lin_q + quad_q
}

// A rounded coefficient row contributes (word >> sh) + word[sh-1].
// Use the rounding digit as the incoming carry and restore it with
// the source. The peak carry drives only one high-word increment.
// Split the algebraic normal form into low monomials and high
// products. For each high product, row reduction over F2 leaves one
// nonlinear write per independent coefficient word.
fn rank_table(e:&mut Emit,a:&[u16],dst:&[u16],tab:&[u64],scratch:&[u16],r:usize) {
    let l=1usize<<r;
    let mut basis=vec![0;l];
    let mut used=0;
    let mut prep=Vec::new();
    for m in 1..l {
        let b=m.trailing_zeros() as usize;
        let sub=m&(m-1);
        basis[m]=if sub==0 {a[b]} else {
            let t=scratch[used];used+=1;
            prep.push((a[b],basis[sub],t));t
        };
    }
    for &(x,y,z) in &prep {e.ccx(x,y,z);}
    let mask=u64::MAX>>(64-dst.len());
    let mut f:Vec<u64>=tab.iter().map(|x|x&mask).collect();
    for i in 0..a.len() {
        for j in 0..f.len() { if j>>i&1!=0 {f[j]^=f[j^(1<<i)];} }
    }
    let read=|e:&mut Emit,val:u64,q:Option<u16>|{
        for (i,&t) in dst.iter().enumerate() {
            if val>>i&1!=0 {if let Some(v)=q {e.cx(v,t);} else {e.x(t);}}
        }
    };
    read(e,f[0],None);
    for j in 1..l {read(e,f[j],Some(basis[j]));}
    fn dfs(e:&mut Emit,a:&[u16],dst:&[u16],f:&[u64],basis:&[u16],
           scratch:&[u16],p:Option<u16>,off:usize) {
        let l=basis.len();
        let mut last=None;
        for (j,&q) in a.iter().enumerate() {
            let base=off+(l<<j);
            if f[base..base+(l<<j)].iter().all(|&x|x==0){continue;}
            let (prod,tmp)=if let Some(v)=p {
                next_product(e,v,scratch[0],&mut last,q);
                (scratch[0],&scratch[1..])
            }else{(q,scratch)};
            for (i,&t) in dst.iter().enumerate(){
                if f[base]>>i&1!=0 {e.cx(prod,t);}
            }
            let mut words=[0u64;64];
            let mut mix=[0u64;64];
            for m in 1..l {
                let mut w=f[base+m];
                while w!=0 {
                    let t=w.trailing_zeros() as usize;
                    mix[t]^=1u64<<m;
                    if words[t]==0 {words[t]=w;break;}
                    w^=words[t];
                }
            }
            for i in 0..dst.len(){
                if words[i]==0 {continue;}
                let pivot=basis[mix[i].trailing_zeros() as usize];
                let linear=|s:&mut Emit|{
                    for m in 1..l {if mix[i]>>m&1!=0 && basis[m]!=pivot {s.cx(basis[m],pivot);}}
                };
                linear(e);
                xor_product_word(e,prod,pivot,dst,words[i]);
                linear(e);
            }
            dfs(e,&a[..j],dst,f,basis,tmp,Some(prod),base);
        }
        if let Some(x)=last {e.ccx(p.unwrap(),x,scratch[0]);}
    }
    dfs(e,&a[r..],dst,&f,&basis,&scratch[used..],None,0);
    for &(x,y,z) in prep.iter().rev() {e.ccx(x,y,z);}
}

fn latent_table(e:&mut Emit,en:u16,a:&[u16],dst:&[u16],tab:&[u64],
                scratch:&[u16],pool:&[u16]) {
    // Only the enabled result escapes. All candidates implement the
    // same XOR there. The enclosing inverse reuses the same schedule.
    let cost=|v:&Vec<Row>|(v.iter().filter(|r|r[0]==OP_CCX).count(),v.len());
    let mut best=e.capture(|s|xor_anf_clean(s,en,a,dst,tab,scratch,scratch.len(),pool));
    if a.len()>=5 {
        let alt=e.capture(|s|xor_anf_bank(s,Some(en),a,dst,tab,pool,scratch));
        if cost(&alt)<cost(&best) {best=alt;}
    }
    if a.len()<=9 {
        let alt=e.capture(|e| {
            // The constant and linear terms can use X and CX directly.
            if a.len()<3 || a.len()>12 {
                xor_anf_clean(e,en,a,dst,tab,scratch,scratch.len(),pool);
                return;
            }
            for (j,&q) in dst.iter().enumerate() {
                if tab[0]>>j&1!=0 {e.x(q);}
            }
            for i in 0..a.len() {
                let h=1<<i;
                let diff:Vec<_>=(0..h).map(|j|tab[j]^tab[h+j]).collect();
                xor_anf_clean(e,a[i],&a[..i],dst,&diff,scratch,scratch.len(),pool);
            }
        });
        if cost(&alt)<cost(&best) {best=alt;}
    }
    if a.len()>=4 && !dst.is_empty() && dst.len()<=64 {
        for r in (2..=5.min(a.len()-1)).rev() {
            let h=a.len()-r;
            let bank=(1usize<<r)-1-r;
            if bank+h-1>scratch.len() {continue;}
            let alt=e.capture(|s|rank_table(s,a,dst,tab,scratch,r));
            if cost(&alt)<cost(&best) {best=alt;}
        }
    }
    // Between this lookup and its inverse, the passenger bank
    // may be read only as arbitrary, restored dirty workspace.
    let n=a.len();
    let b=dst.len();
    if (4..=12).contains(&n) && (1..=64).contains(&b) {
        for r in 1..n {
            let size=1usize<<r;
            let len=size*b;
            if len-b+n>pool.len() || 2*(len-b)>=cost(&best).0 {break;}
            let h=n-r;
            if (1usize<<h).saturating_sub(h+1)+2*(len-b)>=cost(&best).0 {continue;}
            let alt=e.capture(|s|{
                let bank=[dst,&pool[..len-b]].concat();
                // Route the selected word to the output. The other
                // slots also get translated, independently of the data.
                let route=|s:&mut Emit|{
                    for j in (0..r).rev(){
                        for k in 0..b<<j {
                            s.cswap(&[a[h+j]],bank[k],bank[k+(b<<j)],&[]);
                        }
                    }
                };
                s.reverse(route);
                let mut anf=tab.to_vec();
                for i in 0..h {
                    for m in 0..anf.len(){if m>>i&1!=0 {anf[m]^=anf[m^(1<<i)];}}
                }
                let mut masks=Vec::new();
                for m in 0..1<<h {
                    let mut w=Vec::new();
                    for j in 0..size {
                        let u=anf[m+(j<<h)];
                        for k in 0..b {if u>>k&1!=0 {w.push(bank[j*b+k]);}}
                    }
                    masks.push(w);
                }
                fn expand(s:&mut Emit,a:&[u16],v:&[Vec<u16>],m:usize,p:u16,tmp:&[u16],loan:&[u16]) {
                    if tmp.is_empty() && a.len()>1 {
                        // Only echo subtrees below the last clean product.
                        for _ in 0..2 {
                            expand(s,a,v,m,loan[0],&loan[1..],&[]);
                            s.cx(p,loan[0]);
                        }
                        return;
                    }
                    for &q in &v[m] {s.cx(p,q);}
                    if a.is_empty(){return;}
                    let mut last=None;
                    for (j,&x) in a.iter().enumerate(){
                        let u=m+(1<<j);
                        if j==0 {
                            if let Some((&t,rest))=v[u].split_first(){
                                for &q in rest {s.cx(t,q);}
                                s.ccx(p,x,t);
                                for &q in rest {s.cx(t,q);}
                            }
                        }else{
                            next_product(s,p,tmp[0],&mut last,x);
                            expand(s,&a[..j],v,u,tmp[0],&tmp[1..],loan);
                        }
                    }
                    if let Some(x)=last{s.ccx(p,x,tmp[0]);}
                }
                s.xs(&masks[0]);
                for j in 0..h {
                    expand(s,&a[..j],&masks,1<<j,a[j],scratch,&pool[len-b..]);
                }
                route(s);
            });
            if cost(&alt)<cost(&best){best=alt;}
        }
    }
    e.play(&best);
}

fn rounded_row(e: &mut Emit, ctrl: &[u16], word: &[u16], sh: usize,
               dst: &[u16], pool: &[u16], sub: bool) {
    rounded_inner(e,ctrl,word,sh,dst,pool,sub,&[]);
}

// Signed evaluation of a row-rounded linear coefficient. The low
// skip positions of the coefficient are implicit zeros. The active
// lane lends en=1 as the odd bit of a common arbitrary extension.
fn linear_terms(e:&mut Emit,en:u16,word:&[u16],skip:usize,x:&[u16],dst:&[u16],pool:&[u16]){
    let n=dst.len();
    let l=x.len();
    assert_eq!(word.len()+skip,l+1);
    let pad=[&[en][..],&pool[..n-1]].concat();
    let adc=|s:&mut Emit,a:&[u16],b:&[u16],digit:Option<u16>,row:Option<(u16,usize)>| {
        let k=b.len();
        let inject=|t:&mut Emit| {
            if let Some((q,j))=row {
                if j>=skip {t.ccx(q,word[j-skip],a[0]);}
                if j>skip {t.x(q);t.ccx(q,word[j-skip-1],a[0]);t.x(q);}
            } else if let Some(q)=digit {t.cx(q,a[0]);}
        };
        for i in 0..k {s.cx(a[i],b[i]);}
        for i in (1..k).rev(){s.cx(a[i-1],a[i]);}
        inject(s);
        for i in 1..k-1 {s.ccx(a[i-1],b[i-1],a[i]);}
        s.cx(a[k-1],b[k-1]);
        s.ccx(a[k-2],b[k-2],b[k-1]);
        for i in (1..k-1).rev(){
            s.cx(a[i],b[i]);
            s.ccx(a[i-1],b[i-1],a[i]);
        }
        s.cx(a[0],b[0]);
        inject(s);
        for i in 1..k {s.cx(a[i-1],a[i]);}
        for i in 0..k {s.cx(a[i],b[i]);}
    };
    // At shift j use H=floor(B/2^(j+1)). Add H+B[j] or
    // -H-B[j-1]. The padding contributes -P*2^i either way.
    for (i,&q) in x.iter().enumerate(){
        let j=l-i;
        let off=skip.saturating_sub(j+1);
        let src=[&word[(j+1).saturating_sub(skip)..],&pad[..n-i]].concat();
        for &a in &pad[1..n-i] {e.cx(q,a);}
        e.x(q);
        for &b in &dst[off..] {e.cx(q,b);}
        e.x(q);
        adc(e,&src,&dst[off..],None,Some((q,j)));
        e.x(q);
        for &b in &dst[off..] {e.cx(q,b);}
        e.x(q);
        for &a in &pad[1..n-i] {e.cx(q,a);}
    }
    // Sum of the omitted terms is floor(B/2)+B[0]-B[l].
    let off=skip.saturating_sub(1);
    let src=[&word[usize::from(skip==0)..],&pad[..n-l]].concat();
    adc(e,&src,&dst[off..],(skip==0).then_some(word[0]),None);
    e.reverse(|s|adc(s,&pad,dst,word.last().copied(),None));
}

fn choose_terms(e:&mut Emit,en:Option<u16>,word:&[u16],skip:usize,x:&[u16],dst:&[u16],pool:&[u16],
                old:impl FnOnce(&mut Emit)){
    if let Some(g)=en.filter(|_|x.len()>=3 && pool.len()>=dst.len()) {
        let a=e.capture(old);
        let b=e.capture(|s|s.reverse(|t|linear_terms(t,g,word,skip,x,dst,pool)));
        let cost=|v:&[Row]|v.iter().filter(|r|r[0]==OP_CCX).count();
        e.play(if cost(&b)<cost(&a){&b}else{&a});
    } else {old(e);}
}

// Used inside a compute / enabled read / inverse. The spare pool
// need only be clear on the enabled sector.
#[allow(clippy::too_many_arguments)]
fn rounded_inner(e: &mut Emit, ctrl: &[u16], word: &[u16], sh: usize,
               dst: &[u16], pool: &[u16], sub: bool, spare: &[u16]) {
    debug_assert!(sh > 0 && sh <= word.len() && !ctrl.is_empty());
    let a = &word[sh..];
    let n = a.len();
    let prev = |i: usize| word[sh+i-1];
    let (b, hi) = dst.split_at(n);
    let add = |s: &mut Emit| {
        for i in 0..n {
            s.cx(a[i], b[i]);
            s.cx(a[i], prev(i));
            s.ccx(b[i], prev(i), a[i]);
        }
        let cc = [ctrl, &[prev(n)]].concat();
        if spare.is_empty() { s.cinc_dirty(&cc,hi,pool); }
        else { s.cinc_hybrid(&cc,hi,spare,pool); }
        if n == 0 { return; }
        let loan = ctrl.len() > 1 && pool.len() >= ctrl.len()-1;
        if loan {
            for i in 0..n {
                s.ccx(pool[0], prev(i), b[i]);
                s.cx(pool[0], b[i]);
            }
            s.toggle_dirty_ctrl(ctrl, pool[0], &pool[1..]);
        }
        for i in (0..n).rev() {
            s.ccx(b[i], prev(i), a[i]);
            if loan {
                s.ccx(pool[0], prev(i), b[i]);
            } else {
                s.mcx_dirty(&[ctrl, &[prev(i)]].concat(), b[i], pool);
            }
            s.cx(a[i], prev(i));
            s.cx(a[i], b[i]);
        }
        if loan {
            s.toggle_dirty_ctrl(ctrl, pool[0], &pool[1..]);
            for &q in b { s.cx(pool[0], q); }
        }
    };
    if sub { e.reverse(add); } else { add(e); }
}

/// Internal workspace for a compute, enabled read and inverse.
/// Inactive temporary values are unspecified until the inverse.
/// Zero-`R_div` exact/piecewise-quadratic `Q_hi(r_hi)` XOR/ADD into `rem` (`w` bits):
/// Computes `Q_hi = P_hi // r_hi` where `r_hi = 2^{lr - 1} + r_lo`, `P_hi = p.p_shr_u128(sr + st + sh_q)`.
/// - Use exact QROM for up to eight address bits (nine with restoring space).
/// - Otherwise use restoring division if at least lr clean bits are available,
///   or a segmented polynomial MAC with the same rounded coefficients.
fn emit_q_hi_into_rem(
    e: &mut Emit,
    p: &WalkParams,
    en: u16,
    r_lo: &[u16],
    rem: &[u16],
    p_hi: u128,
    c_bit: u16,
    c_bit_guarded: bool,
    extra_clean: &[u16],
    dirty: &[u16],
    inv: bool,
) {
    load_reciprocal(e,p,en,r_lo,rem,p_hi,c_bit,c_bit_guarded,extra_clean,dirty,inv,&[]);
}

// Extra temporary wires affect the schedule only. The original extra_clean
// length still decides whether to use the exact or polynomial reciprocal.
#[allow(clippy::too_many_arguments)]
fn load_reciprocal(
    e: &mut Emit,
    p: &WalkParams,
    en: u16,
    r_lo: &[u16],
    rem: &[u16],
    p_hi: u128,
    c_bit: u16,
    c_bit_guarded: bool,
    extra_clean: &[u16],
    dirty: &[u16],
    inv: bool,
    loans: &[u16],
) {
    let spare=[&[c_bit][..],extra_clean,loans].concat();
    let var_bits = r_lo.len();
    let lr = var_bits + 1;
    let w = rem.len();
    let base_r = 1u128 << var_bits;

    // With a full temporary remainder and a prefix of ones,
    // synthesize the same exact reciprocal with signed trials.
    if lr==w && w>=5 && w<64 && extra_clean.len()>=w && (2*w-3..=2*w-1).any(|n|p_hi==(1u128<<n)-1) {
        let count=(p_hi+1).trailing_zeros() as usize+1-w;
        let z=&extra_clean[..w];
        e.xs(z);
        let trial=|u: &mut Emit| signed_digits(u,en,&[z,&[c_bit]].concat(),&[r_lo,&[en]].concat(),
                      &rem[..count],None,None,None,dirty);
        if inv { e.reverse(trial); } else { trial(e); }
        e.xs(z);
        return;
    }

    // Path 1: Small exact QROM (`var_bits <= 9` when `can_restoring`, `<= 8` when `!can_restoring` -> <= 256/512 entries!)
    // Path 2 (`can_restoring`): exact restoring division (`O(w^2)` CCX, needs only `extra_clean.len() >= lr`, works guarded too!).
    // Path 3 (`!can_restoring`, `var_bits >= 9`, `w >= 10`): `lo = w / 2` chunked `QROM-MAC` (`seg_bits = (w - 2) / 2`!).
    let can_restoring = extra_clean.len() >= lr;
    if var_bits <= 8 || (var_bits <= 9 && can_restoring) {
        let mut table = vec![0u64; 1usize << var_bits];
        for x in 0..(1usize << var_bits) {
            let q = p_hi / (base_r + x as u128);
            debug_assert!(q < (1u128 << w), "Q_hi {} >= 2^{}", q, w);
            table[x] = q as u64;
        }
        let pool=make_dirty(dirty,&[],&[&[en],r_lo,rem,&spare]);
        latent_table(e,en,r_lo,rem,&table,&spare,&pool);
        return;
    }

    // Path 2: Exact restoring division of compile-time constant `p_hi` by `r_hi = 2^{lr-1} + r_lo`
    // using `r_div` (`lr` bits) from `extra_clean` (`err = 0`, `O(w * lr)` CCX, ZERO extra clean bits beyond `lr`!)
    if can_restoring {
        let r_div = &extra_clean[..lr];
        let dpool = make_dirty(dirty, &extra_clean[lr..], &[&[en, c_bit], r_lo, rem, r_div]);
        let fwd = |e: &mut Emit| {
            let init_rem = (p_hi >> w) as u64;
            for j in 0..lr {
                if (init_rem >> j) & 1 == 1 {
                    e.cx(en, r_div[j]);
                }
            }
            for s in (0..w).rev() {
                e.cswap(&[en], r_div[lr - 1], c_bit, &dpool);
                e.crot_left(&[en], r_div, 1, &dpool);
                if ((p_hi >> s) & 1) == 1 {
                    e.cx(en, r_div[0]);
                }
                let mut win = Vec::with_capacity(lr + 1);
                win.extend_from_slice(r_div);
                win.push(c_bit);
                e.cge_norm_div(&[en], &win, r_lo, rem[s], &dpool);
                e.csub_norm_div(&[en, rem[s]], r_lo, &win, &dpool);
            }
            // Uncompute `r_div` via `r_div <- (r_div + Q_hi * r_hi - p_hi) mod 2^{lr}` (`== 0` ALWAYS!):
            e.ccx(en, rem[0], r_div[lr - 1]);
            for i in 0..w.min(lr) {
                let dst = &r_div[i..lr];
                let use_r = var_bits.min(dst.len());
                if use_r == 0 { continue; }
                e.ccx(en, rem[i], c_bit);
                if use_r == dst.len() {
                    if c_bit_guarded {
                        e.cadd_mod(&[en, c_bit], &r_lo[..use_r], dst, &dpool);
                    } else {
                        e.cadd_mod(&[c_bit], &r_lo[..use_r], dst, &dpool);
                    }
                } else {
                    debug_assert_eq!(use_r + 1, dst.len());
                    if c_bit_guarded {
                        e.cadd_cout(&[en, c_bit], &r_lo[..use_r], &dst[..use_r], dst[use_r], &dpool);
                    } else {
                        e.cadd_cout(&[c_bit], &r_lo[..use_r], &dst[..use_r], dst[use_r], &dpool);
                    }
                }
                e.ccx(en, rem[i], c_bit);
            }
            let p_mod = (p_hi & ((1u128 << lr) - 1)) as u64;
            e.csub_const_u64(&[en], r_div, p_mod, &dpool);
        };
        if !inv {
            fwd(e);
        } else {
            e.reverse(fwd);
        }
        return;
    }

    // Path 3: Tight tail (`!can_restoring`, `var_bits >= 9`, `w >= 10`): zero-`R_div` direct-`A_lo` `QROM-MAC`!
    // - For `w = 10..=14` (or `var_bits != w - 1`): linear `lo = w / 2` (`n_seg = 16..64`), direct Step-0 `A_lo` load!
    // - For `w >= 15 && var_bits == w - 1`: Chebyshev quadratic `lo = (2 * w - 5) / 3` (`n_seg = 64..512`, `2x–4x` smaller!),
    //   direct Step-0 `A_lo` load (`100%` full `EqPrefix` even with `extra_clean = []`!), 2-chunk `B * dx` sub, 1-chunk `C * dx^2` add!
    let is_quad = w >= 15 && var_bits == w - 1;
    let lo = if is_quad { (2 * w - 5) / 3 } else { w / 2 };
    let seg_bits = var_bits - lo;
    let b_lo = lo + 1;
    let chunk = w - 1 - b_lo;
    let tail = b_lo - chunk;
    let h_len = w - b_lo;
    assert!(chunk >= tail && tail >= 1 && seg_bits >= 1 && h_len == chunk + 1,
        "QROM-MAC invalid split: w={} lo={} seg={} b_lo={} chunk={} tail={} quad={}",
        w, lo, seg_bits, b_lo, chunk, tail, is_quad);
    let r_top = &r_lo[lo..var_bits];     // `seg_bits` bits
    let r_dx = &r_lo[..lo];              // `lo` bits
    let rem_lo = &rem[..b_lo];           // `b_lo` bits
    let rem_tmp = &rem[b_lo..w - 1];     // `chunk` bits (`== rem_hi_lo`)
    let rem_hi_lo = rem_tmp;
    let rem_top = rem[w - 1];            // `borrow` during Step 1..5, then MSB `1` of `Q_hi`!
    let n_seg = 1usize << seg_bits;

    let c_w: usize = if is_quad {
        let denom = (1u128 << (w - 1)) as f64;
        let c_max_est = ((p_hi as f64) * ((1u64 << (2 * lo)) as f64) / (denom * denom * denom)).ceil() as u64 + 2;
        let bits = (64 - c_max_est.leading_zeros()) as usize;
        bits.clamp(1, chunk)
    } else {
        0
    };
    let mut quad_pairs: Vec<(usize, usize, usize)> = Vec::new();
    if is_quad {
        for i in 0..lo {
            for j in i..lo {
                let sh = 2 * lo - i - j - usize::from(i != j);
                if sh <= c_w {
                    quad_pairs.push((i, j, sh));
                }
            }
        }
    }

    let tail_mask = (1u64 << tail) - 1;
    let mut tbl_b_hi = vec![0u64; n_seg];
    let mut tbl_b_lo = vec![0u64; n_seg];
    let mut tbl_c = if is_quad { vec![0u64; n_seg] } else { Vec::new() };
    let mut tbl_alo = vec![0u64; n_seg];
    let mut tbl_ahi_lo = vec![0u64; n_seg];
    let mut tbl_ahi_lsb = vec![0u64; n_seg];
    let max_prod = (1u64 << b_lo) - 1;
    let hi_msb = 1u64 << (h_len - 1);
    for s in 0..n_seg {
        let (a_s, b_s, c_s) = qrom_mac_seg_coeffs(p_hi, w, lo, seg_bits, c_w, is_quad, s, &quad_pairs);
        let a_lo = a_s & max_prod;
        let a_hi = a_s >> b_lo;
        tbl_b_hi[s] = b_s >> tail;
        tbl_b_lo[s] = b_s & tail_mask;
        if is_quad { tbl_c[s] = c_s; }
        tbl_alo[s] = a_lo;
        tbl_ahi_lo[s] = a_hi - hi_msb;
        tbl_ahi_lsb[s] = a_hi & 1;
    }

    let dpool = make_dirty(dirty, &[], &[&[en, c_bit], r_lo, rem, extra_clean,loans]);
    // Other than the initial load these are XOR transitions between
    // live coefficients. No target digit is assumed to be scratch.
    let load = |s: &mut Emit, dst: &[u16], table: &[u64]| {
        latent_table(s,en,r_top,dst,table,&spare,&dpool);
    };
    let change = |s: &mut Emit, old: &[u64], next: &[u64]| {
        let delta: Vec<_> = old.iter().zip(next).map(|(a,b)| a ^ b).collect();
        load(s, rem_tmp, &delta);
    };
    let mut rem_lo_top = Vec::with_capacity(b_lo + 1);
    rem_lo_top.extend_from_slice(rem_lo);
    rem_lo_top.push(rem_top);

    // Off-sector work is unobserved and undone by the paired
    // inverse. Avoid a redundant control on each coefficient term.
    let fwd_qrom_mac = |e: &mut Emit| {
        if spare.len()>=tail+2 && 2*b_lo<=64 {
            let (low,free)=spare.split_at(tail);
            let b=[low,rem_tmp].concat();
            let word=[rem_lo,&b].concat();
            // Evaluate the bounded quadratic term in the still-zero low
            // digits. Load the missing constant slice over C before B.
            let bound=tbl_c.iter().map(|&c|quad_pairs.iter().map(|&(_,_,sh)|
                (c >> sh)+((c >> (sh-1))&1)).sum::<u64>()).max().unwrap_or(0);
            let len=(64-bound.leading_zeros() as usize).max(c_w);
            let early=is_quad && len<=b.len();
            if early {
                let first:Vec<_>=(0..n_seg).map(|j|(tbl_alo[j]>>len)|(tbl_c[j]<<(b_lo-len))).collect();
                latent_table(e,en,r_top,&word[len..],&first,&[free,&rem[..len],&[rem_top]].concat(),&dpool);
                for &(i,j,sh) in &quad_pairs {
                    rounded_inner(e,&[r_dx[i],r_dx[j]][..1+usize::from(i!=j)],&b[..c_w],sh,&rem_lo[..len],&dpool,false,
                                  &[free,&[rem_top],&b[c_w..]].concat());
                }
                let mask=(1u64<<len)-1;
                let low:Vec<_>=(0..n_seg).map(|j|(tbl_alo[j]&mask)^tbl_c[j]).collect();
                latent_table(e,en,r_top,&b[..len],&low,&[free,&b[len..],&[rem_top]].concat(),&dpool);
                e.add_cout(&b,&rem_lo_top[..b_lo],rem_top);
                let next:Vec<_>=(0..n_seg).map(|j|(tbl_alo[j]&mask)^tbl_b_lo[j]^(tbl_b_hi[j]<<tail)).collect();
                latent_table(e,en,r_top,&b,&next,free,&dpool);
            }else{
                let first:Vec<_>=(0..n_seg).map(|j|tbl_alo[j]|tbl_b_lo[j]<<b_lo|tbl_b_hi[j]<<(b_lo+tail)).collect();
                latent_table(e,en,r_top,&word,&first,free,&dpool);
            }
            choose_terms(e,Some(en),&b,0,r_dx,&rem_lo_top,&dpool,|e|{
                for i in 0..lo {
                    rounded_inner(e,&[r_dx[i]],&b,lo-i,&rem_lo_top,&dpool,true,free);
                }
            });
            let delta:Vec<_>=(0..n_seg).map(|j| {
                (tbl_b_lo[j]|tbl_b_hi[j]<<tail)^if is_quad && !early {tbl_c[j]} else {tbl_ahi_lo[j]}
            }).collect();
            latent_table(e,en,r_top,&b,&delta,free,&dpool);
            if is_quad && !early {
                for &(i,j,sh) in &quad_pairs {
                    rounded_inner(e,&[r_dx[i],r_dx[j]][..1+usize::from(i!=j)],&b[..c_w],sh,&rem_lo_top,&dpool,false,free);
                }
                let delta:Vec<_>=(0..n_seg).map(|j|tbl_c[j]^tbl_ahi_lo[j]).collect();
                latent_table(e,en,r_top,&b[..chunk],&delta,&[free,&b[chunk..]].concat(),&dpool);
            }
            e.cdec_dirty(&[rem_top],&b[..chunk],&dpool);
            e.cx(b[0],rem_top);
            latent_table(e,en,r_top,&[rem_top],&tbl_ahi_lsb,&[free,&b[chunk..]].concat(),&dpool);
            e.x(rem_top);
            for j in (0..chunk).rev() { e.cswap(&[],b[j],b[j+tail],&[]); }
            return;
        }
        // Load both disjoint fields in one address traversal.
        let joint: Vec<_> = tbl_alo.iter().zip(&tbl_b_hi)
            .map(|(a,b)| a | (b << b_lo)).collect();
        let mut early=false;
        if is_quad && w<=32 {
            let bound=tbl_c.iter().map(|&c|quad_pairs.iter().map(|&(_,_,sh)|
                (c >> sh)+((c >> (sh-1))&1)).sum::<u64>()).max().unwrap();
            let len=(64-bound.leading_zeros() as usize).max(c_w);
            if len<=chunk && c_w<=chunk {
                early=true;
                let first:Vec<_>=(0..n_seg).map(|j|(tbl_alo[j]>>len)|(tbl_c[j]<<(b_lo-len))).collect();
                latent_table(e,en,r_top,&rem[len..w-1],&first,&[&spare[..],&rem[..len],&[rem_top]].concat(),&dpool);
                for &(i,j,sh) in &quad_pairs {
                    rounded_inner(e,&[r_dx[i],r_dx[j]][..1+usize::from(i!=j)],&rem_tmp[..c_w],sh,&rem_lo[..len],&dpool,false,
                                  &[&spare[..],&[rem_top],&rem_tmp[c_w..]].concat());
                }
                let mask=(1u64<<len)-1;
                let low:Vec<_>=tbl_alo.iter().map(|&x|x&mask).collect();
                change(e,&tbl_c,&low);
                cadd_asym_dirty_mc(e,&[],&rem_tmp[..len],&rem_lo_top,&dpool);
                change(e,&low,&tbl_b_hi);
            } else {load(e, &rem[..w-1], &joint);}
        }else{load(e, &rem[..w-1], &joint);}

        choose_terms(e,Some(en),rem_tmp,tail,r_dx,&rem_lo_top,&dpool,|e|{
            for i in 0..lo {
                let sh = lo - i;
                if sh > tail {
                    rounded_inner(e, &[r_dx[i]], rem_tmp, sh-tail, &rem_lo_top, &dpool, true,&spare);
                } else {
                    let shift_l = tail - sh;
                    let dst = &rem_lo_top[shift_l..b_lo + 1];
                    e.csub_asym_hybrid(&[r_dx[i]],rem_tmp,dst,c_bit,extra_clean,&dpool);
                }
            }
        });
        change(e, &tbl_b_hi, &tbl_b_lo);
        let low=|e:&mut Emit| {
            for i in 0..lo {
                let sh = lo - i;
                if sh <= tail {
                    rounded_inner(e, &[r_dx[i]], &rem_tmp[..tail], sh, &rem_lo_top, &dpool, true,&spare);
                }
            }
        };
        if tail<rem_tmp.len() && tail<=lo {
            choose_terms(e,Some(en),&rem_tmp[..=tail],0,&r_dx[lo-tail..],&rem_lo_top,&dpool,low);
        } else {low(e);}
        if is_quad && !early {
            change(e, &tbl_b_lo, &tbl_c);
            for &(i, j, sh) in &quad_pairs {
                let c_ij: Vec<u16> = if i == j { vec![r_dx[i]] } else { vec![r_dx[i], r_dx[j]] };
                rounded_inner(e, &c_ij, &rem_tmp[..c_w], sh, &rem_lo_top, &dpool, false,&spare);
            }
        }

        // Transition from the last live coefficient to A_hi and
        // propagate the borrow before the parity cleanup.
        change(e, if is_quad && !early { &tbl_c } else { &tbl_b_lo }, &tbl_ahi_lo);
        e.cdec_dirty(&[rem_top],rem_hi_lo,&dpool);
        e.cx(rem_hi_lo[0],rem_top);
        load(e,&[rem_top],&tbl_ahi_lsb);
        e.x(rem_top);
    };
    if !inv {
        fwd_qrom_mac(e);
    } else {
        e.reverse(fwd_qrom_mac);
    }
    let _ = p;
}

/// Core exact `q_hat` calculator (`w = d + 4`, `0` `b_sub`, `0` `R_div` when tight):
/// When `en_d == 1`: computes `q_hat` (`d + 2` bits, guaranteed `q_hat in {q_1, q_1 + 1}`, `>= 1`) into `q_reg`!
/// Restores `rem` (`w = d + 4` bits) to `0^w` before returning!
/// When `en_d == 0`: exact IDENTITY on ALL qubits (even if `c_bit` or `q_reg[d + 1]` are leased dirty!).
/// Note: NEVER reads `T_reg[j - 1]` or `r_reg[m - 1]` (treats both MSBs as known `1` when `en_d == 1`)!
fn compute_q_hat_d_exact(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_d: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_reg: &[u16],
    rem: &[u16],
    c_bit: u16,
    c_bit_guarded: bool,
    extra_clean: &[u16],
    dirty: &[u16],
) {
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    assert_eq!(q_reg.len(), d + 2);
    assert_eq!(rem.len(), w);
    let sr = m.saturating_sub(w);
    let st = j.saturating_sub(w);
    let _lr = m - sr;
    let lt = j - st;
    let sh_q = lt.saturating_sub(3);
    let p_hi = p.p_shr_u128(sr + st + sh_q);

    let r_lo = &r_reg[sr..m - 1];       // `lr - 1` bits (MSB `r_reg[m - 1] == 1`)
    let t_lo = &t_big[st..j - 1];       // `lt - 1` bits (MSB `t_big[j - 1] == 1`)
    let t_hi = &t_small[st..j];         // `lt` bits
    let t_top = &t_hi[sh_q..lt];        // `lt - sh_q` bits (`<= 3` bits!)
    let dpool = make_dirty(dirty, extra_clean, &[&[en_d, c_bit], r_lo, t_lo, t_hi, q_reg, rem]);

    // 1. Load `Q_hi` into `rem` (`0^w -> Q_hi`)
    emit_q_hi_into_rem(e, p, en_d, r_lo, rem, p_hi, c_bit, c_bit_guarded, extra_clean, &dpool, false);

    // 2. Subtract `t_top = t_hi >> sh_q` from `rem` (0-ancilla if `t_top.len() <= w` using zero-ancilla sub!):
    let sub_t_top = |e: &mut Emit| {
        if !t_top.is_empty() {
            let ltt = t_top.len();
            if ltt == w {
                e.csub_mod(&[en_d], t_top, rem, &dpool);
            } else {
                // Use `c_bit` (`0` when `en_d == 1`, guarded if `c_bit_guarded`) for `csub_asym`!
                if c_bit_guarded {
                    e.csub_asym_guarded(en_d, &[en_d], t_top, rem, c_bit, &dpool);
                } else {
                    e.csub_asym(&[en_d], t_top, rem, c_bit, &dpool);
                }
            }
        }
    };
    sub_t_top(e);

    if lt==w && !rem.contains(&c_bit) && !q_reg.contains(&c_bit) {
        signed_digits(e,en_d,&[rem,&[c_bit]].concat(),&[t_lo,&[en_d]].concat(),
                      q_reg,None,Some(t_hi),None,&dpool);
        e.reverse(sub_t_top);
        emit_q_hi_into_rem(e,p,en_d,r_lo,rem,p_hi,c_bit,c_bit_guarded,extra_clean,&dpool,true);
        return;
    }
    if lt==1 && w>=5 && extra_clean.len()>=w {
        // Division by one. Only the low quotient field is consumed.
        for (&a,&b) in rem.iter().zip(q_reg) {e.ccx(en_d,a,b);}
        e.reverse(sub_t_top);
        emit_q_hi_into_rem(e,p,en_d,r_lo,rem,p_hi,c_bit,c_bit_guarded,extra_clean,&dpool,true);
        return;
    }
    // Fallback for a truncated divisor. Forward restoring division of `Q_up - t_hi` by `T_hi` (`d + 2` steps: `s = d + 1` down to `0`)!
    //    Sets `q_reg[s]` and reduces `rem` to `rem_final = (Q_up - t_hi) % T_hi`!
    let ab_opt = extra_clean.first().copied();
    let dpool_s = if let Some(ab) = ab_opt {
        make_dirty(dirty, &extra_clean[1..], &[&[en_d, c_bit, ab], r_lo, t_lo, t_hi, q_reg, rem])
    } else {
        dpool.clone()
    };
    let sub_nd = |e: &mut Emit, qbit: u16, win: &[u16]| {
        if let Some(ab) = ab_opt {
            e.ccx(en_d, qbit, ab);
            e.csub_norm_div(&[ab], t_lo, win, &dpool_s);
            e.ccx(en_d, qbit, ab);
        } else {
            e.csub_norm_div(&[en_d, qbit], t_lo, win, &dpool_s);
        }
    };
    let add_nd = |e: &mut Emit, qbit: u16, win: &[u16]| {
        if let Some(ab) = ab_opt {
            e.ccx(en_d, qbit, ab);
            e.cadd_norm_div(&[ab], t_lo, win, &dpool_s);
            e.ccx(en_d, qbit, ab);
        } else {
            e.cadd_norm_div(&[en_d, qbit], t_lo, win, &dpool_s);
        }
    };
    for s in (0..d + 2).rev() {
        if s >= sh_q {
            let off = s - sh_q;
            let hi = (off + lt + 1).min(w);
            let win = &rem[off..hi];
            e.cge_norm_div(&[en_d], win, t_lo, q_reg[s], &dpool_s);
            sub_nd(e, q_reg[s], win);
        } else {
            if lt < w {
                e.crot_left(&[en_d], &rem[..lt + 1], 1, &dpool_s);
                e.x(t_hi[s]);
                e.ccx(en_d, t_hi[s], rem[0]);
                e.x(t_hi[s]);
                let win = &rem[..lt + 1];
                e.cge_norm_div(&[en_d], win, t_lo, q_reg[s], &dpool_s);
                sub_nd(e, q_reg[s], win);
            } else {
                e.cswap(&[en_d], rem[w - 1], c_bit, &dpool_s);
                e.crot_left(&[en_d], rem, 1, &dpool_s);
                e.x(t_hi[s]);
                e.ccx(en_d, t_hi[s], rem[0]);
                e.x(t_hi[s]);
                let mut win = Vec::with_capacity(w + 1);
                win.extend_from_slice(rem);
                win.push(c_bit);
                e.cge_norm_div(&[en_d], &win, t_lo, q_reg[s], &dpool_s);
                sub_nd(e, q_reg[s], &win);
            }
        }
    }

    // 4. Reverse Step 3 WITHOUT touching `q_reg` (`rem_final -> Q_hi - t_top`), add `t_top`, uncompute `Q_hi`!
    for s in 0..d + 2 {
        if s >= sh_q {
            let off = s - sh_q;
            let hi = (off + lt + 1).min(w);
            let win = &rem[off..hi];
            add_nd(e, q_reg[s], win);
        } else if lt < w {
            let win = &rem[..lt + 1];
            add_nd(e, q_reg[s], win);
            e.x(t_hi[s]);
            e.ccx(en_d, t_hi[s], rem[0]);
            e.x(t_hi[s]);
            e.crot_right(&[en_d], &rem[..lt + 1], 1, &dpool_s);
        } else {
            let mut win = Vec::with_capacity(w + 1);
            win.extend_from_slice(rem);
            win.push(c_bit);
            add_nd(e, q_reg[s], &win);
            e.x(t_hi[s]);
            e.ccx(en_d, t_hi[s], rem[0]);
            e.x(t_hi[s]);
            e.crot_right(&[en_d], rem, 1, &dpool_s);
            e.cswap(&[en_d], rem[w - 1], c_bit, &dpool_s);
        }
    }
    e.reverse(sub_t_top);
    emit_q_hi_into_rem(e, p, en_d, r_lo, rem, p_hi, c_bit, c_bit_guarded, extra_clean, &dpool, true);
}

/// Exact `W2` quotient-difference check (`diff ^= en_d & [q_hat == q_1 + 1]`):
/// Given `q_reg` ALREADY holding `q_1` (`d + 2` bits), runs `Q_hi - t_top` shift-and-subtract driven by `q_1`,
/// tests `[rem >= T_hi]` into `out_diff`, and cleanly reverses `rem` back to `0^w`!
/// Uses ONLY `rem` (`w = d + 4` bits) + `c_bit` (`1` bit) — ZERO modification to `q_reg`!
fn check_q_hat_gt_q1_d_exact(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_d: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_reg: &[u16],
    rem: &[u16],
    out_diff: u16,
    c_bit: u16,
    c_bit_guarded: bool,
    extra_clean: &[u16],
    dirty: &[u16],
) {
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    let sr = m.saturating_sub(w);
    let st = j.saturating_sub(w);
    let lt = j - st;
    let sh_q = lt.saturating_sub(3);
    let p_hi = p.p_shr_u128(sr + st + sh_q);

    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1];
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..lt];
    let dpool = make_dirty(dirty, extra_clean, &[&[en_d, c_bit, out_diff], r_lo, t_lo, t_hi, q_reg, rem]);

    // Forward: compute `rem = (Q_up - t_hi) - q_1 * T_hi` (guaranteed in `[0, 2 * T_hi)`)!
    // NOTE: Because `q_1` can be `q_hat - 1`, at step `s = 0` `rem` can be `>= T_hi` (`< 2 * T_hi`),
    // so when `lt == w`, `c_bit` holds bit `w` of `rem` (`< 2^{w + 1}`) at the END of step `s = 0`!
    // Wait: during steps `s > 0`, could `rem` reach `2 * T_hi` if `q_1` differed at bit `s`?
    // YES! Example: `q_hat = 8 (1000)`, `q_1 = 7 (0111)`: at `s = 3`, `q_1[3] = 0`, so `rem >= T_hi`!
    // At `s = 2`, `rem = 2*rem - T_hi >= T_hi`, ..., up to `s = 0` where `rem < 2 * T_hi`!
    // Check bound: at every step `s`, `Q_up - t_hi < (q_hat + 1)*T_hi <= (q_1 + 2)*T_hi`, so the remaining
    // unsubtracted quotient at step `s` is at most `(q_1 mod 2^s) + 1 <= 2^s` ->
    // `rem_after_s < (2^s + 1)/2^s * T_hi <= 2 * T_hi` ALWAYS (and BEFORE step `s` shift: `< 2 * T_hi`,
    // AFTER shift by 1: `< 4 * T_hi`?! WAIT: at `s = 2` if `q_1[3]=0, q_hat[3]=1`, BEFORE shift `rem_3 < 2*T_hi`,
    // AFTER shift `2*rem_3 < 4*T_hi`, AFTER subtracting `q_1[2]=1 * T_hi`: `< 3*T_hi` — STILL `< 2*T_hi` because
    // `rem_after_s = (Q_up - t_hi) >> s - (q_1 >> s) * T_hi < ((q_hat + 1) >> s - (q_1 >> s)) * T_hi`!
    // Since `q_hat <= q_1 + 1`, `(q_hat + 1) - q_1 <= 2`, so at `s >= 1`:
    // `(q_hat + 1)/2^s - floor(q_1 / 2^s) = (q_1 + 2)/2^s - floor(q_1 / 2^s) = (q_1 mod 2^s + 2) / 2^s <= (2^s + 1)/2^s <= 1.5` (for `s >= 2`) or `<= 2.0` (for `s = 1`, strictly `< 2` because `q_1 mod 2 <= 1` -> `(1 + 2)/2 = 1.5`? No, wait: `q_1 = 7, q_hat = 8`: at `s = 3`, `(Q_up - t_hi) / 8 < 9/8 * T_hi`, `q_1 >> 3 = 0`, so `rem_3 < 9/8 * T_hi < 2 * T_hi`! At `s = 2`, `(Q_up - t_hi)/4 < 9/4 * T_hi`, `q_1 >> 2 = 1`, so `rem_2 < 5/4 * T_hi < 2 * T_hi`! At `s = 1`, `rem_1 < 3/2 * T_hi < 2 * T_hi`! At `s = 0`, `rem_0 < 2 * T_hi`!!).
    // THEREFORE AFTER EVERY SINGLE STEP `s`, `rem_after_s < 2 * T_hi` STRICTLY, AND BEFORE SUBTRACTING `q_1[s]*T_hi`:
    // - If `q_1[s] == 0`: `rem_before_s == rem_after_s < 2 * T_hi`!
    // - If `q_1[s] == 1`: `rem_before_s = rem_after_s + T_hi < 3 * T_hi`!
    // So when `lt == w`, `rem_before_s` could briefly reach `3 * T_hi < 3 * 2^w` (`w + 2` bits) if `q_1` lags `q_hat`!
    // EVEN SIMPLER (ZERO OVERFLOW EVER!): just use `compute_q_hat_d_exact`? Wait: `q_reg` holds `q_1` (`d + 2` bits),
    // so we CAN'T run `compute_q_hat_d_exact` into `q_reg`... UNLESS we XOR `q_hat` into `q_reg` bit-by-bit!
    // WAIT A SECOND!! CHECK `rem` WITH `q_hat` COMPUTED ON-THE-FLY USING `1` SINGLE BIT `q_cur`!
    // If we compute `q_hat` bit-by-bit into `q_cur`, we STILL need `q_hat` to uncompute `rem` —
    // AND WE *HAVE* `q_1` IN `q_reg` AND `diff` (`q_hat == q_1 + diff`)!
    // Wait: check if `(rem_after_s)` EVER exceeds `2^w` (i.e. `>= 2^w`) during `check_q_hat_gt_q1`!
    // For `s >= 1`, `rem_after_s < (1 + 2 / 2^s) * T_hi`:
    //   - `s = 0`: `< 2 * T_hi < 2^{lt + 1}` (needs `1` top bit `top0`!)
    //   - `s >= 1`, `q_1[s] == 1`: BEFORE sub, `< 3 * T_hi` -> wait: `rem_after_{s+1} < 1.5 * T_hi` for `s >= 1`,
    //     so `2 * rem_after_{s+1} < 3 * T_hi` (needs `2` top bits `top0, top1` ONLY if `lt == w`!).
    //   - Instead, LOOK HOW CLEAN THIS IS:
    //     We ALREADY KNOW `q_hat == q_1` OR `q_hat == q_1 + 1`!
    //     Check `(q_1 + 1)` vs `q_hat`!
    //     Increment `q_reg` by `1` FIRST (`q_reg <- q_1 + 1`), THEN run the EXACT SAME `rem = (Q_up - t_hi) - (q_1 + 1) * T_hi`?
    //     No, that can go negative by `-T_hi`!
    //     Actually: in 2's complement mod `2^{w + 1}` (`[rem[0..w], top]`):
    //     At step `s`: `rem_after_s` for `q_1 + 1` satisfies:
    //     - If `q_hat == q_1 + 1`: `0 <= rem_after_s < T_hi < 2^w` ALWAYS (`top == 0` ALWAYS!!)!
    //     - If `q_hat == q_1`: `-T_hi <= rem_after_s < 0` ALWAYS (in 2's complement `(w + 1)` bits, `top == 1` iff negative!!)!
    //     - AND BEFORE subtracting `q_plus1[s] * T_hi`:
    //       If `q_hat == q_1 + 1`: `0 <= rem_before_s < 2 * T_hi < 2^{w + 1}` (fits in `w + 1` bits!!)!
    //       If `q_hat == q_1`: `-T_hi <= rem_before_s < T_hi` (`rem_before_s` lies in `[-T_hi, T_hi)` -> fits in `(w + 1)`-bit signed 2's complement WITHOUT EVER WRAPPING!!)!
    // OH!! MY!! GOD!! CHECK THAT SIGNED RANGE!!
    //   Let `q_p1 = q_1 + 1`.
    //   - If `q_hat == q_1 + 1`: `0 <= (Q_up - t_hi) - q_p1 * T_hi < T_hi` => at EVERY step `s`, `0 <= rem_after_s < T_hi < 2^w`!
    //   - If `q_hat == q_1`: `-T_hi <= (Q_up - t_hi) - q_p1 * T_hi < 0` => at EVERY step `s`, `-T_hi <= rem_after_s < T_hi`!
    //   Wait: at `s = 3` when `q_hat = 7 (0111), q_p1 = 8 (1000)`:
    //     `rem_after_3 = ((Q_up - t_hi) >> 3) - 1 * T_hi in [-T_hi / 8, 0)`!
    //     `rem_after_2 = 2 * rem_after_3 - 0 * T_hi in [-T_hi / 4, 0)`!
    //     `rem_after_1 = 2 * rem_after_2 - 0 * T_hi in [-T_hi / 2, 0)`!
    //     `rem_after_0 = 2 * rem_after_1 - 0 * T_hi in [-T_hi, 0)`!
    //   AT EVERY SINGLE STEP `s`, `rem_after_s` IS STRICTLY IN `(-T_hi, T_hi) subset (-2^w, 2^w)`!!
    //   SO `(w + 1)`-BIT 2'S COMPLEMENT (`[rem[0..w], top]`) NEVER OVERFLOWS AT ANY STEP `s`!
    //   AND AT THE END OF STEP `s = 0`:
    //     `top == 0`  <===>  `rem_after_0 >= 0`  <===>  `q_hat == q_1 + 1` (`diff == 1`)!!
    //     `top == 1`  <===>  `rem_after_0 < 0`   <===>  `q_hat == q_1`     (`diff == 0`)!!
    //
    // Wait: what if `q_1 == 2^{d + 2} - 1` so `q_1 + 1 == 2^{d + 2}` overflows `q_reg`?
    // Impossible! Because `q_1 <= q_hat <= (2^{d + 2} - 1)` AND `q_1 + 1 <= q_hat` ONLY if `q_1 < 2^{d + 2} - 1`!
    // Wait: what if `q_1 == 2^{d + 2} - 1` AND `q_hat == q_1` (so `q_p1` wraps `q_reg` to `0`)?
    // Check: `q_true < 2^{d + 2}`, can `q_1 == 2^{d + 2} - 1`?
    // `R < P / T < 2^{m + k} / 2^{k - d - 1} = 2^{m + d + 1}`, `r >= 2^{m - 1}` => `q_1 < 2^{d + 2}` (can be `2^{d + 2} - 1` ONLY if `R` is at max and `r = 2^{m - 1}` -> then `q_hat = q_1 = 2^{d + 2} - 1`, `q_1 + 1 = 2^{d + 2}` -> `diff = 0` ALWAYS when `q_1 == 2^{d + 2} - 1`!!).
    // Handle `q_1 == all-ones` cleanly: guard with `not_max = !(q_reg == 1^{d+2})`? Even simpler:
    // `cinc_dirty(&[en_d], q_reg)` wraps `all-ones -> 0`, so we just guard `diff` by `q_reg != 0` after increment (since `q_1 >= 1`, `q_1 + 1 == 0 mod 2^{d+2}` <=> `q_1 == 2^{d+2} - 1` <=> `diff == 0`!!)!
    let mut win_full = Vec::with_capacity(w + 1);
    win_full.extend_from_slice(rem);
    win_full.push(c_bit); // bit `w` (sign bit of `(w + 1)`-bit 2's complement!)
    let lt_win = (lt + 1).min(w + 1);

    let step_fwd = |e: &mut Emit| {
        // Increment `q_reg` (`q_1 -> q_1 + 1 mod 2^{d + 2}`):
        e.cinc_dirty(&[en_d], q_reg, &dpool);
        // Load `Q_hi` into `rem`, subtract `t_top`:
        emit_q_hi_into_rem(e, p, en_d, r_lo, rem, p_hi, c_bit, c_bit_guarded, extra_clean, &dpool, false);
        // Wait: `emit_q_hi_into_rem` uses `c_bit` temporarily and leaves `c_bit == 0` when `en_d == 1`!
        if !t_top.is_empty() {
            let ltt = t_top.len();
            if ltt == w {
                e.csub_mod(&[en_d], t_top, rem, &dpool);
            } else if c_bit_guarded {
                e.csub_asym_guarded(en_d, &[en_d], t_top, rem, c_bit, &dpool);
            } else {
                e.csub_asym(&[en_d], t_top, rem, c_bit, &dpool);
            }
        }
        // Now shift-and-subtract `(q_1 + 1) * T_hi` in `(w + 1)`-bit signed 2's complement `win_full = [rem, c_bit]`!
        let ab_opt = extra_clean.first().copied();
        let dpool_s = if let Some(ab) = ab_opt {
            make_dirty(dirty, &extra_clean[1..], &[&[en_d, c_bit, out_diff, ab], r_lo, t_lo, t_hi, q_reg, rem])
        } else {
            dpool.clone()
        };
        let sub_nd = |e: &mut Emit, qbit: u16, win: &[u16]| {
            if let Some(ab) = ab_opt {
                e.ccx(en_d, qbit, ab);
                e.csub_norm_div(&[ab], t_lo, win, &dpool_s);
                e.ccx(en_d, qbit, ab);
            } else {
                e.csub_norm_div(&[en_d, qbit], t_lo, win, &dpool_s);
            }
        };
        let sign_pos = lt; // `<= w`!
        let s_win = &win_full[..sign_pos + 1]; // `lt + 1` bits!
        for s in (0..d + 2).rev() {
            if s >= sh_q {
                let off = s - sh_q;
                let sub_slice = &win_full[off..off + lt + 1];
                sub_nd(e, q_reg[s], sub_slice);
            } else {
                e.x(q_reg[s]);
                e.mcx_dirty(&[en_d, q_reg[s], s_win[lt - 1]], s_win[lt], &dpool_s);
                e.x(q_reg[s]);
                e.crot_left(&[en_d], s_win, 1, &dpool_s);
                e.x(t_hi[s]);
                e.ccx(en_d, t_hi[s], s_win[0]);
                e.x(t_hi[s]);
                sub_nd(e, q_reg[s], s_win);
            }
        }
        let _ = lt_win;
    };

    step_fwd(e);
    // At end of `step_fwd`: `diff == 1` iff `en_d == 1 && (q_reg != 0) && (win_full[lt] == 0)`!
    let sign_q = win_full[lt];
    e.x(sign_q);
    e.nonzero_test(&[en_d, sign_q], q_reg, out_diff, &dpool);
    e.x(sign_q);
    e.reverse(step_fwd);
}

/// Single-pass exact `(out_ehi, out_elo)` comparator for Band A `ExactSingle` where `q_want in {q_hat - 1, q_hat, q_hat + 1}`!
/// Uses `(w + 3)`-bit signed `win_full = [rem (w bits), top[0..3]]` so `r_s in [-T_hi, 2 * T_hi)` never overflows or wraps!
#[allow(clippy::too_many_arguments)]
fn check_q_hat_vs_qwant_d_exact(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_d: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_reg: &[u16],
    rem: &[u16],       // `w = d + 4` bits
    top3: [u16; 3],    // `3` clean high bits (`win_full` has `w + 3` bits)
    tmp_c: u16,        // `1` clean carry bit
    out_ehi: u16,      // `q_want == q_hat + 1` (`rem < 0`)
    out_elo: u16,      // `q_want == q_hat - 1` (`rem >= T_hi`)
    extra_clean: &[u16],
    dirty: &[u16],
) {
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    let sr = m.saturating_sub(w);
    let st = j.saturating_sub(w);
    let lt = j - st;
    let sh_q = lt.saturating_sub(3);
    let p_hi = p.p_shr_u128(sr + st + sh_q);

    let r_lo = &r_reg[sr..m - 1];
    let t_full = &t_big[st..j];
    let t_lo = &t_big[st..j - 1];
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..lt];

    let mut win_full = Vec::with_capacity(w + 3);
    win_full.extend_from_slice(rem);
    win_full.extend_from_slice(&top3);
    let s_win = &win_full[..lt + 3];
    let dpool = make_dirty(dirty, extra_clean, &[&[en_d, tmp_c, out_ehi, out_elo], r_lo, t_full, t_hi, q_reg, &win_full]);

    if lt==1 && w>=5 && extra_clean.len()>=w {
        // The residue lies in {-1,0,1}. Two bits distinguish all three.
        let form=|u:&mut Emit| {
            emit_q_hi_into_rem(u,p,en_d,r_lo,rem,p_hi,tmp_c,false,extra_clean,&dpool,false);
            u.cdec_dirty(t_top,&rem[..2],&dpool);
            u.sub_mod(&q_reg[..2],&rem[..2]);
        };
        form(e);
        e.ccx(en_d,rem[1],out_ehi);
        e.ccx(en_d,rem[1],out_elo);
        e.ccx(en_d,rem[0],out_elo);
        e.reverse(form);
        return;
    }
    let step_fwd = |e: &mut Emit| {
        emit_q_hi_into_rem(e, p, en_d, r_lo, rem, p_hi, tmp_c, false, extra_clean, &dpool, false);
        if !t_top.is_empty() {
            e.csub_asym(&[en_d], t_top, &win_full, tmp_c, &dpool);
        }
        for s in (0..d + 2).rev() {
            if s >= sh_q {
                let off = s - sh_q;
                e.csub_asym(&[en_d, q_reg[s]], t_full, &win_full[off..], tmp_c, &dpool);
            } else {
                e.ccx(en_d, s_win[lt + 1], s_win[lt + 2]);
                e.crot_left(&[en_d], s_win, 1, &dpool);
                e.x(t_hi[s]);
                e.ccx(en_d, t_hi[s], s_win[0]);
                e.x(t_hi[s]);
                e.csub_asym(&[en_d, q_reg[s]], t_full, s_win, tmp_c, &dpool);
            }
        }
    };

    step_fwd(e);
    e.ccx(en_d, s_win[lt + 2], out_ehi);
    e.x(s_win[lt + 2]);
    e.cge_norm_div(&[en_d, s_win[lt + 2]], &s_win[..lt + 1], t_lo, out_elo, &dpool);
    e.x(s_win[lt + 2]);
    e.reverse(step_fwd);
}

/// Level `k = 0` of `W1` (`0` `Hmr`, `100%` unitary):
/// If `r[n - 1] == 1`: `r <- P - r`, `t[0] = 1`, `sig ^= 1`.
pub fn emit_w1_level_0(e: &mut Emit, p: &WalkParams) {
    let n = p.n;
    let h0 = p.h_lanes[0];
    let dpool = make_dirty(&p.p_lanes, &p.h_lanes[1..], &[&[h0, p.sig_lane], &p.r_lanes]);
    e.cx(p.r_lanes[n - 1], h0);
    for &q in &p.r_lanes { e.cx(h0, q); }
    e.csub_const_naf(&[h0], &p.r_lanes, &p.cm1_naf, &dpool);
    // Now `r_lanes[n - 1] == 0` ALWAYS! Set `t[0] = r_lanes[n - 1] = h0`, `sig ^= h0`, clear `h0`!
    e.cx(h0, p.r_lanes[n - 1]);
    e.cx(h0, p.sig_lane);
    e.cx(p.r_lanes[n - 1], h0);
}

/// Level `k = 0` of `W2` (`0` `Hmr`, `100%` exact reverse of `emit_w1_level_0`!).
pub fn emit_w2_level_0(e: &mut Emit, p: &WalkParams) {
    e.reverse(|sub| emit_w1_level_0(sub, p));
}

// Pack a quotient above its remainder, least significant digit first
// from the top. D has d leading zeroes. X has k+2 bits, so exactly
// d+2 positions are available for every active length in this group.
fn park_quotient(e: &mut Emit, en: u16, x: &[u16], divisor: &[u16],
                 q: &[u16], pool: &[u16]) {
    let lo=x.len()-2-divisor.len();
    let n=q.len().saturating_sub(lo+2);
    if n>=2 && pool.len()>=n {
        for i in 0..lo+2 { e.cswap(&[en],q[i],x[x.len()-1-i],pool); }
        // All remaining Fredkins are disjoint. Read the arbitrary
        // bank twice, separated by an enabled zero-prefix ladder.
        let bits:Vec<_>=divisor.iter().rev().take(n).copied().collect();
        let bank=&pool[..n];
        let ladder=|s:&mut Emit| {
            for i in 1..n { s.ccx(bits[i],bank[i-1],bank[i]); }
        };
        let read=|s:&mut Emit| {
            for i in 0..n {
                let j=lo+2+i;
                s.cswap(&[bank[i]],q[j],x[x.len()-1-j],&[]);
            }
        };
        let pulse=|s:&mut Emit| {
            s.reverse(ladder);
            s.ccx(en,bits[0],bank[0]);
            ladder(s);
        };
        e.xs(&bits);
        read(e); pulse(e); read(e); pulse(e);
        e.xs(&bits);
        return;
    }
    for (i,&bit) in q.iter().enumerate() {
        let suffix=&divisor[divisor.len()-i.saturating_sub(lo+1)..];
        e.xs(suffix);
        e.cswap(&[&[en][..],suffix].concat(),bit,x[x.len()-1-i],pool);
        e.xs(suffix);
    }
}

// Read the comparison and consume the same carry chain on the way
// back. The first dirty write is zero wherever a carry product reads b.
fn shared_digit(s:&mut Emit,c:&[u16],d:&[u16],b:&[u16],h:u16,pool:&[u16]) {
    let k=d.len()-1;
    s.xs(b);
    for i in 1..=k {s.cx(d[i],b[i]);}
    s.mcx_dirty(c,h,pool);
    if k>0 {
        s.mcx_dirty(&[c,&[d[k]]].concat(),h,pool);
        for i in (1..k).rev(){s.cx(d[i],d[i+1]);}
        for i in 0..k{s.ccx(b[i],d[i],d[i+1]);}
    }
    s.mcx_dirty(&[c,&[b[k],d[k]]].concat(),h,pool);
    let q=pool[0];
    let sub=[c,&[h]].concat();
    for i in 0..=k {s.ccx(q,d[i],b[i]);s.cx(q,b[i]);}
    s.mcx_dirty(&sub,q,&pool[1..]);
    for i in (0..=k).rev() {
        s.ccx(q,d[i],b[i]);
        if i>0 {s.ccx(b[i-1],d[i-1],d[i]);}
    }
    s.mcx_dirty(&sub,q,&pool[1..]);
    for &v in b {s.cx(q,v);}
    for i in 1..k {s.cx(d[i],d[i+1]);}
    for i in 1..=k {s.cx(d[i],b[i]);}
    s.xs(b);
}

// Separate division from the estimator's bucket boundaries. Firing
// certifies fire=1, so lend it as the last quotient position. Disabled
// lanes may have arbitrary incoming quotient digits.
// Divide the whole band in one stationary sequence. For a short
// free list reserve the leading zero positions common to the band.
fn tight_window(e:&mut Emit,en:u16,x:&[u16],den:&[u16],lo:usize,hi:usize,pool:&[u16]) {
    quotient_window(e,en,x,den,lo,hi,pool,true);
}

fn quotient_window(e:&mut Emit,en:u16,x:&[u16],den:&[u16],lo:usize,hi:usize,pool:&[u16],reverse:bool) {
    let n=den.len()-lo;
    let a=&den[..n];
    let tag=&den[n..n+ceil_log2(hi-lo)];
    let go=den[n+tag.len()];
    let norm=|s:&mut Emit| {
        s.reflected_shift(a,tag,0,true,&[],None,Some((&[en],&[])),pool);
    };
    norm(e);
    let eq=|s:&mut Emit,i:usize| {
        let neg:Vec<_>=tag.iter().enumerate().filter_map(|(j,&q)|(i>>j&1==0).then_some(q)).collect();
        s.xs(&neg);
        s.mcx_dirty(&[&[en][..],tag].concat(),go,pool);
        s.xs(&neg);
    };
    let digit=|s:&mut Emit,c:&[u16],d:&[u16],b:&[u16],h:u16| {
        shared_digit(s,c,d,b,h,pool);
    };
    for j in (0..x.len()-n).rev() {
        digit(e,&[en],a,&x[j..j+n],x[j+n]);
    }
    e.cx(en,go);
    for i in 0..hi-lo-1 {
        eq(e,i);
        digit(e,&[en,go],&a[i+1..],&x[..n-1-i],x[n-1-i]);
    }
    eq(e,hi-lo-1);
    if !reverse {e.reverse(norm);return;}
    for i in 0..hi-lo {
        eq(e,i);
        for j in 0..(x.len()-n+i)/2 { e.cswap(&[en,go],x[n-i+j],x[x.len()-1-j],pool); }
        eq(e,i);
    }
    e.reverse(norm);
}

fn window_division(e:&mut Emit, fire:u16, en:u16, x:&[u16], den:&[u16],
                   limit:usize, free:&[u16], pool:&[u16]) {
    let k=den.len();
    let extra=x.len()-k;
    assert!((1..=2).contains(&extra) && free.len()>=2);
    let (go,tmp)=(free[0],free[1]);
    let mut hi=limit;
    while hi>0 {
        let lo=(0..hi).find(|&i| ceil_log2(hi-i)<=i+free.len()-1).unwrap();
        let n=k-lo;
        let bits=ceil_log2(hi-lo);
        let a=&den[..n];
        let wires=[&free[2..],&[fire],&den[n..]].concat();
        let tag=&wires[..bits];
        toggle_en_bucket(e,fire,den,lo,hi-1,en,pool);
        e.cx(en,fire);
        let norm=|s:&mut Emit| {
            s.reflected_shift(a,tag,0,true,&[en],Some(tmp),Some((&[en],&[tmp])),pool);
        };
        norm(e);
        let eq=|s:&mut Emit,i:usize| {
            let neg:Vec<_>=tag.iter().enumerate().filter_map(|(j,&q)|(i>>j&1==0).then_some(q)).collect();
            s.xs(&neg);
            s.mcx_hybrid(&[&[en][..],tag].concat(),go,&[tmp],pool);
            s.xs(&neg);
        };
        for off in (0..lo+extra).rev() {
            inner_digit(e,en,a,&x[off..off+n],x[off+n],tmp);
        }
        let rows=hi-lo-1;
        let streamed=rows>=8 && n>=64;
        e.cx(en,go);
        if streamed {
            // The fixed prefix already lives above the dividend. Each
            // live suffix decision fits the digit just dropped from a.
            let pulse=|s:&mut Emit,i:usize|s.ccx(go,a[i],tmp);
            let dst=&x[..n];
            // Same odd offset as stream_pack. Each live sign is
            // complemented by the low one of the pending offset.
            let u=[&[en][..],&pool[..rows-1]].concat();
            for i in 0..rows {
                let pad=&u[..=i];
                let src=[&a[i+1..],pad].concat();
                if i==0 {
                    e.reverse(|t|t.add_mod(&src,dst));

                } else {
                    pulse(e,i-1);
                    for &b in dst { e.cx(tmp,b); }
                    for &v in &pad[1..] {e.cx(tmp,v);}
                    e.x(tmp);
                    e.add_mod(&[&a[i..i+1],&src].concat(),&[&[tmp],dst].concat());
                    e.cx(a[i],tmp);
                    e.x(tmp);
                    for &v in &pad[1..] {e.cx(tmp,v);}
                    for &b in dst { e.cx(tmp,b); }
                    pulse(e,i-1);
                }
                eq(e,i);
                e.ccx(go,dst[n-1-i],a[i]);
            }
            pulse(e,rows-1);
            e.x(tmp);
            cadd_asym_dirty_mc(e,&[tmp],&a[rows..],dst,pool);
            e.x(tmp);
            pulse(e,rows-1);
            e.add_mod(&u,&dst[n-rows..]);
        } else {
            for i in 0..rows {
                eq(e,i);
                inner_digit(e,go,&a[i+1..],&x[..n-1-i],x[n-1-i],tmp);
            }
        }
        eq(e,rows);
        // Match park_quotient, which puts digit zero at the very top.
        for i in 0..hi-lo {
            eq(e,i);
            if streamed {
                for j in 0..i { e.cswap(&[go],a[j],x[n-1-j],pool); }
            }
            for j in 0..(lo+extra+i)/2 {
                e.cswap(&[go],x[n-i+j],x[x.len()-1-j],pool);
            }
            eq(e,i);
        }
        e.reverse(norm);
        e.cx(en,fire);
        toggle_en_bucket(e,fire,den,lo,hi-1,en,pool);
        hi=lo;
    }
}

// A single signed trial sequence for all lengths. Each dropped
// divisor digit is zero when it receives a live quotient bit.
fn stream_pack(e:&mut Emit, fire:u16, en:u16, x:&[u16], d:&[u16],
               limit:usize, free:&[u16], pool:&[u16]) {
    let k=d.len();
    let (tmp,go,sel)=(free[0],free[1],free[2]);
    let tag=&free[3..3+ceil_log2(limit)];
    let q=[&[fire,tmp][..],&d[..limit-1]].concat();
    toggle_en_bucket(e,fire,d,0,limit-1,en,pool);
    e.cx(en,fire);
    let norm=|s:&mut Emit| {
        s.reflected_shift(d,tag,0,true,&[],None,Some((&[en],&[])),pool);
    };
    norm(e);
    let eq=|s:&mut Emit,i:usize| {
        let neg:Vec<_>=tag.iter().enumerate().filter_map(|(j,&b)| (i>>j&1==0).then_some(b)).collect();
        s.xs(&neg);
        s.mcx_hybrid(&[&[en][..],tag].concat(),go,&[sel],pool);
        s.xs(&neg);
    };
    e.cx(en,go);
    // A pending -U above the shortened divisor loses one
    // column per trial. U is odd on every live negative row.
    let u=[&[en][..],&pool[..limit]].concat();
    for i in 0..=limit {
        let off=i.saturating_sub(1);
        let dst=&x[usize::from(i==0)..];
        let low=&d[off..];
        let hi=&dst[low.len()..];
        let pad=&u[..hi.len()];
        let src=[low,pad].concat();
        if i==0 {e.x(sel);} else {e.ccx(go,q[i-1],sel);}
        for &b in dst {e.cx(sel,b);}
        if i>0 {for &v in &pad[1..]{e.cx(sel,v);}}
        if i>=2 {
            // On the positive row inject the discarded digit.
            e.x(sel);
            e.add_mod(&[&d[off-1..off],&src].concat(),&[&[sel],dst].concat());
            e.cx(d[off-1],sel);
            e.x(sel);
        }else{e.add_mod(&src,dst);}
        if i>0 {for &v in &pad[1..]{e.cx(sel,v);}}
        for &b in dst {e.cx(sel,b);}
        if i==0 {e.x(sel);} else {e.ccx(go,q[i-1],sel);}
        if i>=2 {eq(e,i-2);}
        e.ccx(go,x[k+1-i],q[i]);
    }
    e.ccx(go,q[limit],sel);
    e.x(sel);
    cadd_asym_dirty_mc(e,&[sel],&d[limit-1..],x,pool);
    e.x(sel);
    e.ccx(go,q[limit],sel);
    e.add_mod(&u,&x[k+1-limit..]);
    eq(e,limit-1);
    for j in 0..limit {
        eq(e,j);
        for h in 0..j+2 {e.cswap(&[go],q[h],x[k-j+h],pool);}
        eq(e,j);
    }
    e.reverse(norm);
    e.cx(en,fire);
    toggle_en_bucket(e,fire,d,0,limit-1,en,pool);
}

fn packed_division(e:&mut Emit,fire:u16,en:u16,x:&[u16],d:&[u16],limit:usize,free:&[u16],pool:&[u16]){
    if free.len()>=3+ceil_log2(limit) && x.len()==d.len()+2 && free.len()>13 {
        let a=e.capture(|s|previous_pack(s,fire,en,x,d,limit,free,pool));
        let b=e.capture(|s|stream_pack(s,fire,en,x,d,limit,free,pool));
        let cost=|z:&[Row]|(z.iter().filter(|r|r[0]==OP_CCX).count(),z.len());
        e.play(if cost(&a)<cost(&b){&a}else{&b});
    }else{
        previous_pack(e,fire,en,x,d,limit,free,pool);
    }
}

fn previous_pack(e: &mut Emit, fire: u16, en: u16, x: &[u16], d: &[u16],
                   limit: usize, free: &[u16], pool: &[u16]) {
    if limit>=16 && free.len()>=3+ceil_log2(limit) && free.len()<=13 && x.len()==d.len()+2 {
        stream_pack(e,fire,en,x,d,limit,free,pool);
        return;
    }
    if free.len()<=10 && limit>=16 {
        window_division(e,fire,en,x,d,limit,free,pool);
        return;
    }
    let cap=free.len()-2;
    debug_assert!(cap>=2 && x.len()==d.len()+2 && limit<d.len());
    let mut hi=limit;
    while hi>0 {
        let lo=hi.saturating_sub(cap);
        let span=hi-lo;
        let den=&d[..d.len()-lo];
        toggle_en_bucket(e,fire,d,lo,hi-1,en,pool);
        e.cx(en,fire);
        let q=[&d[den.len()..],&free[..span],&[fire]].concat();
        if span==1 {
            e.divmod_with_leading_one(en,x,den,&q,Some(free[span]),pool);
        } else {
            e.divmod_inplace_any_d(&[en],x,den,&q,free[span],Some(free[span+1]),pool);
        }
        park_quotient(e,en,x,den,&q,pool);
        e.cx(en,fire);
        toggle_en_bucket(e,fire,d,lo,hi-1,en,pool);
        hi=lo;
    }
}

/// Helper: exact `compute_T_hat` at level `k` (`1 <= k < v_lim`):
/// Maps `(r [m], T [k], t [k], v_lanes[k] = 0, h_ov = 0) -> (r, T, T_hat[0..k+1], h_ov)`!
/// When `correct_ov == true`: subtracts `T` from `t_ext` when `h_ov == 1` (leaving `h_ov == 1` and `t_ext = T_new < 2^{k+1}`).
/// When `correct_ov == false`: leaves `[t_ext, h_ov] == t + q_hat * T` (100% reversible by `play_rev`!).
fn emit_compute_t_hat_exact(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    h_ov: u16,
    correct_ov: bool,
    h_work: &[u16],
) {
    let _ = (h_ov, h_work);
    emit_compute_t_hat_exact_ex(e, p, k, d_cap, correct_ov, &p.v_lanes[k + 1..p.v_lim]);
}

fn emit_compute_t_hat_exact_ex(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    correct_ov: bool,
    extra_v: &[u16],
) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(p.v_lanes[k]);
    let h = p.h_lanes;
    let ov_q = h[3];
    let en_d = h[0];
    let mut t_ext_ov = t_ext.clone();
    t_ext_ov.push(ov_q);
    let mut pool_w1: Vec<u16> = Vec::with_capacity(3 + extra_v.len());
    pool_w1.push(h[1]);
    pool_w1.push(h[2]);
    pool_w1.push(h[4]);
    pool_w1.extend_from_slice(extra_v);

    let plan=bucket_plan_band_c(p, k, d_cap, extra_v.len());
    let limit=d_cap;
    let limit=limit.min(k.saturating_sub(1));
    let pack=p.n==256 && k>=12 && (4..=32).contains(&limit) && k>limit && p.p_lanes.len()>=64 && (pool_w1.len()>=4 || (limit>=16 && pool_w1.len()>=2));
    let divide=|s: &mut Emit| packed_division(s,r_reg[m - 1],en_d,&t_ext_ov,t_big,limit,&pool_w1,&p.p_lanes);
    for bkt in plan {
        match bkt {
            DBucket::QhiRange { d_lo, d_hi, w } => {
                let span = d_hi - d_lo + 1;
                let b_d = ceil_log2(span);
                let j_hi = k - d_lo;
                let dpool_en = make_dirty(&p.p_lanes, extra_v, &[&[en_d, r_reg[m - 1]], t_big]);
                toggle_en_bucket(e, r_reg[m - 1], t_big, d_lo, d_hi, en_d, &dpool_en);

                let mut pos = 0usize;
                let mut q_reg: Vec<u16> = Vec::with_capacity(d_hi + 2);
                q_reg.extend_from_slice(&t_big[j_hi..k]);
                q_reg.extend_from_slice(&pool_w1[pos..pos + span + 1]);
                pos += span + 1;

                let scratch = &pool_w1[pos..];
                let mut sp = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w + 1);
                rem.extend_from_slice(&t_small[j_hi..k]);
                rem.push(p.v_lanes[k]);
                let rem_more = (w + 1).saturating_sub(rem.len());
                rem.extend_from_slice(&scratch[sp..sp + rem_more]);
                sp += rem_more;
                let d_reg = &scratch[sp..sp + b_d]; sp += b_d;
                let in_d = scratch[sp]; sp += 1;
                let c_bit = scratch[sp]; sp += 1;
                // Cap `extra_q` to exact `W2 Step D` slack so `Q_hi` Path 2/3 choice matches bit-for-bit!
                let rem_w2_more = (w + 2).saturating_sub(d_lo + 1);
                let w2_d_slack = (2 + extra_v.len()).saturating_sub((span + 1) + rem_w2_more + b_d + 2);
                let extra_q = &scratch[sp..sp + w2_d_slack.min(scratch.len() - sp)];

                compute_q_hat_qhirange(
                    e, p, k, d_lo, d_hi, w, en_d, r_reg, t_big, &t_small,
                    &q_reg, &rem, d_reg, in_d, c_bit, extra_q, &p.p_lanes,
                );

                let ok_bit = pool_w1[pos];
                let and_bit = pool_w1.get(pos + 1).copied();
                let ab_excl: Vec<u16> = and_bit.into_iter().collect();
                let dpool_dm = make_dirty(
                    &p.p_lanes,
                    &pool_w1[(pos + 2).min(pool_w1.len())..],
                    &[&[en_d, ok_bit, p.sig_lane], &ab_excl, &t_ext_ov, &t_big[..j_hi], &q_reg],
                );
                if pack { park_quotient(e,en_d,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.reverse(|sub| {
                        sub.divmod_inplace_any_d(&[en_d], &t_ext_ov, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                    });
                }

                if correct_ov && !pack {
                    let dpool_ov = make_dirty(&p.p_lanes, extra_v, &[&[en_d, ov_q, h[1], h[4]], &t_ext, &t_big[..j_hi]]);
                    e.ccx(en_d, ov_q, h[1]);
                    e.csub_asym(&[h[1]], &t_big[..j_hi], &t_ext, h[4], &dpool_ov);
                    e.ccx(en_d, ov_q, h[1]);
                }

                toggle_en_bucket(e, r_reg[m - 1], t_big, d_lo, d_hi, en_d, &dpool_en);
            }
            DBucket::ExactSingle { d } => {
                let j = k - d;
                // 1. Compute `en_d = r_reg[m - 1] & (t_big[j..k] == 0) & t_big[j - 1]`:
                let toggle_en_d = |e: &mut Emit| {
                    let dpool_e = make_dirty(&p.p_lanes, extra_v, &[&[en_d, r_reg[m - 1]], t_big]);
                    e.xs(&t_big[j..k]);
                    let mut cc = Vec::with_capacity(d + 2);
                    cc.push(r_reg[m - 1]);
                    cc.push(t_big[j - 1]);
                    cc.extend_from_slice(&t_big[j..k]);
                    e.mcx_dirty(&cc, en_d, &dpool_e);
                    e.xs(&t_big[j..k]);
                };
                toggle_en_d(e);

                let lease_r = extra_v.is_empty();
                let lease_t = extra_v.len() < 2;

                let mut q_reg: Vec<u16> = Vec::with_capacity(d + 2);
                q_reg.extend_from_slice(&t_big[j..k]);
                q_reg.push(h[1]);
                if lease_r {
                    e.cx(en_d, r_reg[m - 1]);
                    q_reg.push(r_reg[m - 1]);
                } else {
                    q_reg.push(h[2]);
                }

                let mut rem: Vec<u16> = Vec::with_capacity(d + 4);
                rem.extend_from_slice(&t_small[j..k]);
                rem.push(p.v_lanes[k]);
                let (c_bit, extra_q): (u16, &[u16]) = if lease_r {
                    rem.push(h[2]);
                    rem.push(h[3]);
                    rem.push(h[4]);
                    e.cx(en_d, t_big[j - 1]);
                    (t_big[j - 1], &[])
                } else if lease_t {
                    rem.push(h[3]);
                    rem.push(h[4]);
                    rem.push(extra_v[0]);
                    e.cx(en_d, t_big[j - 1]);
                    (t_big[j - 1], &[])
                } else {
                    rem.push(h[3]);
                    rem.push(h[4]);
                    rem.push(extra_v[0]);
                    (extra_v[1], &extra_v[2..])
                };

                compute_q_hat_d_exact(
                    e, p, k, d, en_d, r_reg, t_big, &t_small, &q_reg, &rem,
                    c_bit, lease_t, extra_q, &p.p_lanes,
                );

                if lease_t {
                    e.cx(en_d, t_big[j - 1]);
                }
                let q_final: Vec<u16> = if lease_r {
                    let dpool_s = make_dirty(&p.p_lanes, &[], &[&[en_d, h[2], r_reg[m - 1]]]);
                    e.cswap(&[en_d], r_reg[m - 1], h[2], &dpool_s);
                    e.cx(en_d, r_reg[m - 1]);
                    let mut qf = Vec::with_capacity(d + 2);
                    qf.extend_from_slice(&t_big[j..k]);
                    qf.push(h[1]);
                    qf.push(h[2]);
                    qf
                } else {
                    q_reg
                };

                let dpool_dm = make_dirty(&p.p_lanes, extra_v, &[&[en_d, h[4], p.sig_lane], &t_ext_ov, t_big, &q_final]);
                if pack && j>1 { park_quotient(e,en_d,&t_ext_ov,&t_big[..j],&q_final,&p.p_lanes); } else if j == 1 {
                    e.mcx_dirty(&[en_d, p.sig_lane], t_ext_ov[0], &dpool_dm);
                    for i in 0..q_final.len() {
                        e.cswap(&[en_d], q_final[i], t_ext_ov[i], &dpool_dm);
                    }
                    e.cinc_dirty(&[en_d, p.sig_lane], &t_ext_ov, &dpool_dm);
                } else {
                    e.reverse(|sub| {
                        sub.divmod_with_leading_one(en_d, &t_ext_ov, &t_big[..j], &q_final, Some(h[4]), &dpool_dm);
                    });
                }

                if correct_ov && !pack {
                    let dpool_ov = make_dirty(&p.p_lanes, extra_v, &[&[en_d, ov_q, h[1], h[4]], &t_ext, &t_big[..j]]);
                    e.ccx(en_d, ov_q, h[1]);
                    e.csub_asym(&[h[1]], &t_big[..j], &t_ext, h[4], &dpool_ov);
                    e.ccx(en_d, ov_q, h[1]);
                }

                toggle_en_d(e);
            }
            DBucket::Range { .. } => unreachable!("bucket_plan_band_c never emits Range"),
        }
    }
    if pack {
        e.reverse(divide);
        if correct_ov {
            e.csub_asym(&[ov_q], t_big, &t_ext, h[4], &p.p_lanes);
        }
    }
}

// Candidate C has Y=(P+D*r)/T. On rejection use T unchanged,
// otherwise use T-D. The common quotient is -r or Y-r respectively.
// Its sign identifies rejection and its next digit reproduces C.
fn finish_candidate(e: &mut Emit, p: &WalkParams, cand: u16, top: u16, r: &[u16],
                    big: &[u16], small: &[u16], free: &[u16], cap: usize) {
    let k=small.len();
    let high=r[r.len()-1];
    let x=[r,&[top]].concat();
    let d=&p.p_lanes;
    if free.is_empty() {
        case123_0h(e,p,&[cand],&x,small,big,d,true,false,cap);
    } else {
        case123_replace_ex_cap(e,p,&[cand],&x,small,big,free,d,true,None,cap);
    }
    e.cx(high,cand);
    e.cneg_mod(&[top],r,d);
    e.difference(top,&big[..k],small,d);
    e.x(high);
    e.clt(&[high,big[k],small[k-1]],&big[1..k],&small[..k-1],top,d);
    e.x(high);
}

// The first fire certifies the leading residual bit. Omit its
// product row and test the carry from that row at the top instead.
fn early_sign(e:&mut Emit,p:&WalkParams,k:usize,cap:usize,record:u16){
    let (fire,sb)=(p.h_lanes[0],p.h_lanes[1]);
    let r=&p.r_lanes[..256-k];
    let high=r[r.len()-1];
    let t=&p.v_lanes[..k];
    let a=[p.t_reg(k),vec![p.v_lanes[k]]].concat();
    let d=&p.p_lanes;
    let cut=k-cap-9;
    let z=[&t[cut..],&[high],&r[..r.len()-1]].concat();
    e.cx(high,fire);
    e.cx(fire,high);
    let mp = k == 127 && p.width == 623 && p.p_lanes.len() == 235;
    let decode=|u:&mut Emit|decode_high(u,&a,cut,&z,d);
    if mp { e.bstore0(NONE - 1); }
    e.reverse(decode);
    if mp { e.bstore0(NONE - 1); }
    let top=&z[z.len()-k-1..];
    e.xs(top);
    e.ccx(fire,a[k],sb);
    e.mcx_dirty(&[fire,a[k],top[k]],sb,d);
    e.clt(&[fire,a[k],top[k]],&top[..k],&a[..k],sb,d);
    e.xs(top);
    if mp { e.bstore0(NONE - 1); }
    decode(e);
    if mp { e.bstore0(NONE - 1); }
    e.csub_mod(&[sb],&[t,&[high]].concat(),&a,d);
    e.cx(fire,high);
    e.hmr(sb,record);
}

/// Exact `W1` level `k` (`1 <= k < v_lim`, Band C — 100% exact when `ctz_cap = d_cap = usize::MAX`!).
pub fn emit_w1_level_exact(e: &mut Emit, p: &WalkParams, k: usize, cfg: WalkConfig) {
    let d_cap_k = cfg.d_cap_c_for(p, k);
    emit_compute_t_hat_exact(e, p, k, d_cap_k, p.h_lanes[3], true, &p.h_lanes);
    emit_w1_level_exact_tail(e, p, k, cfg);
}

fn emit_w1_level_exact_tail(e: &mut Emit, p: &WalkParams, k: usize, cfg: WalkConfig) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(p.v_lanes[k]);
    let extra_v = &p.v_lanes[k + 1..p.v_lim];
    let h = p.h_lanes;
    let ctz_k = cfg.ctz_for(p, k);
    let d_cap_k = cfg.d_cap_c_for(p, k);
    e.hmr(h[3], p.b_ov(k));

    // 2. Copy `fire1 = r[m - 1]` into `h[0]`!
    let h_f1 = h[0];
    let h_sb = h[1];
    let mut fc_c1:Vec<u16>=vec![h[2],h[3],h[4]];
    fc_c1.extend_from_slice(extra_v);
    if p.n==256 && p.c_p==0x1000003d1 && (100..=110).contains(&k) && d_cap_k<=20 {
        let d=&p.p_lanes;
        early_sign(e,p,k,d_cap_k,p.b_sbit(k));
        let f2=h_sb;
        restore_second(e,h_f1,r_reg,&t_ext,t_big,&fc_c1,f2,d);
        let b=[t_big,&fc_c1[..1]].concat();
        e.cadd_mod(&[f2],&b,&t_ext,d);
        case123_replace_ex_cap(e,p,&[h_f1],r_reg,t_big,&t_ext,&fc_c1,d,true,None,ctz_k);
        e.cneg_mod(&[f2],r_reg,d);
        e.cx(h_f1,p.sig_lane);
        e.cx(f2,p.sig_lane);
        e.difference(f2,&t_ext,&b,d);
        for i in 0..k {e.cswap(&[h_f1],b[i],t_ext[i],d);}
        e.cswap(&[],b[k],r_reg[m-1],d);
        e.hmr(h_f1,p.b_fire1(k));
        e.hmr(f2,p.b_fire2(k));
        return;
    }
    if p.n==256 && p.c_p==0x1000003d1 && (119..=124).contains(&k) && d_cap_k<=20 {
        early_sign(e,p,k,d_cap_k,p.b_sbit(k));
        let free=[&[h_sb][..],&fc_c1].concat();
        case123_replace_ex_cap(e,p,&[h_f1],r_reg,t_big,&t_ext,&free,&p.p_lanes,false,None,ctz_k);
    } else {
    e.cx(r_reg[m - 1], h_f1);

    // 3. `case123 #1`: `x = [r_reg, h_sb]` (`m + 1` bits, `sign_cleanup = true`) -> `r_hat`, `h_sb == s_bit`!
    let mut x_ext = r_reg.to_vec();
    x_ext.push(h_sb);

    let dpool_c1 = make_dirty(&p.p_lanes, &[], &[&[h_f1, p.sig_lane], &x_ext, t_big, &t_ext, &fc_c1]);
    case123_replace_ex_cap(e, p, &[h_f1], &x_ext, t_big, &t_ext, &fc_c1, &dpool_c1, true, None, ctz_k);

    if p.n==256 && p.c_p==0x1000003d1 && (100..=124).contains(&k) {
        finish_signed(e,p,k,&fc_c1,ctz_k,[p.b_sbit(k),p.b_fire1(k),p.b_fire2(k)]);
        return;
    }
    // 4. `s_bit` correction (controlled on `h_sb`): ALWAYS 1-call fused via `r_new = (P - T_new * r_neg) / T_hat`!
    //    Since `h_sb == 1 => h_f1 == 1`, lend `!h_f1` as `v_reg[last]` whenever `can_lend_vlast` holds!
    {
        let h_tn_msb = h[2];
        let mut fc_sb: Vec<u16> = fc_c1[1..].to_vec();
        let eff_ctz = (k + 1).min(ctz_k);
        let lend_hf1 = can_lend_vlast(fc_sb.len() + 1, eff_ctz);
        if lend_hf1 {
            fc_sb.push(h_f1);
        }
        let mut t_big_ext = t_big.to_vec();
        t_big_ext.push(h_tn_msb);
        let dpool_sb = make_dirty(&p.p_lanes, &[], &[&[h_f1, h_sb, p.sig_lane], r_reg, &t_big_ext, &t_ext, &fc_sb]);
        e.cneg_mod(&[h_sb], r_reg, &dpool_sb);
        // `t_big_ext <- T_hat - T_old = T_new` (`k + 1` bits):
        e.difference(h_sb,&t_ext,&t_big_ext,&dpool_sb);
        if lend_hf1 { e.x(h_f1); }
        // ONE `case123`: `r_neg -> r_new = (P - T_new * r_neg) / T_hat` (`A = t_ext = T_hat, B = t_big_ext = T_new`):
        case123_replace_ex_cap_ex(e, p, &[h_sb], r_reg, &t_ext, &t_big_ext, &fc_sb, &dpool_sb, false, None, ctz_k, lend_hf1);
        if lend_hf1 { e.x(h_f1); }
        // Swap `(t_big_ext, t_ext)` -> `t_ext = T_new`, `t_big_ext = T_hat`, then `t_big_ext -= t_ext = T_old` (`h[2] -> 0`)!
        for j in 0..k + 1 {
            e.cswap(&[h_sb], t_big_ext[j], t_ext[j], &dpool_sb);
        }
        e.csub_mod(&[h_sb], &t_ext, &t_big_ext, &dpool_sb);
    }
    e.hmr(h_sb, p.b_sbit(k));

    }
    // 5. Swap `(T[0..k], t[0..k])` controlled on `h_f1` and flip `sig`:
    //    Now `v_lanes[0..k + 1] == T_new`, `t_small[0..k] == t_new (= T_old)`!
    let dpool_sw = make_dirty(&p.p_lanes, extra_v, &[&[h_f1, h[1], h[2], p.sig_lane], t_big, &t_small]);
    for j in 0..k {
        e.cswap(&[h_f1], t_big[j], t_small[j], &dpool_sw);
    }
    e.cx(h_f1, p.sig_lane);

    // 6. `fire2 = h_f1 & r[m - 1]` -> `Hmr(h_f1, b_fire1[k])` FIRST (frees `h[0]` for `T_2[k]`!!):
    let h_f2 = h[1];
    e.ccx(h_f1, r_reg[m - 1], h_f2);
    e.hmr(h_f1, p.b_fire1(k));

    let h_t2_msb = h[0];
    let t_new = &p.v_lanes[..k + 1];
    let mut t2_ext = t_small.clone();
    t2_ext.push(h_t2_msb);
    let dpool_f2 = make_dirty(&p.p_lanes, &[], &[&[h_f2, p.sig_lane], r_reg, t_new, &t2_ext, &fc_c1]);
    // `t2_ext = t_new + T_new` (`k + 1` bits, guaranteed `< 2^{k + 1}`!)
    e.cadd_mod(&[h_f2], t_new, &t2_ext, &dpool_f2);
    // `case123 #3`: `r_new -> r_2` (`m` bits; `r_reg[m - 1]` becomes `0`!)
    case123_replace_ex_cap(e, p, &[h_f2], r_reg, t_new, &t2_ext, &fc_c1, &dpool_f2, false, None, ctz_k);
    // Swap `(t_new, t2_ext)` -> `v_lanes[0..k+1] = T_2`, `t_small = T_new[0..k]`, `h_t2_msb = T_new[k]`!
    for j in 0..k + 1 {
        e.cswap(&[h_f2], t_new[j], t2_ext[j], &dpool_f2);
    }
    // Move `T_new[k]` from `h_t2_msb` into `r_reg[m - 1]` (`= t_next[k]`, currently `0`!), clearing `h_t2_msb`!
    e.cswap(&[h_f2], h_t2_msb, r_reg[m - 1], &dpool_f2);
    e.cx(h_f2, p.sig_lane);
    e.hmr(h_f2, p.b_fire2(k));
}

// The signed trial residual is S. The outgoing magnitude is
// either |S| or r-|S|. Both signs can share the latter replacement.
fn finish_signed(e:&mut Emit,p:&WalkParams,k:usize,free:&[u16],cap:usize,records:[u16;3]){
    let m=256-k;
    let r=&p.r_lanes[..m];
    let high=r[m-1];
    let a=[p.t_reg(k),vec![p.v_lanes[k]]].concat();
    let b=[&p.v_lanes[..k],&free[1..2]].concat();
    let (fire,sb,take)=(p.h_lanes[0],p.h_lanes[1],free[0]);
    let d=&p.p_lanes;
    e.cneg_mod(&[sb],r,d);
    e.difference(sb,&a,&b,d);
    // On the negative branch b=A-T is at least 2^(k-1),
    // and both fire and A[k] are set. The low eight loan digits
    // cannot change a sign separated by a full A.
    let cut=k-10;
    let z=[&d[..8],&[fire,a[k],free[2]],r].concat();
    let pool=&d[8..];
    let form=|s:&mut Emit| {
        s.x(fire);s.x(a[k]);
        s.reverse(|u|decode_high(u,&b,cut,&z,pool));
        let w=&z[m-1-cut..];
        s.x(w[k]);
        s.cx(w[k],w[k+1]);
        s.x(w[k+1]);
        s.cadd_cout2(&[],&a[..k],&w[..k],w[k],w[k+1],pool);
    };
    form(e);
    let top=*z.last().unwrap();
    e.ccx(sb,top,take);
    e.zero_test(&[sb,top],&z[8..z.len()-1],take,pool);
    e.reverse(form);
    e.x(sb);
    e.mcx_dirty(&[fire,sb,high],take,d);
    e.ccx(sb,take,free[2]);
    e.cadd_mod(&free[2..3],&a,&b,d);
    e.ccx(sb,take,free[2]);
    e.x(sb);
    let fc=[&free[2..],&[fire]].concat();
    let lend=can_lend_vlast(fc.len(),cap);
    if lend {e.x(fire);}
    case123_replace_ex_cap_ex(e,p,&[take],r,&a,&b,
        if lend {&fc}else{&free[2..]},d,false,None,cap,lend);
    if lend {e.x(fire);}
    // A negative corrected digit also needs the old T beside A-T.
    e.ccx(sb,take,free[2]);
    e.csub_mod(&free[2..3],&b,&a,d);
    e.ccx(sb,take,free[2]);
    // In the low k positions exchange on fire XOR take.
    e.cx(take,fire);
    for i in 0..k {e.cswap(&[fire],a[i],b[i],d);}
    e.cx(take,fire);
    e.cswap(&[take],a[k],b[k],d);
    e.cswap(&[],b[k],high,d);
    e.cx(sb,take);
    e.hmr(sb,records[0]);
    e.cswap(&[],take,sb,d);
    e.cx(fire,p.sig_lane);
    e.cx(sb,p.sig_lane);
    e.hmr(fire,records[1]);
    e.hmr(sb,records[2]);
}

// Decode a sum G + sum x_i floor(A*2^i / 2^cut) back to [G,x].
// The first weight exceeds G. Each successive weight is twice
// its predecessor plus at most one, so each trial sign is exact.
// Run backwards to multiply in place, even when A is even.
fn decode_high(s:&mut Emit,a:&[u16],cut:usize,z:&[u16],pool:&[u16]) {
    let n=a.len()-cut;
    let m=z.len()-n;
    assert!(m>0 && n>0);
    for i in (0..m).rev() {
        let off=i.saturating_sub(cut);
        let j=cut.saturating_sub(i);
        let dst=&z[off..=n+i];
        if i+1==m {
            s.reverse(|t|t.add_cout(&a[j..],&dst[..dst.len()-1],z[n+i]));
        }else{
            let q=z[n+i+1];
            for &v in dst {s.cx(q,v);}
            if j==0 {
                s.add_cout(a,&dst[..a.len()],z[n+i]);
            }else{
                // Add the discarded bit on a positive row only.
                s.x(q);
                s.add_cout(&a[j-1..],&[&[q],&dst[..dst.len()-1]].concat(),z[n+i]);
                s.cx(a[j-1],q);
                s.x(q);
            }
            for &v in dst {s.cx(q,v);}
        }
        s.x(z[n+i]);
    }
    s.x(z[n]);
    s.cadd_mod(&z[n..n+1],&a[cut..],&z[..n],pool);
    s.x(z[n]);
}

// For an enabled checked quotient P = r*A + T*y, T >= 2^(k-cap-1).
// Absorb the high digits of T as an initial remainder. The positive
// side has room for this offset, and the negative side tolerates the
// downward rounding error of fewer than m units.
fn exact_product_sign(s:&mut Emit,ctrl:&[u16],r:&[u16],t:&[u16],a:&[u16],
                      cap:usize,zero:u16,out:u16,pool:&[u16],phase:Option<u16>) {
    let k=t.len();
    let cut=k-cap-9;
    let z=[&t[cut..],&[zero],r].concat();
    let decode=|u:&mut Emit| decode_high(u,a,cut,&z,pool);
    s.reverse(decode);
    let tap=|e:&mut Emit|e.mcx_dirty(&[ctrl,&[a[k],*z.last().unwrap()]].concat(),out,pool);
    tap(s);
    if let Some(record)=phase {s.z_c(out,record);s.bstore0(record);tap(s);}
    decode(s);
}

// Compare b*r against |T-2^k|*2^m. A common leading-zero
// normalization preserves the gap, including the exact tie rules.
fn trial_compare(s:&mut Emit,cand:u16,a:&[u16],b:&[u16],r:&[u16],
                 work:&[u16],out:u16,loan:&[u16]) {
    let k=b.len();
    let m=r.len()+1;
    let hi=a[k];
    let delta=&a[..k];
    let cut=k-9;
    let tag=&work[..work.len().min(10)-3];
    let (salt,d)=loan.split_at(7);
    let sign=work[tag.len()+2];
    let z=[salt,&work[tag.len()..tag.len()+2],r].concat();
    let encode=|e:&mut Emit| {
        e.x(hi);e.cneg_mod(&[hi],delta,d);e.x(hi);
        let pair:Vec<_>=delta.iter().zip(b).flat_map(|(&x,&y)|[x,y]).collect();
        // Reclaim the upper shift flags from the trailing
        // zero pairs, since delta and b cannot both be even.
        let flags=[tag,&[sign,work[tag.len()],work[tag.len()+1]][..7-tag.len()]].concat();
        let clean=if tag.len()==7 {&work[7..]} else {&[]};
        e.reflected_shift(&pair,&flags,1,true,&[],None,Some((&[],clean)),d);
        // Each flag tests the block *after* all larger shifts.
        // Fold those candidate blocks to the front, undo the fold,
        // then release the next flag in ascending order.
        for j in tag.len()..7 {
            let h=2<<j;
            let fold=|s:&mut Emit|{
                for l in (j+1..7).rev() {
                    for start in (0..2<<l).step_by(2*h) {
                        for i in start..start+h {
                            s.cswap(&[flags[l]],pair[i],pair[i+(2<<l)],d);
                        }
                    }
                }
            };
            fold(e);
            e.zero_test(&[],&pair[..h],flags[j],d);
            e.reverse(fold);
        }
        e.x(work[tag.len()]);
        e.reverse(|u|decode_high(u,b,cut,&z,d));
        // Subtract the low k-1 threshold bits with a sign extension.
        e.reverse(|u|u.add_cout(&delta[..k-1],&z[m-cut..],sign));
    };
    encode(s);
    let ms=delta[k-1];
    // At most cut rows lose any fraction. The offset is at
    // least 128. Only the ordinary comparison excludes [0,256).
    s.cx(cand,out);
    s.x(ms);s.x(sign);s.x(hi);
    s.mcx_dirty(&[ms,sign,hi],out,d);
    s.zero_test(&[ms,sign,hi],&z[8..],out,d);
    s.x(hi);
    s.mcx_dirty(&[ms,sign,cand],out,d);
    s.x(sign);s.x(ms);
    s.reverse(encode);
}

// Recover the second fire after restoring the old r. Its previous
// intermediate X is >= 2^(m-1) precisely on the second-fire sector.
// The top zero blocks of D supply the extra precision as D shortens.
fn restore_second(e:&mut Emit,en:u16,r:&[u16],t:&[u16],b:&[u16],work:&[u16],q:u16,loan:&[u16]) {
    let k=b.len();
    let m=r.len();
    // Fill the high borrowed positions with ones. The upper
    // endpoint of every offset interval is then the same.
    // W2: the restored high residual is a second copy of en.
    // Reclaim en and cancel the known disabled tap after decoding.
    let reclaim=work.len()<=7;
    let scratch=[work,if reclaim {std::slice::from_ref(&en)}else{&[]}].concat();
    let work=&scratch[..];
    let tight=work.len()<11;
    let narrow=work.len()==7;
    let (precision,groups,step,size)=if narrow {(30,21,1,29)} else if tight {(30,6,3,26)}
    else {
        (29usize..=30).find_map(|p|{
            for g in 0..=4 {
                for h in 1..=20 {
                    if g*h>20 {break;}
                    let len=(p+1+g).saturating_sub(work.len()).max(g*h);
                    if (0..=20).all(|j|{
                        let used=(j/h).min(g)*h;
                        (1usize<<(p-1-j))>=(1usize<<(len-used))+m
                    }) {return Some((p,g,h,len));}
                }
            }
            None
        }).unwrap()
    };
    let cut=k-precision;
    let (bank,d)=loan.split_at(size);
    let tag=&work[..if narrow {5}else if tight {3}else{groups}];
    let z=[bank,&work[tag.len()..tag.len()+precision+1-size],r].concat();
    let match_tag=|s:&mut Emit,i:usize|{
        let off:Vec<_>=tag.iter().enumerate().filter_map(|(j,&q)|(i>>j&1==0).then_some(q)).collect();
        s.xs(&off);
    };
    let encode=|s:&mut Emit|{
        for i in 1..=groups {
            if tight {
                for (j,&q) in tag.iter().enumerate() {
                    if (i^(i-1))>>j&1!=0 {s.zero_test_hybrid(&[],&b[k-step*i..],q,&work[tag.len()..],d);}
                }
            } else {s.zero_test_hybrid(&[],&b[k-step*i..],tag[i-1],&work[tag.len()..],d);}
        }
        if narrow {
            // Encode the first one as well as the leading zeros.
            // Tag 21 covers a vanishing prefix on disabled inputs.
            let flag=work[5];
            for i in 0..=groups {
                match_tag(s,i);
                s.mcx_dirty(tag,flag,d);
                for j in 0..(i+1).min(groups) {
                    s.cswap(&[flag],b[k-1-j],bank[size-1-j],d);
                    if j!=i {s.cx(flag,bank[size-1-j]);}
                }
                s.mcx_dirty(tag,flag,d);
                match_tag(s,i);
            }
            s.reverse(|u|decode_high(u,t,cut,&z,d));
            let dst=&z[m-1-cut..];
            let lo=k-groups;
            cadd_asym_dirty_mc(s,&[],&b[..lo],dst,d);
            for i in 0..groups {
                match_tag(s,i);
                let j=k-1-i;
                if j>lo {cadd_asym_dirty_mc(s,tag,&b[lo..j],&dst[lo..],d);}
                s.cinc_dirty(tag,&dst[j..],d);
                match_tag(s,i);
            }
            return;
        }
        for i in 1..=groups {
            if tight {match_tag(s,i);s.mcx_dirty(tag,work[3],d);}
            let cc=if tight {&work[3..4]}else{&tag[i-1..i]};
            for j in (if tight {0}else{(i-1)*step})..i*step {
                s.cswap(cc,b[k-1-j],bank[size-1-j],d);
                s.mcx_dirty(cc,bank[size-1-j],d);
            }
            if tight {s.mcx_dirty(tag,work[3],d);match_tag(s,i);}
        }
        s.reverse(|u|decode_high(u,t,cut,&z,d));
        let dst=&z[m-1-cut..];
        cadd_asym_dirty_mc(s,&[],&b[..k-step*groups],dst,d);
        for i in 0..groups {
            let j=k-step*(i+1);
            if tight {
                match_tag(s,i);
                cadd_asym_dirty_mc(s,tag,&b[k-step*groups..k-step*i],&dst[k-step*groups..],d);
                match_tag(s,i);
            }else{
                s.x(tag[i]);
                cadd_asym_dirty_mc(s,&[tag[i]],&b[j..j+step],&dst[j..],d);
                s.x(tag[i]);
            }
        }
    };
    if reclaim {e.cx(r[m-1],en);}
    encode(e);
    let top=*z.last().unwrap();
    if reclaim {
        // Ignore unarmed coefficients with first weight below the bank.
        for ctrl in [&t[k..],&t[k-1..k],&t[k-1..]] {
            e.mcx_dirty(&[ctrl,&[top]].concat(),q,d);
            e.zero_test(&[ctrl,&[top]].concat(),&z[size..z.len()-1],q,d);
        }
        e.reverse(encode);
        e.cx(r[m-1],en);
        e.cx(en,q);
    }else{
        e.cx(en,q);
        e.ccx(en,top,q);
        e.zero_test(&[en,top],&z[size..z.len()-1],q,d);
        e.reverse(encode);
    }
}

/// Exact `W2` level `k` (`1 <= k < v_lim`, Step A + Step B + Step C + exact `diff` clearing):
/// Restores `(r_next, T_next, t_next, sig_next) -> (r_old, T_old, t_old, sig_old)` AND repays + clears
/// ALL 4 `W1` bits `(b_fire2[k], b_fire1[k], b_ov[k], b_sbit[k])`!
pub fn emit_w2_level_exact(e: &mut Emit, p: &WalkParams, k: usize, cfg: WalkConfig) {
    emit_w2_level_exact_marked(e, p, k, cfg, None);
}

pub fn emit_w2_level_exact_marked(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    cfg: WalkConfig,
    mut marks: Option<&mut Vec<(&'static str, usize)>>,
) {
    macro_rules! mark {
        ($name:expr) => {
            if let Some(m) = marks.as_deref_mut() {
                m.push(($name, e.ops_count()));
            }
        };
    }
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_new = &p.v_lanes[..k + 1];
    let t_small = p.t_reg(k);
    let extra_v = &p.v_lanes[k + 1..p.v_lim];
    let h = p.h_lanes;
    let ctz_k = cfg.ctz_for(p, k);

    // Entry state: `r_reg[0..m-1]` = `rc < 2^{m - 1}`, `r_reg[m - 1]` = `tc[k]`,
    // `t_new = v_lanes[0..k + 1]` = `Tc`, `t_small = r_lanes[m..n]` (rev) = `tc[0..k]`.
    let use_w2_abc_1call = false;
    let use_w2_abc_2call = p.n == 256 && cfg.k_fast_w2 >= 103 && k >= 104 && k <= 105;
    let use_ab_hmr = OPT_STEP_AB_HMR.load(Ordering::Relaxed)
        && !use_w2_abc_1call
        && !use_w2_abc_2call
        && ((p.n == 256 && k >= OPT_AB_MIN_K.load(Ordering::Relaxed)) || (p.n == 16 && k >= 2 && OPT_N16_TEST_CUT12.load(Ordering::Relaxed)));

    let h_tck = h[0];
    let dpool_top = make_dirty(&p.p_lanes, extra_v, &[&h, r_reg, t_new, &t_small, &[p.sig_lane]]);
    // Keep tc[k] live across the comparison on the coherent exact levels.
    let coherent = p.n==256 && p.c_p==0x1000003d1 && (100..=105).contains(&k)
        && !use_w2_abc_2call && !use_ab_hmr && ctz_k==24 && extra_v.len()>=8;
    if !use_ab_hmr && !coherent {
        e.cswap(&[], r_reg[m - 1], h_tck, &dpool_top);
    }
    let mut tc_full = t_small.clone();
    tc_full.push(h_tck);

    // ---------------------------------------------------------------------------------------------
    // STEPS A + B + C:
    //   - `k = 104..=105` (N=256 fast): `G2 (wb=ex-1)` + `Step B` + `G1 (wb=ex)` + `Call 4` (0 `Call 5`)!
    //   - `k >= 106` or exact: exact `Step A` + `Step B` + `Step C` (`Call 4 + Call 5`), with Cut 2
    //     erasing tc[k] and sharing a signed division on the two candidate outcomes.
    // ---------------------------------------------------------------------------------------------

    if coherent || use_ab_hmr && p.n==256 && (((106..=122).contains(&k) && ctz_k==24) || ((123..=124).contains(&k) && ctz_k==20 && p.c_p==0x1000003d1)) {
        // The first division also tries the ordinary single-step inverse.
        // Keep its overflow while the second division restores the input.
        let (trial,cand,top,f2,tmp)=(h[0],h[4],h[3],h[1],h[2]);
        let d=&p.p_lanes;
        let high=r_reg[m-1];
        let x=[r_reg,&[top]].concat();
        let choose=|s:&mut Emit,q:u16| {
            s.x(high);
            s.clt(&[t_new[k],high,t_small[k-1]],&t_new[1..k],&t_small[..k-1],q,d);
            s.x(high);
        };
        let arm=|s:&mut Emit| {
            s.cx(t_new[k],trial);
            s.cx(t_new[k-1],trial);
            s.ccx(t_new[k],t_new[k-1],trial);
        };
        e.cx(high,cand);
        choose(e,cand);
        if !coherent { e.hmr(high,p.scratch_bit); }
        e.difference(cand,&t_new[..k],&t_small,d);
        if (100..=121).contains(&k) && extra_v.len()>=3 && p.c_p==0x1000003d1 {
            let work=[&[f2,tmp,trial][..],extra_v,if coherent {&[][..]}else{&r_reg[m-1..]}].concat();
            trial_compare(e,cand,t_new,&t_small,&r_reg[..m-1],&work,top,d);
            e.ccx(top,t_new[k],f2);
            e.cx(t_new[k],trial);e.cx(top,trial);e.cx(f2,trial);
            // Replay the lost high digit, then undo the candidate setup.
            if !coherent {
                e.cge(&[f2],&t_new[..k],&t_small,tmp,d);
                e.z_c(tmp,p.scratch_bit);
                e.bstore0(p.scratch_bit);
                e.cx(tmp,high);
                e.cge(&[f2],&t_new[..k],&t_small,tmp,d);
            }
            e.z_c(f2,p.b_fire2(k));
            e.bstore0(p.b_fire2(k));
            e.cx(f2,p.sig_lane);
            e.difference(cand,&t_new[..k],&t_small,d);
            choose(e,cand);
            e.cx(high,cand);
            e.difference(f2,&t_new[..k],&t_small,d);
            e.cge(&[f2],&t_new[..k],&t_small,high,d);
            e.cx(t_new[k],top);e.cx(trial,top);e.cx(f2,top);
            let free=[&[cand,top,tmp][..],extra_v].concat();
            case123_replace_ex_cap(e,p,&[trial],r_reg,t_new,&t_small,&free,d,false,Some(f2),ctz_k);
            e.csub_asym(&[f2],&t_small,t_new,tmp,d);
            restore_second(e,trial,r_reg,t_new,&t_small,&free,f2,d);
        }else{
            arm(e);
            let free=[&[f2,tmp][..],extra_v].concat();
            if ctz_k==20 {
                tail_field_mode(e,trial,&x,t_new,&t_small,d,false,true,Some(f2),cand);
            } else {
                case123_replace_ex_cap(e,p,&[trial],&x,t_new,&t_small,&free,d,false,Some(cand),ctz_k);
            }
            e.x(top);
            e.ccx(cand,top,f2);
            e.x(top);
            e.csub_asym(&[f2],&t_small,t_new,tmp,d);
            e.ccx(f2,t_new[k],tmp);
            e.z_c(tmp,p.scratch_bit);
            e.bstore0(p.scratch_bit);
            e.ccx(f2,t_new[k],tmp);
            e.z_c(f2,p.b_fire2(k));
            e.bstore0(p.b_fire2(k));
            e.cx(f2,p.sig_lane);
            // Ordinary overflow has T[k] clear. On rejection T[k]
            // remains set. The first top digit thus separates both
            // failures from success, and T distinguishes the two.
            e.cx(f2,cand);
            e.ccx(top,t_new[k],cand);
            e.cx(top,f2);
            e.ccx(top,t_new[k],f2);
            // f2 holds acceptance XOR ordinary overflow.
            let free=[&[tmp,cand][..],extra_v].concat();
            case123_replace_ex_cap(e,p,&[trial],&x,&t_small,t_new,&free,d,true,None,ctz_k);
            e.cx(high,f2);
            e.cx(top,f2);
            e.cx(f2,cand);
            e.cx(cand,f2);
            e.cneg_mod(&[top],r_reg,d);
            e.difference(top,&t_new[..k],&t_small,d);
            choose(e,top);
            e.cx(cand,trial);
            // The restored top of T or its next bit reproduces the trial.
            // On acceptance the new T was strictly larger than half the old T.
            let free=[&[cand,f2,tmp][..],extra_v].concat();
            // Clear the saved overflow before lending its wire.
            e.cx(trial,cand);
            e.x(t_new[k]); e.ccx(t_new[k],t_new[k-1],cand); e.x(t_new[k]);
            e.cx(t_new[k],cand);
            case123_replace_ex_cap(e,p,&[trial],&x,t_new,&t_small,&free,d,false,None,ctz_k);
        }
        e.cx(high,trial);
        e.z_c(high,p.b_fire1(k));
        e.bstore0(p.b_fire1(k));
        e.cx(high,p.sig_lane);
        for j in 0..k { e.cswap(&[high],t_big[j],t_small[j],d); }
    } else if use_w2_abc_1call {
        let ex = extra_v.len();
        let h_f1 = h[1];
        let h_f2 = h[2];
        let h_cand = h[3];
        let tmp_c = h[4];

        // Exact Bezout bypass (credited to a collaborating lab): `tc[k] == 1 => fire2 == 1` unconditionally!
        // Restricts `h_cand` to `Tc[k] & !tc[k] & [2*tc > Tc]`, skipping `G2` MAC whenever `tc[k] == 1`.
        e.cx(tc_full[k], h_f2);
        // G2 (`wb = ex - 1`, `acc = [h[1], extra_v..]`):
        let toggle_cand_f2 = |e: &mut Emit| {
            let dpool_cf = make_dirty(&p.p_lanes, extra_v, &[&[h_cand, p.sig_lane], t_new, &tc_full]);
            e.x(tc_full[k]);
            e.clt(&[t_new[k], tc_full[k], tc_full[k - 1]], &t_new[1..k], &tc_full[..k - 1], h_cand, &dpool_cf);
            e.x(tc_full[k]);
        };
        toggle_cand_f2(e);
        {
            let wb = ex - 1;
            let mut acc: Vec<u16> = Vec::with_capacity(wb + 2);
            acc.push(h[1]);
            acc.extend_from_slice(extra_v);
            let dpool_all = make_dirty(&p.p_lanes, &[], &[&h, &[p.sig_lane], r_reg, t_new, &tc_full, &acc]);
            let g_mac = 10usize;
            let mut acc_full: Vec<u16> = Vec::with_capacity(g_mac + acc.len());
            acc_full.extend_from_slice(&dpool_all[..g_mac]);
            acc_full.extend_from_slice(&acc);
            let dpool_mac = &dpool_all[g_mac..];
            let sh_bit = p.n - wb - g_mac;
            let p_hi = p.p_shr_u128(sh_bit) as u64;
            let tc_net_left = m as isize - sh_bit as isize;
            let bias_mac = ((wb + g_mac).min(k + 1) / 4) as u64;
            let g2_fwd = |e: &mut Emit| {
                e.difference(h_cand,t_new,&tc_full,dpool_mac);
                growing_mac(e, h_cand, r_reg, &tc_full, &acc_full, sh_bit, true, tmp_c, &[], dpool_mac, g_mac);
                emit_add_shifted_hi(e, &[h_cand], t_new, &acc_full, tc_net_left, false, tmp_c, dpool_mac);
            };
            g2_fwd(e);
            e.x(acc[wb + 1]);
            shifted_sign(e,h_cand,&acc_full,(p_hi + bias_mac + 512).wrapping_neg(),h_f2,dpool_mac);
            e.x(acc[wb + 1]);
            e.reverse(g2_fwd);
        }
        toggle_cand_f2(e);
        mark!("StepA");

        // G1 (`wb = ex - 2`, `acc = extra_v`, `en_try1 = h[3] = !h_f2 & (t_new[k] | t_new[k-1])`):
        e.cx(h_f2, h_f1);
        let en_try1 = h[3];
        let toggle_en_try1 = |e: &mut Emit| {
            let dp = make_dirty(&p.p_lanes, extra_v, &[&[h_f2, t_new[k], t_new[k - 1], en_try1]]);
            e.x(h_f2);
            e.cx(h_f2, en_try1);
            e.x(t_new[k]);
            e.x(t_new[k - 1]);
            e.mcx_dirty(&[h_f2, t_new[k], t_new[k - 1]], en_try1, &dp);
            e.x(t_new[k - 1]);
            e.x(t_new[k]);
            e.x(h_f2);
        };
        toggle_en_try1(e);
        {
            let wb = ex - 2;
            let acc = extra_v;
            let dpool_all = make_dirty(&p.p_lanes, &[], &[&h, &[p.sig_lane], r_reg, t_new, &tc_full, acc]);
            let g_mac = 10usize;
            let mut acc_full: Vec<u16> = Vec::with_capacity(g_mac + acc.len());
            acc_full.extend_from_slice(&dpool_all[..g_mac]);
            acc_full.extend_from_slice(acc);
            let dpool_mac = &dpool_all[g_mac..];
            let sh_bit = p.n - wb - g_mac;
            let p_hi = p.p_shr_u128(sh_bit) as u64;
            let tc_net_left = m as isize - sh_bit as isize;
            let bias_mac = ((wb + g_mac).min(k + 1) / 4) as u64;
            let g1_fwd = |e: &mut Emit| {
                growing_mac(e, en_try1, r_reg, &t_small, &acc_full, sh_bit, false, tmp_c, &[], dpool_mac, g_mac);
                emit_add_shifted_hi(e, &[en_try1], t_new, &acc_full, tc_net_left, false, tmp_c, dpool_mac);
            };
            g1_fwd(e);
            e.x(acc[wb + 1]);
            shifted_sign(e,en_try1,&acc_full,(p_hi - bias_mac + 512).wrapping_neg(),h_f1,dpool_mac);
            e.x(acc[wb + 1]);
            e.reverse(g1_fwd);
        }
        toggle_en_try1(e);
        e.z_c(h_f2, p.b_fire2(k));
        e.bstore0(p.b_fire2(k));
        e.z_c(h_f1, p.b_fire1(k));
        e.bstore0(p.b_fire1(k));
        mark!("StepB");

        // Under `h_f2`: `tc_full <- Tc - tc_full = T_old < 2^k` (clearing `h_tck = h[0]` -> `0`!)
        let dpool_s2 = make_dirty(&p.p_lanes, extra_v, &[&[h_f1, h_f2, p.sig_lane], t_new, &tc_full]);
        e.difference(h_f2,t_new,&tc_full,&dpool_s2);

        // ONE SINGLE `case123(en = h_f1, add_b = Some(h_f2))` -> restores `r_old`!
        let mut fc_c1: Vec<u16> = vec![h[0], h[3], h[4]];
        fc_c1.extend_from_slice(extra_v);
        let dpool_c1 = make_dirty(&p.p_lanes, &[], &[&[h_f1, h_f2, p.sig_lane], r_reg, t_new, &t_small, &fc_c1]);
        case123_replace_ex_cap(e, p, &[h_f1], r_reg, t_new, &t_small, &fc_c1, &dpool_c1, false, Some(h_f2), ctz_k);
        mark!("StepC_Call4");

        let f1 = r_reg[m - 1];
        e.cx(f1, h_f1);
        e.cx(f1, p.sig_lane);
        e.cx(h_f2, p.sig_lane);
        let dpool_sw = make_dirty(&p.p_lanes, extra_v, &[&[f1, h_f2, p.sig_lane], t_big, &t_small]);
        for j in 0..k {
            e.cswap(&[f1], t_big[j], t_small[j], &dpool_sw);
        }

        // Convert `t_ext` from `T_want -> T_new` under `h_f2`, then clear `h_f2` via `F_wide(T_new)` (`wb = ex` = 22, 21, 20)!
        let mut t_ext_c = t_small.clone();
        t_ext_c.push(p.v_lanes[k]);
        let dpool_sub = make_dirty(&p.p_lanes, extra_v, &[&[f1, h_f2, h[4], p.sig_lane], t_big, &t_ext_c]);
        e.csub_asym(&[h_f2], t_big, &t_ext_c, h[4], &dpool_sub);
        {
            let en_h = h[0];
            e.cx(f1, en_h);
            let wb = ex;
            let mut acc: Vec<u16> = Vec::with_capacity(wb + 2);
            acc.push(h[1]);
            acc.push(h[3]);
            acc.extend_from_slice(extra_v);
            let dpool_all = make_dirty(&p.p_lanes, &[], &[&h, &[p.sig_lane], r_reg, t_big, &t_ext_c, &acc]);
            let g_mac = 10usize;
            let mut acc_full: Vec<u16> = Vec::with_capacity(g_mac + acc.len());
            acc_full.extend_from_slice(&dpool_all[..g_mac]);
            acc_full.extend_from_slice(&acc);
            let dpool_f = &dpool_all[g_mac..];
            let sh_bit = p.n - wb - g_mac;
            let p_hi = p.p_shr_u128(sh_bit) as u64;
            let bias_1 = ((wb + g_mac).min(k + 1) / 4) as u64;
            let t_old_net_left = (m - 1) as isize - sh_bit as isize;
            let f_wide = |e: &mut Emit| {
                growing_mac(e, en_h, r_reg, &t_ext_c, &acc_full, sh_bit, true, tmp_c, &[], dpool_f, g_mac);
                emit_add_shifted_hi(e, &[en_h], t_big, &acc_full, t_old_net_left, true, tmp_c, dpool_f);
            };
            f_wide(e);
            e.x(acc[wb + 1]);
            shifted_sign(e,en_h,&acc_full,p_hi - bias_1 - 512,h_f2,dpool_f);
            e.x(acc[wb + 1]);
            e.reverse(f_wide);
            e.cx(f1, en_h);
        }
        mark!("StepC_Call5");
    } else if use_w2_abc_2call {
        let ex = extra_v.len();
        let h_f2 = h[1];
        let h_cand = h[2];
        let tmp_c = h[3];

        // Exact Bezout bypass (a collaborating lab): `tc[k] == 1 => fire2 == 1` unconditionally!
        e.cx(tc_full[k], h_f2);
        // Step A: `G2` (`wb = ex - 1`, `acc = [h[4], extra_v..]`, 0 `case123` calls!)
        let toggle_cand_f2 = |e: &mut Emit| {
            let dpool_cf = make_dirty(&p.p_lanes, extra_v, &[&[h_cand, p.sig_lane], t_new, &tc_full]);
            e.x(tc_full[k]);
            e.clt(&[t_new[k], tc_full[k], tc_full[k - 1]], &t_new[1..k], &tc_full[..k - 1], h_cand, &dpool_cf);
            e.x(tc_full[k]);
        };
        toggle_cand_f2(e);
        {
            let wb = ex - 1;
            let mut acc: Vec<u16> = Vec::with_capacity(wb + 2);
            acc.push(h[4]);
            acc.extend_from_slice(extra_v);
            let dpool_all = make_dirty(&p.p_lanes, &[], &[&h, &[p.sig_lane], r_reg, t_new, &tc_full, &acc]);
            let g_mac = 10usize;
            assert!(g_mac == 0 || m >= wb + 2 * g_mac, "exact G2 guard alias: m={} wb={} g={}", m, wb, g_mac);
            debug_assert!(r_reg[..g_mac].iter().all(|q| !dpool_all.contains(q)));
            let mut acc_full: Vec<u16> = Vec::with_capacity(g_mac + acc.len());
            acc_full.extend_from_slice(&r_reg[..g_mac]);
            acc_full.extend_from_slice(&acc);
            let dpool_mac = &dpool_all[..];
            let sh_bit = p.n - wb - g_mac;
            let p_hi = p.p_shr_u128(sh_bit) as u64;
            let tc_net_left = m as isize - sh_bit as isize;
            let bias_mac = ((wb + g_mac).min(k + 1) / 4) as u64;
            let g2_fwd = |e: &mut Emit| {
                e.difference(h_cand,t_new,&tc_full,dpool_mac);
                growing_mac(e, h_cand, r_reg, &tc_full, &acc_full, sh_bit, true, tmp_c, &[], dpool_mac, g_mac);
                emit_add_shifted_hi(e, &[h_cand], t_new, &acc_full, tc_net_left, false, tmp_c, dpool_mac);
            };
            g2_fwd(e);
            e.x(acc[wb + 1]);
            shifted_sign(e,h_cand,&acc_full,(p_hi + bias_mac + 512).wrapping_neg(),h_f2,dpool_mac);
            e.x(acc[wb + 1]);
            e.reverse(g2_fwd);
        }
        toggle_cand_f2(e);
        e.z_c(h_f2, p.b_fire2(k));
        e.bstore0(p.b_fire2(k));
        mark!("StepA");

        // Step B: Exact 1x `case123(h_f2)` -> clears `h_f2` via `CX(r_reg[m - 1], h_f2)`!
        let mut fc_b: Vec<u16> = vec![h[2], h[3], h[4]];
        fc_b.extend_from_slice(extra_v);
        let dpool_b = make_dirty(&p.p_lanes, &[], &[&[h_f2, p.sig_lane], r_reg, t_new, &tc_full, &fc_b]);
        e.cx(h_f2, p.sig_lane);
        case123_replace_ex_cap(e, p, &[h_f2], r_reg, t_new, &tc_full, &fc_b, &dpool_b, false, None, ctz_k);
        for j in 0..k + 1 {
            e.cswap(&[h_f2], t_new[j], tc_full[j], &dpool_b);
        }
        e.csub_mod(&[h_f2], t_new, &tc_full, &dpool_b);
        e.cx(r_reg[m - 1], h_f2);
        mark!("StepB");

        // Step C: `G1` (`wb = ex`, `acc = [h[3], h[4], extra_v..]`, `tmp_c = h[2]`) + 1x `case123(h_f1)` (ZERO `Call 5`!)
        let h_f1 = h[0];
        let en_try1 = h[1];
        let tmp_c1 = h[2];
        e.cx(r_reg[m - 1], h_f1);
        let toggle_en_try1 = |e: &mut Emit| {
            let dp = make_dirty(&p.p_lanes, extra_v, &[&[r_reg[m - 1], t_new[k], t_new[k - 1], en_try1]]);
            e.x(r_reg[m - 1]);
            e.cx(r_reg[m - 1], en_try1);
            e.x(t_new[k]);
            e.x(t_new[k - 1]);
            e.mcx_dirty(&[r_reg[m - 1], t_new[k], t_new[k - 1]], en_try1, &dp);
            e.x(t_new[k - 1]);
            e.x(t_new[k]);
            e.x(r_reg[m - 1]);
        };
        toggle_en_try1(e);
        {
            let wb = ex;
            let mut acc: Vec<u16> = Vec::with_capacity(wb + 2);
            acc.push(h[3]);
            acc.push(h[4]);
            acc.extend_from_slice(extra_v);
            let dpool_all = make_dirty(&p.p_lanes, &[], &[&h, &[p.sig_lane], r_reg, t_new, &t_small, &acc]);
            let g_mac = 10usize;
            assert!(g_mac == 0 || m >= wb + 2 * g_mac, "exact G1 guard alias: m={} wb={} g={}", m, wb, g_mac);
            debug_assert!(r_reg[..g_mac].iter().all(|q| !dpool_all.contains(q)));
            let mut acc_full: Vec<u16> = Vec::with_capacity(g_mac + acc.len());
            acc_full.extend_from_slice(&r_reg[..g_mac]);
            acc_full.extend_from_slice(&acc);
            let dpool_mac = &dpool_all[..];
            let sh_bit = p.n - wb - g_mac;
            let p_hi = p.p_shr_u128(sh_bit) as u64;
            let tc_net_left = m as isize - sh_bit as isize;
            let bias_mac = ((wb + g_mac).min(k + 1) / 4) as u64;
            let g1_fwd = |e: &mut Emit| {
                growing_mac(e, en_try1, r_reg, &t_small, &acc_full, sh_bit, false, tmp_c1, &[], dpool_mac, g_mac);
                emit_add_shifted_hi(e, &[en_try1], t_new, &acc_full, tc_net_left, false, tmp_c1, dpool_mac);
            };
            g1_fwd(e);
            e.x(acc[wb + 1]);
            shifted_sign(e,en_try1,&acc_full,(p_hi - bias_mac + 512).wrapping_neg(),h_f1,dpool_mac);
            e.x(acc[wb + 1]);
            e.reverse(g1_fwd);
        }
        toggle_en_try1(e);

        let mut fc_c4: Vec<u16> = vec![h[1], h[2], h[3], h[4]];
        fc_c4.extend_from_slice(extra_v);
        let dpool_c4 = make_dirty(&p.p_lanes, &[], &[&[h_f1, p.sig_lane], r_reg, t_new, &t_small, &fc_c4]);
        case123_replace_ex_cap(e, p, &[h_f1], r_reg, t_new, &t_small, &fc_c4, &dpool_c4, false, None, ctz_k);
        e.cx(r_reg[m - 1], h_f1);
        mark!("StepC_Call4");
        mark!("StepC_Call5");

        let f1 = r_reg[m - 1];
        e.z_c(f1, p.b_fire1(k));
        e.bstore0(p.b_fire1(k));
        e.cx(f1, p.sig_lane);
        let dpool_sw = make_dirty(&p.p_lanes, extra_v, &[&[f1, p.sig_lane], t_big, &t_small]);
        for j in 0..k {
            e.cswap(&[f1], t_big[j], t_small[j], &dpool_sw);
        }
    } else {
        let h_f2 = h[1];
        let h_cand = h[2];
        let h_rm = h[3];
        let eff_ctz_a = (k + 1).min(ctz_k);
        if use_ab_hmr {
            // The candidate is the disjoint union of fire2 and rejection.
            // Clear its wire for the carry and phase taps, then recover
            // the candidate and return the fire2 wire for the quotient.
            let dpool_cf = make_dirty(&p.p_lanes, extra_v, &[&[h_cand, r_reg[m - 1], p.sig_lane], t_new, &t_small]);
            e.cx(r_reg[m - 1], h_cand);
            e.x(r_reg[m - 1]);
            e.clt(&[t_new[k], r_reg[m - 1], t_small[k - 1]], &t_new[1..k], &t_small[..k - 1], h_cand, &dpool_cf);
            e.x(r_reg[m - 1]);
            e.hmr(r_reg[m - 1], p.scratch_bit);

            let mut fc_a_fwd: Vec<u16> = vec![h[0], h[1], h[4]];
            fc_a_fwd.extend_from_slice(extra_v);
            let run_step_a_h = |e: &mut Emit, fc_use: &[u16], vlast_g: bool| {
                let mut x_ext = r_reg.to_vec();
                x_ext.push(h_rm);
                let dpool_a = make_dirty(&p.p_lanes, &[], &[&[h_f2, h_cand, p.sig_lane], &x_ext, t_new, &t_small, fc_use]);
                e.difference(h_cand,&t_new[..k],&t_small,&dpool_a);
                case123_replace_ex_cap_ex(e, p, &[h_cand], &x_ext, t_new, &t_small, fc_use, &dpool_a, false, Some(NONE), ctz_k, vlast_g);
            };
            run_step_a_h(e, &fc_a_fwd, false);
            e.x(h_rm);
            e.ccx(h_cand, h_rm, h_f2);
            e.x(h_rm);
            e.cx(h_f2, h_cand);
            e.cx(h_rm, h_cand);
            let dpool_sub = make_dirty(&p.p_lanes, extra_v, &[&[h_f2, h_cand, p.sig_lane], t_new, &t_small]);
            e.csub_asym(&[h_f2], &t_small, t_new, h_cand, &dpool_sub);
            e.ccx(h_f2, t_new[k], h_cand);
            e.z_c(h_cand, p.scratch_bit);
            e.bstore0(p.scratch_bit);
            e.ccx(h_f2, t_new[k], h_cand);
            e.z_c(h_f2, p.b_fire2(k));
            e.bstore0(p.b_fire2(k));
            mark!("StepA");

            e.cx(h_f2, p.sig_lane);
            e.cx(h_f2,h_cand);
            e.cx(h_rm,h_cand);
            e.cx(h_cand,h_f2);
            e.cx(h_rm,h_f2);
            finish_candidate(e,p,h_cand,h_rm,r_reg,t_new,&t_small,&fc_a_fwd,ctz_k);
            mark!("StepB");
        } else {
            // Exact Step A + Step B (baseline path, with `h[1]` free in `step_a_fwd` and collaborating-lab Bezout bypass):
            let toggle_cand_f2 = |e: &mut Emit| {
                let dpool_cf = make_dirty(&p.p_lanes, extra_v, &[&[h_cand, p.sig_lane], t_new, &tc_full]);
                if k >= 2 {
                    e.x(tc_full[k]);
                    e.clt(&[t_new[k], tc_full[k], tc_full[k - 1]], &t_new[1..k], &tc_full[..k - 1], h_cand, &dpool_cf);
                    e.x(tc_full[k]);
                }
                if k == 1 {
                    e.x(t_new[0]);
                    e.x(tc_full[1]);
                    e.x(p.sig_lane);
                    e.mcx_dirty(&[t_new[1], t_new[0], tc_full[0], tc_full[1], p.sig_lane], h_cand, &dpool_cf);
                    e.x(p.sig_lane);
                    e.x(tc_full[1]);
                    e.x(t_new[0]);
                }
            };
            toggle_cand_f2(e);

            let mut fc_a_fwd: Vec<u16> = vec![h[1], h[4]];
            fc_a_fwd.extend_from_slice(extra_v);
            let lend_a_fwd = k >= 16 && can_lend_vlast(fc_a_fwd.len() + 1, eff_ctz_a);
            if lend_a_fwd {
                fc_a_fwd.push(h_tck);
            }
            let mut fc_a_rev: Vec<u16> = vec![h[4]];
            fc_a_rev.extend_from_slice(extra_v);
            let lend_a_rev = k >= 16 && can_lend_vlast(fc_a_rev.len() + 1, eff_ctz_a);
            if lend_a_rev {
                fc_a_rev.push(h_tck);
            }
            let run_step_a = |e: &mut Emit, fc_use: &[u16], vlast_g: bool| {
                let mut x_ext = r_reg.to_vec();
                x_ext.push(h_rm);
                let dpool_a = make_dirty(&p.p_lanes, &[], &[&[h_f2, h_cand, h_tck, p.sig_lane], &x_ext, t_new, &t_small, fc_use]);
                e.difference(h_cand,t_new,&tc_full,&dpool_a);
                case123_replace_ex_cap_ex(e, p, &[h_cand], &x_ext, t_new, &t_small, fc_use, &dpool_a, false, Some(NONE), ctz_k, vlast_g);
            };
            run_step_a(e, &fc_a_fwd, lend_a_fwd);
            e.x(h_rm);
            e.ccx(h_cand, h_rm, h_f2);
            e.x(h_rm);
            e.reverse(|sub| run_step_a(sub, &fc_a_rev, lend_a_rev));
            toggle_cand_f2(e);
            e.cx(tc_full[k], h_f2);

            e.z_c(h_f2, p.b_fire2(k));
            e.bstore0(p.b_fire2(k));
            mark!("StepA");

            let mut fc_b: Vec<u16> = vec![h[2], h[3], h[4]];
            fc_b.extend_from_slice(extra_v);
            let dpool_b = make_dirty(&p.p_lanes, &[], &[&[h_f2, p.sig_lane], r_reg, t_new, &tc_full, &fc_b]);
            e.cx(h_f2, p.sig_lane);
            case123_replace_ex_cap(e, p, &[h_f2], r_reg, t_new, &tc_full, &fc_b, &dpool_b, false, None, ctz_k);
            for j in 0..k + 1 {
                e.cswap(&[h_f2], t_new[j], tc_full[j], &dpool_b);
            }
            e.csub_mod(&[h_f2], t_new, &tc_full, &dpool_b);
            e.cx(r_reg[m - 1], h_f2);
            mark!("StepB");
        }

        let h_try1 = h[0];
        let h_fa1 = h[1];
        let toggle_try1 = |e: &mut Emit| {
            if k == 1 {
                e.x(t_new[1]);
                e.x(t_small[0]);
                e.ccx(t_new[1], t_small[0], h_try1);
                e.x(t_small[0]);
                e.x(t_new[1]);
                e.x(h_try1);
            } else {
                e.x(t_new[k]);
                e.x(t_new[k - 1]);
                e.ccx(t_new[k], t_new[k - 1], h_try1);
                e.x(t_new[k - 1]);
                e.x(t_new[k]);
                e.x(h_try1);
            }
        };
        toggle_try1(e);

        let mut x_c4 = r_reg.to_vec();
        x_c4.push(h_fa1);
        let mut fc_c4: Vec<u16> = vec![h[2], h[3], h[4]];
        fc_c4.extend_from_slice(extra_v);
        let dpool_c4 = make_dirty(&p.p_lanes, &[], &[&[h_try1, p.sig_lane], &x_c4, t_new, &t_small, &fc_c4]);
        case123_replace_ex_cap(e, p, &[h_try1], &x_c4, t_new, &t_small, &fc_c4, &dpool_c4, false, None, ctz_k);
        mark!("StepC_Call4");

        let h_top = h[2];
        e.cx(h_fa1, h_top);
        let mut x_c5 = r_reg.to_vec();
        x_c5.push(h_top);
        let mut fc_c5: Vec<u16> = vec![h[3], h[4]];
        fc_c5.extend_from_slice(extra_v);
        let eff_ctz_c5 = (k + 1).min(ctz_k);
        let lend_htry1 = k >= 16 && can_lend_vlast(fc_c5.len() + 1, eff_ctz_c5);
        if lend_htry1 {
            fc_c5.push(h_try1);
        }
        let dpool_c5 = make_dirty(&p.p_lanes, &[], &[&[h_try1, h_fa1, p.sig_lane], &x_c5, t_new, &t_small, &fc_c5]);
        if lend_htry1 { e.x(h_try1); }
        case123_replace_ex_cap_ex(e, p, &[h_fa1], &x_c5, &t_small, t_new, &fc_c5, &dpool_c5, false, None, ctz_k, lend_htry1);
        if lend_htry1 { e.x(h_try1); }
        e.cx(h_try1, h_fa1);
        e.cx(r_reg[m - 1], h_fa1);
        toggle_try1(e);
        mark!("StepC_Call5");

        let f1 = r_reg[m - 1];
        e.z_c(f1, p.b_fire1(k));
        e.bstore0(p.b_fire1(k));
        e.cx(f1, p.sig_lane);
        let dpool_sw = make_dirty(&p.p_lanes, extra_v, &[&[f1, p.sig_lane], t_big, &t_small]);
        for j in 0..k {
            e.cswap(&[f1], t_big[j], t_small[j], &dpool_sw);
        }
    }
    mark!("Exact_ABC");

    let f1 = r_reg[m - 1];

    // ---------------------------------------------------------------------------------------------
    // STEP D: Undo `T_new = t_old + q_1 * T_old` -> `(t_old, h_diff)`, then clear `h_diff` & repay `b_ov, b_sbit`!
    //   Now `v_lanes[0..k] == T_old`, `t_ext = [t_small, v_lanes[k]] == T_new` (when `f1 == 1`) or `t_old` (when `f1 == 0`)!
    // ---------------------------------------------------------------------------------------------
    let mut t_ext = t_small.clone();
    t_ext.push(p.v_lanes[k]);
    let h_diff = h[3];
    let h_ov = if !extra_v.is_empty() { extra_v[0] } else { h[4] };
    let mut t_ext_ov = t_ext.clone();
    t_ext_ov.push(h_ov);
    let en_d = h[0];
    let d_cap_k = cfg.d_cap_c_for(p, k);
    let mut pool_d: Vec<u16> = Vec::with_capacity(2 + extra_v.len());
    pool_d.push(h[1]);
    pool_d.push(h[2]);
    if !extra_v.is_empty() {
        pool_d.push(h[4]);
        pool_d.extend_from_slice(&extra_v[1..]);
    }

    let plan=bucket_plan_band_c(p, k, d_cap_k, extra_v.len());
    let limit=d_cap_k;
    let limit=limit.min(k.saturating_sub(1));
    let pack=p.n==256 && k>=12 && (4..=32).contains(&limit) && k>limit && p.p_lanes.len()>=64 && (pool_d.len()>=4 || (limit>=16 && pool_d.len()>=2));
    let divide=|s: &mut Emit| packed_division(s,f1,en_d,&t_ext_ov,t_big,limit,&pool_d,&p.p_lanes);
    if pack {
        let first=[&pool_d[..],&[h_diff]].concat();
        packed_division(e,f1,en_d,&t_ext_ov,t_big,limit,&first,&p.p_lanes);
    }
    for bkt in plan {
        match bkt {
            DBucket::QhiRange { d_lo, d_hi, w } => {
                let span = d_hi - d_lo + 1;
                let b_d = ceil_log2(span);
                let j_hi = k - d_lo;
                let dpool_en = make_dirty(&p.p_lanes, extra_v, &[&[en_d, f1, h_diff, h_ov], t_big]);
                toggle_en_bucket(e, f1, t_big, d_lo, d_hi, en_d, &dpool_en);

                let mut pos = 0usize;
                let mut q_reg: Vec<u16> = Vec::with_capacity(d_hi + 2);
                q_reg.extend_from_slice(&t_big[j_hi..k]);
                q_reg.extend_from_slice(&pool_d[pos..pos + span + 1]);
                pos += span + 1;

                let ok_bit = pool_d[pos];
                let and_bit = pool_d.get(pos + 1).copied();
                let ab_excl: Vec<u16> = and_bit.into_iter().collect();
                let dpool_dm = make_dirty(
                    &p.p_lanes,
                    &pool_d[(pos + 2).min(pool_d.len())..],
                    &[&[en_d, h_diff, h_ov, ok_bit, p.sig_lane], &ab_excl, &t_ext_ov, &t_big[..j_hi], &q_reg],
                );
                if pack { park_quotient(e,en_d,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.divmod_inplace_any_d(&[en_d], &t_ext, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                }

                let scratch = &pool_d[pos..];
                let mut sp = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w + 2);
                rem.extend_from_slice(&t_small[j_hi..k]);
                rem.push(p.v_lanes[k]);
                let rem_more = (w + 2).saturating_sub(rem.len());
                rem.extend_from_slice(&scratch[sp..sp + rem_more]);
                sp += rem_more;
                let d_reg = &scratch[sp..sp + b_d]; sp += b_d;
                let in_d = scratch[sp]; sp += 1;
                let c_bit = scratch[sp]; sp += 1;
                let extra_q = &scratch[sp..];

                check_q_hat_qhirange_gt_q1(
                    e, p, k, d_lo, d_hi, w, en_d, r_reg, t_big, &t_small,
                    &q_reg, &rem, d_reg, in_d, c_bit, h_diff, extra_q, &p.p_lanes,
                );
                let dpool_inc = make_dirty(&p.p_lanes, extra_q, &[&[en_d, h_diff, h_ov, p.sig_lane], &q_reg]);
                e.cinc_dirty(&[en_d, h_diff], &q_reg, &dpool_inc);
                if pack { park_quotient(e,en_d,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.reverse(|sub| {
                        sub.divmod_inplace_any_d(&[en_d], &t_ext_ov, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                    });
                }

                toggle_en_bucket(e, f1, t_big, d_lo, d_hi, en_d, &dpool_en);
            }
            DBucket::ExactSingle { d } => {
                let j = k - d;
                let toggle_en_d = |e: &mut Emit| {
                    let dpool_e = make_dirty(&p.p_lanes, extra_v, &[&[en_d, f1, h_diff, h_ov], t_big]);
                    e.xs(&t_big[j..k]);
                    let mut cc = Vec::with_capacity(d + 2);
                    cc.push(f1);
                    cc.push(t_big[j - 1]);
                    cc.extend_from_slice(&t_big[j..k]);
                    e.mcx_dirty(&cc, en_d, &dpool_e);
                    e.xs(&t_big[j..k]);
                };
                toggle_en_d(e);

                let mut q_final: Vec<u16> = Vec::with_capacity(d + 2);
                q_final.extend_from_slice(&t_big[j..k]);
                q_final.push(h[1]);
                q_final.push(h[2]);
                let dpool_dm = make_dirty(&p.p_lanes, extra_v, &[&[en_d, h_diff, h_ov, h[4], p.sig_lane], &t_ext_ov, t_big, &q_final]);
                let ab_d = if extra_v.is_empty() { None } else { Some(h[4]) };
                if pack && j>1 { park_quotient(e,en_d,&t_ext_ov,&t_big[..j],&q_final,&p.p_lanes); } else if j == 1 {
                    e.cdec_dirty(&[en_d, p.sig_lane], &t_ext, &dpool_dm);
                    for i in 0..q_final.len() {
                        e.cswap(&[en_d], q_final[i], t_ext[i], &dpool_dm);
                    }
                    e.mcx_dirty(&[en_d, p.sig_lane], t_ext[0], &dpool_dm);
                } else {
                    e.divmod_with_leading_one(en_d, &t_ext, &t_big[..j], &q_final, ab_d, &dpool_dm);
                }

                let need_split = extra_v.is_empty();
                let w=d+4;
                // Preserve the original estimator choice. A restoring
                // reciprocal can differ from the polynomial by a unit.
                if p.n==256 && k>=104 && (1..=19).contains(&d)
                    && extra_v.len().saturating_sub(4)<w {
                    let work=[&t_small[j..k],&[p.v_lanes[k],h[4]],extra_v.get(1..).unwrap_or(&[])].concat();
                    e.cx(en_d,t_big[j-1]);
                    residue_test(e,en_d,h_diff,&r_reg[m-w..m-1],&t_big[j-w..j-1],
                                 &t_small[j-w..j],t_big[j-1],&q_final,0,&work,&p.p_lanes,
                                 p.p_shr_u128(p.n-2*w+1));
                    e.cx(en_d,t_big[j-1]);
                } else if !need_split {
                    let mut rem: Vec<u16> = Vec::with_capacity(d + 4);
                    rem.extend_from_slice(&t_small[j..k]);
                    rem.push(p.v_lanes[k]);
                    rem.push(h[4]);
                    let (lease_r, lease_t, c_bit, extra_q): (bool, bool, u16, &[u16]) = if extra_v.len() >= 4 {
                        rem.push(extra_v[1]);
                        rem.push(extra_v[2]);
                        (false, false, extra_v[3], &extra_v[4..])
                    } else if extra_v.len() == 3 {
                        rem.push(extra_v[1]);
                        rem.push(extra_v[2]);
                        e.cx(en_d, t_big[j - 1]);
                        (false, true, t_big[j - 1], &[])
                    } else if extra_v.len() == 2 {
                        let dpool_s = make_dirty(&p.p_lanes, &[], &[&[en_d, h[2], r_reg[m - 1]]]);
                        e.cx(en_d, r_reg[m - 1]);
                        e.cswap(&[en_d], h[2], r_reg[m - 1], &dpool_s);
                        rem.push(extra_v[1]);
                        rem.push(h[2]);
                        e.cx(en_d, t_big[j - 1]);
                        (true, true, t_big[j - 1], &[])
                    } else {
                        let dpool_s = make_dirty(&p.p_lanes, &[], &[&[en_d, h[2], r_reg[m - 1]]]);
                        e.cx(en_d, r_reg[m - 1]);
                        e.cswap(&[en_d], h[2], r_reg[m - 1], &dpool_s);
                        rem.push(h_ov);
                        rem.push(h[2]);
                        e.cx(en_d, t_big[j - 1]);
                        (true, true, t_big[j - 1], &[])
                    };
                    let q_work: Vec<u16> = if lease_r {
                        let mut qw = q_final[..d + 1].to_vec();
                        qw.push(r_reg[m - 1]);
                        qw
                    } else {
                        q_final.clone()
                    };
                    check_q_hat_gt_q1_d_exact(
                        e, p, k, d, en_d, r_reg, t_big, &t_small, &q_work, &rem,
                        h_diff, c_bit, lease_t, extra_q, &p.p_lanes,
                    );
                    if lease_t {
                        e.cx(en_d, t_big[j - 1]);
                    }
                    if lease_r {
                        let dpool_s = make_dirty(&p.p_lanes, &[], &[&[en_d, h[2], r_reg[m - 1]]]);
                        e.cswap(&[en_d], h[2], r_reg[m - 1], &dpool_s);
                        e.cx(en_d, r_reg[m - 1]);
                    }
                } else {
                    e.cx(h[2], h[0]);
                    for &(q_bit_val, en_sub, rem_free) in &[(false, h[0], h[2]), (true, h[2], h[0])] {
                        e.cx(en_sub, r_reg[m - 1]);
                        e.cx(en_sub, t_big[j - 1]);
                        let mut rem: Vec<u16> = Vec::with_capacity(d + 4);
                        rem.extend_from_slice(&t_small[j..k]);
                        rem.push(p.v_lanes[k]);
                        rem.push(rem_free);
                        rem.push(h[4]);
                        rem.push(r_reg[m - 1]);
                        check_q_hat_gt_q1_const_msb(
                            e, p, k, d, en_sub, q_bit_val, r_reg, t_big, &t_small,
                            &q_final[..d + 1], &rem, h_diff, t_big[j - 1], &p.p_lanes,
                        );
                        e.cx(en_sub, t_big[j - 1]);
                        e.cx(en_sub, r_reg[m - 1]);
                    }
                    e.cx(h[2], h[0]);
                }

                let dpool_inc = make_dirty(&p.p_lanes, extra_v, &[&[en_d, h_diff, h_ov, p.sig_lane], &q_final, &t_ext_ov]);
                e.cinc_dirty(&[en_d, h_diff], &q_final, &dpool_inc);

                if pack && j>1 { park_quotient(e,en_d,&t_ext_ov,&t_big[..j],&q_final,&p.p_lanes); } else if j == 1 {
                    e.mcx_dirty(&[en_d, p.sig_lane], t_ext_ov[0], &dpool_dm);
                    for i in 0..q_final.len() {
                        e.cswap(&[en_d], q_final[i], t_ext_ov[i], &dpool_dm);
                    }
                    e.cinc_dirty(&[en_d, p.sig_lane], &t_ext_ov, &dpool_dm);
                } else {
                    e.reverse(|sub| {
                        sub.divmod_with_leading_one(en_d, &t_ext_ov, &t_big[..j], &q_final, ab_d, &dpool_dm);
                    });
                }

                toggle_en_d(e);
            }
            DBucket::Range { .. } => unreachable!("bucket_plan_band_c never emits Range"),
        }
    }
    if pack {
        e.reverse(divide);
    }
    mark!("StepD");

    // ---------------------------------------------------------------------------------------------
    // STEP E: Now `(r_old, T_old, t_old, sig_old)` are RESTORED, and ONLY `h_diff` (`h[3]`) is live!
    //   Recompute `[t_ext, h_ov] = t_old + q_hat * T_old` (reversible, `correct_ov = false`),
    //   pay `b_ov`, `CX(h_ov, h_diff)` (now `h_diff == s_bit`!), pay `b_sbit`,
    //   run `case123` (`r_old -> r_hat`) to clear `h_diff` (`CX(h_sbit, h_diff)`), and reverse both!
    //   Wait: `emit_compute_t_hat_exact(..., correct_ov = false)` writes `h_ov` into `h[3]` —
    //   so move `h_diff` from `h[3]` into `h[0]`? No, `emit_compute_t_hat_exact` uses `h[0..5]`!
    //   HOLD ON! Move `h_diff` cleanly!
    //   Look: `emit_compute_t_hat_exact` ONLY uses `h[0..5]` inside the `d`-loop!
    //   WAIT: if `h_diff` is in `h[3]` during Step E, we STILL need `h_ov` disjoint from `h_diff` at `k == v_lim - 1`!
    //   CHECK! When `h_diff == 1`, `h_ov` is `1` (if `T_hat >= 2^{k+1}`) or `0` (if `s_bit == 1`)!
    //   SO **`h_ov` CAN BE XORED DIRECTLY INTO `h_diff`!!**
    //   WAIT A SECOND!! STOP AND CHECK THAT!!
    //   Suppose `h_diff` starts in `h[3]` (`= ov_t ^ s_bit`)!
    //   1. If `emit_compute_t_hat_exact` XORs `ov_t` into `h[3]` (Wait: `divmod_inplace_norm` expects `ov_q == 0` when `en_d == 1`!):
    //      NO — if `h[3]` starts at `1`, `divmod_inplace_norm` would see `t_ext_ov[k + 1] == 1` instead of `0`!
    //   2. INSTEAD: Before Step E, we ONLY need `ov_t` AND `s_bit`!
    //      Can we repay `b_ov` and `b_sbit` and clear `h_diff` using `h_ov` in `extra_v[0]` (`k < v_lim - 1`),
    //      and at `k == v_lim - 1` (`extra_v.is_empty()`):
    //      CHECK! At `k == v_lim - 1`, `h_diff` is `1` ONLY when `ov_t == 1` OR `s_bit == 1`!
    //      We ALREADY computed `h_ov = [t_old + q_hat * T_old >= 2^{k + 1}]` — wait:
    //      WHEN `h_diff == 0`, **`ov_t == 0` AND `s_bit == 0` ALWAYS (SO `T_hat = t_old + q_hat * T_old < 2^{k + 1}` ALWAYS!!)**!
    //      AND WHEN `h_diff == 1`, **`T_hat = T_new + T_old`, SO `T_hat >= 2^{k + 1}` IFF `T_new + T_old >= 2^{k + 1}`!!**
    //      EVEN BETTER!! Run `emit_compute_t_hat_exact` **ONLY ON `h_diff == 1`**, NO — we want `h_diff` CLEARED!
    //      Wait: if `h_diff` is in `p.sig_lane` during `emit_compute_t_hat_exact`?
    //      No, `j == 1` reads `p.sig_lane`! Wait: when `j == 1`, `k = v_lim - 1`, `d = k - 1`: `T_old == 1`, `t_old == sig_old` -> `t_ext[0]` IS `sig_old`!
    //      SO `emit_compute_t_hat_exact` ONLY reads `p.sig_lane` when `j == 1`, where `t_ext[0]` ALREADY equals `sig_old`!
    //      EVEN SIMPLER: `h_diff` (`1` bit) is ONLY `1` when `f1 == 1`!
    //      Look at `h_diff` BEFORE Step E:
    //      - If `extra_v` is non-empty (`k < v_lim - 1`): move `h_diff` to `extra_v[0]`, run `emit_compute_t_hat_exact` using `h[0..5]` (leaves `h_ov` in `h[3]`!).
    //      - If `extra_v.is_empty()` (`k == v_lim - 1`):
    //        Remember `W1` `emit_compute_t_hat_exact` ONLY wrote `ov_t` into `h[3]`, and during `d`-loop `h[3]` was `rem`!
    //        Wait: if `h_diff` is sitting in `p.sig_lane`? NO — swap `h_diff` into `p.sig_lane`? Can't without saving `sig_old`!
    //        **WAIT A SECOND!!** `W2` Step E runs **`compute_T_hat_exact`** -> **`case123`** -> **`play_rev(case123)`** -> **`play_rev(compute_T_hat_exact)`**!
    //        At `k == v_lim - 1`, **`h_diff` IS ONLY `0` OR `1`!**
    //        If we split Step E on `h_diff`? NO, we want to CLEAR `h_diff`!
    //        WAIT A SECOND! LOOK AT **`t_ext_ov[k + 1]`** IN `emit_compute_t_hat_exact` WHEN `h_diff` STARTS IN `h[3]`!!
    //        - When `h_diff == 0`: `h[3]` starts at `0`, `t_ext_ov = [t_old, 0, 0]`, `play_rev(divmod)` produces `T_hat < 2^{k + 1}` (`h[3]` stays **`0`**)!
    //        - When `h_diff == 1`: we DON'T want `h[3]` to be `1` during `play_rev(divmod)`!
    //        - **HOW DO WE MAKE `h[3] == 0` BEFORE `play_rev(divmod)` AT `k == v_lim - 1`?!**
    //        **LOOK AT `W2` STEP D!!**
    //        IN STEP D, BEFORE WE RAN `divmod_inplace_norm`, **`t_ext` HELD `T_new`, AND `t_big` HELD `T_old`!**
    //        WE COULD HAVE CHECKED `h_cand_ov = [T_new + T_old >= 2^{k + 1}]` RIGHT THERE, EXCEPT WE NEEDED TO UNCOMPUTE `h_cand_ov`!
    //        WAIT — WHAT IF IN STEP E WE CHECK **`ov_t` AND `s_bit` *SEPARATELY*?!**
    //        Look at the TWO bits `(ov_t, s_bit)`:
    //        - `ov_t == 1`  <===>  `h_diff == 1 && (t_old + q_hat * T_old >= 2^{k + 1})`!
    //        - `s_bit == 1` <===>  `h_diff == 1 && (t_old + q_hat * T_old < 2^{k + 1})`!
    //        AND AT `k == v_lim - 1`, we can compute `t_old + q_hat * T_old` into `t_ext` **MODULO `2^{k + 1}`** (`t_ext` ONLY, **NOT** touching `h[3]`!!)!!
    //        **WAIT A SECOND!! STOP EVERYTHING!! CHECK WHAT HAPPENS WHEN `play_rev(divmod)` RUNS ON `t_ext` (`k + 1` BITS) MOD `2^{k + 1}`!!**
    //        Wait: `play_rev(divmod)` on `(k + 1)` bits `t_ext` wraps if `T_hat >= 2^{k + 1}` (breaks `divmod`!).
    //        Instead, **`h_diff` IS `1` ONLY WHEN `en_d == 1`**, AND **FOR `s_bit` / `ov_t` WE ONLY NEED TO CLEAR `h_diff`!**
    //        LOOK AT `q_hat` vs `t_old`:
    //        Before Step E: `(r_old, T_old, t_old)` are ALL restored, `h[3] == h_diff`, `h[0,1,2,4]` are `0`!
    //        **HOW DO YOU COMPUTE `ov_t` AND `s_bit` AT `k == v_lim - 1` WITH `h_diff` IN `h[3]` (USING ONLY `h[0,1,2,4]` = `4` CLEAN BITS)?!**
    //        WE JUST DID IT 30 LINES ABOVE WITH **`q_msb` SPLIT (`b in {0, 1}`)**!!
    //        - In `emit_compute_t_hat_exact_4h` (ONLY for `k == v_lim - 1`!):
    //          - Compute `q_hat` (`d + 2` bits) into `[t_big[j..k], h[1], h[2]]` using `q_msb` split (`0` touches on `h[3]` = `h_diff`!!)!
    //          - Now `h[4]` IS `h_ov` (`1` bit, 100% DISJOINT from `h[3] = h_diff`!!)!
    //          - Run `play_rev(divmod_inplace_norm)` on `[t_ext, h[4]]` (`0` touches on `h[3] = h_diff`!!)!
    //        **OH!! MY!! GOD!! `h[4]` IS ALREADY FREE DURING `play_rev(divmod_inplace_norm)` (BECAUSE `divmod_inplace_norm` USES *ZERO* EXTRA CARRY ANCILLAS!!)**!!
    //        **CHECK THAT RIGHT NOW!!**
    //        `divmod_inplace_norm` uses `cge_norm_div` + `csub_norm_div` — **ZERO CLEAN CARRY ANCILLA!!**
    //        - `en_d` = `h[0]`
    //        - `q_final` = `[t_big[j..k], h[1], h[2]]`
    //        - **`h_diff` = `h[3]`** (100% UNTOUCHED!!)
    //        - **`h_ov` = `h[4]`** (100% FREE!!)
    //        **IT ALREADY FITS IN `h[0..5]` WITH *ZERO* EXTRA QUBITS EVEN AT `k == v_lim - 1`!!**
    // STEP E: `[t_ext, h_ov]` ALREADY holds `T_hat` and `h_diff` (`h[3]`) holds `ov_t ^ s_bit`!
    //   1. Repay `b_ov(k)`, `CX(h_ov, h_diff)` (`-> s_bit`), repay `b_sbit(k)`.
    //   2. Clear `h_diff` via `case123(f1 & !h_ov, r_old -> r_hat)` + `CX(h_sb, h_diff)` + `reverse(case123)`.
    //   3. Move `h_ov` into `h[3]` and run ONE SINGLE `e.reverse(emit_compute_t_hat_exact)` (`[T_hat, h[3]] -> t_old`)!
    e.z_c(h_ov, p.b_ov(k));
    e.bstore0(p.b_ov(k));
    e.cx(h_ov, h_diff);
    e.z_c(h_diff, p.b_sbit(k));
    e.bstore0(p.b_sbit(k));

    let h_f1_e = h[0];
    e.x(h_ov);
    e.ccx(f1, h_ov, h_f1_e);
    e.x(h_ov);
    let use_w2_sbit_mac = p.n == 256 && cfg.k_fast_w2 >= 103 && k == 104;
    if p.n==256 && p.c_p==0x1000003d1 && !use_w2_sbit_mac && (100..=124).contains(&k) && d_cap_k<=20 {
        // Option B keeps these two sign erasures coherent.
        let erase=!(p.width==623 && k==106) && OPT_STEP_E_HMR.load(Ordering::Relaxed) && k>=OPT_E_MIN_K.load(Ordering::Relaxed);
        let q=if erase {h[1]} else {h_diff};
        if erase {e.hmr(h_diff,p.scratch_bit);}
        exact_product_sign(e,&[h_f1_e],r_reg,t_big,&t_ext,d_cap_k,h[2],q,&p.p_lanes,erase.then_some(p.scratch_bit));
    } else if use_w2_sbit_mac {
        // `k = 104`: clear `h_diff == s_bit == [P - r_old * T_hat < 0]` via `s_bit_mac` (`wb = ex - 1 = 21`)!
        let ex = extra_v.len();
        let wb = ex - 1;
        let tmp_c = h[1];
        let mut acc: Vec<u16> = Vec::with_capacity(wb + 2);
        acc.push(h[2]);
        acc.push(h[4]);
        acc.extend_from_slice(&extra_v[1..]);
        let dpool_all = make_dirty(&p.p_lanes, &[], &[&h, &[h_ov, p.sig_lane], r_reg, &t_ext, &acc]);
        let g_mac = 10usize;
        assert!(g_mac == 0 || m >= wb + 2 * g_mac, "exact s_bit guard alias: m={} wb={} g={}", m, wb, g_mac);
        debug_assert!(r_reg[..g_mac].iter().all(|q| !dpool_all.contains(q)));
        let mut acc_full: Vec<u16> = Vec::with_capacity(g_mac + acc.len());
        acc_full.extend_from_slice(&r_reg[..g_mac]);
        acc_full.extend_from_slice(&acc);
        let dpool_sb = &dpool_all[..];
        let sh_bit = p.n - wb - g_mac;
        let p_hi = p.p_shr_u128(sh_bit) as u64;
        let bias_1 = ((wb + g_mac).min(k + 1) / 4) as u64;
        let sb_fwd = |e: &mut Emit| {
            growing_mac(e, h_f1_e, r_reg, &t_ext, &acc_full, sh_bit, true, tmp_c, &[], dpool_sb, g_mac);
        };
        sb_fwd(e);
        shifted_sign(e,h_f1_e,&acc_full,p_hi - bias_1 - 512,h_diff,dpool_sb);
        e.reverse(sb_fwd);
    } else {
        let h_sb_e = h[1];
        let eff_ctz_e = (k + 1).min(ctz_k);
        let use_e_hmr = OPT_STEP_E_HMR.load(Ordering::Relaxed)
            && ((p.n == 256 && k >= OPT_E_MIN_K.load(Ordering::Relaxed)) || (p.n == 16 && k >= 2 && OPT_N16_TEST_CUT12.load(Ordering::Relaxed)));
        let mut x_e = r_reg.to_vec();
        x_e.push(h_sb_e);
        let run_case_e = |e: &mut Emit, fc_use: &[u16], vlast_g: bool| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h_f1_e, h_diff, h_ov, p.sig_lane], &x_e, t_big, &t_ext, fc_use]);
            case123_replace_ex_cap_ex(e, p, &[h_f1_e], &x_e, t_big, &t_ext, fc_use, &dpool_e, true, None, ctz_k, vlast_g);
        };
        if use_e_hmr {
            // Exact Cut 1: erase `h_diff == s_bit` into `p.scratch_bit` before Step E fwd (+1 clean wire!)
            // and repay immediately from `h_sb_e` before running reverse Step E!
            e.hmr(h_diff, p.scratch_bit);
            let mut fc_e: Vec<u16> = if !extra_v.is_empty() {
                let mut v = vec![h[2], h_diff, h[4]];
                v.extend_from_slice(&extra_v[1..]);
                v
            } else {
                vec![h[2], h_diff]
            };
            let lend_hov = (k >= 16 || p.n == 16) && can_lend_vlast(fc_e.len() + 1, eff_ctz_e);
            if lend_hov {
                fc_e.push(h_ov);
            }
            run_case_e(e, &fc_e, lend_hov);
            e.z_c(h_sb_e, p.scratch_bit);
            e.bstore0(p.scratch_bit);
            e.reverse(|sub| run_case_e(sub, &fc_e, lend_hov));
        } else {
            let mut fc_e_fwd: Vec<u16> = if !extra_v.is_empty() {
                let mut v = vec![h[2], h[4]];
                v.extend_from_slice(&extra_v[1..]);
                v
            } else {
                vec![h[2]]
            };
            let lend_e_fwd = k >= 16 && can_lend_vlast(fc_e_fwd.len() + 1, eff_ctz_e);
            if lend_e_fwd {
                fc_e_fwd.push(h_ov);
            }
            // After `CX(h_sb_e, h_diff)`, `h_diff = h[3]` is `0` CLEAN -> add to `fc_e_rev` (+1 clean bit at `k = 124..=126`!)
            let mut fc_e_rev: Vec<u16> = if !extra_v.is_empty() {
                let mut v = vec![h[2], h_diff, h[4]];
                v.extend_from_slice(&extra_v[1..]);
                v
            } else {
                vec![h[2], h_diff]
            };
            let lend_e_rev = k >= 16 && can_lend_vlast(fc_e_rev.len() + 1, eff_ctz_e);
            if lend_e_rev {
                fc_e_rev.push(h_ov);
            }
            run_case_e(e, &fc_e_fwd, lend_e_fwd);
            e.cx(h_sb_e, h_diff); // `h_diff` (`h[3]`) IS NOW `0` ALWAYS!!
            e.reverse(|sub| run_case_e(sub, &fc_e_rev, lend_e_rev));
        }
    }
    e.x(h_ov);
    e.ccx(f1, h_ov, h_f1_e);
    e.x(h_ov);

    let dpool_mv = make_dirty(&p.p_lanes, &[], &[&[h_ov, h[3]]]);
    e.cswap(&[], h_ov, h[3], &dpool_mv);
    e.reverse(|sub| {
        emit_compute_t_hat_exact(sub, p, k, d_cap_k, h[3], false, &h);
    });
    mark!("StepE");
    let _ = dpool_top;
}

/// Helper for `k == v_lim - 1` `q_msb`-split in `W2`: computes `diff` (`q_hat == q_1 + 1`) when `q_1[d + 1] == q_msb_val`!
fn check_q_hat_gt_q1_const_msb(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_sub: u16,
    q_msb_val: bool,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_lo: &[u16], // `d + 1` bits
    rem: &[u16],  // `d + 4` bits (note `rem[w - 1]` is leased `r_reg[m - 1]`)
    out_diff: u16,
    c_bit: u16,   // leased `t_big[j - 1]`
    dirty: &[u16],
) {
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    let sr = m.saturating_sub(w);
    let st = j.saturating_sub(w);
    let lt = j - st;
    let sh_q = lt.saturating_sub(3);
    let p_hi = p.p_shr_u128(sr + st + sh_q);
    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1];
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..lt];
    let dpool = make_dirty(dirty, &[], &[&[en_sub, c_bit, out_diff], r_lo, t_lo, t_hi, q_lo, rem]);

    // Remember: `q_1 = (q_msb_val << (d + 1)) + q_lo`.
    // We want `q_p1 = q_1 + 1`!
    // Notice `q_lo` wrapping all-ones -> `0` flips bit `d + 1`:
    //   - If `q_msb_val == false`: `q_p1[d + 1] == (q_lo_after_inc == 0)`! (Never overflows `d + 2` bits!)
    //   - If `q_msb_val == true`: `q_p1` overflows `d + 2` bits iff `q_lo_after_inc == 0` (in which case `diff == 0`!),
    //     otherwise `q_p1[d + 1] == 1`!
    // So in BOTH cases, after `cinc_dirty(&[en_sub], q_lo)`:
    //   Let `wrapped = [q_lo == 0]`.
    //   - If `!q_msb_val`: bit `d + 1` of `q_p1` is `wrapped` (`q_lo == 0`), active = `en_sub`!
    //   - If `q_msb_val`: bit `d + 1` of `q_p1` is `1` (when `!wrapped`), and `diff == 0` when `wrapped`!
    let mut win_full = Vec::with_capacity(w + 1);
    win_full.extend_from_slice(rem);
    win_full.push(c_bit);
    let s_win = &win_full[..lt + 1];

    let step_fwd = |e: &mut Emit| {
        e.cinc_dirty(&[en_sub], q_lo, &dpool);
        emit_q_hi_into_rem(e, p, en_sub, r_lo, rem, p_hi, c_bit, true, &[], &dpool, false);
        if !t_top.is_empty() {
            let ltt = t_top.len();
            if ltt == w {
                e.csub_mod(&[en_sub], t_top, rem, &dpool);
            } else {
                e.csub_asym_guarded(en_sub, &[en_sub], t_top, rem, c_bit, &dpool);
            }
        }
        // Step `s = d + 1` (`s >= sh_q` ALWAYS since `sh_q <= lt - 3 <= d + 1`!):
        {
            let s = d + 1;
            let off = s - sh_q;
            let sub_slice = &win_full[off..off + lt + 1];
            if !q_msb_val {
                e.xs(q_lo);
                let mut cc = vec![en_sub];
                cc.extend_from_slice(q_lo);
                e.csub_norm_div(&cc, t_lo, sub_slice, &dpool);
                e.xs(q_lo);
            } else {
                e.csub_norm_div(&[en_sub], t_lo, sub_slice, &dpool);
            }
        }
        // Steps `s = d` down to `0` (exact same as `check_q_hat_gt_q1_d_exact` using `q_lo[s]`!):
        for s in (0..d + 1).rev() {
            if s >= sh_q {
                let off = s - sh_q;
                let sub_slice = &win_full[off..off + lt + 1];
                e.csub_norm_div(&[en_sub, q_lo[s]], t_lo, sub_slice, &dpool);
            } else {
                e.x(q_lo[s]);
                e.mcx_dirty(&[en_sub, q_lo[s], s_win[lt - 1]], s_win[lt], &dpool);
                e.x(q_lo[s]);
                e.crot_left(&[en_sub], s_win, 1, &dpool);
                e.x(t_hi[s]);
                e.ccx(en_sub, t_hi[s], s_win[0]);
                e.x(t_hi[s]);
                e.csub_norm_div(&[en_sub, q_lo[s]], t_lo, s_win, &dpool);
            }
        }
    };

    step_fwd(e);
    let sign_q = win_full[lt];
    e.x(sign_q);
    if !q_msb_val {
        e.ccx(en_sub, sign_q, out_diff);
    } else {
        e.nonzero_test(&[en_sub, sign_q], q_lo, out_diff, &dpool);
    }
    e.x(sign_q);
    e.reverse(step_fwd);
}

/// Clean-room exact `emit_t_final` for small `N = 16` (`T_final < 128`, `r_final < 512`):
/// Computes `t_final = (T_final == 1) ? sig : (P * r_final^{-1}) mod T_final` into `t_out` (`v_lim` bits),
/// leaving `r_final`, `T_final`, `sig`, and `h_lanes[0..5]` 100% restored!
pub fn emit_t_final_n16(e: &mut Emit, p: &WalkParams) {
    assert_eq!(p.n, 16);
    let r_reg = &p.r_lanes[..p.r_lim]; // 9 bits
    let t_big = &p.v_lanes[..p.v_lim]; // 7 bits (`1..=127`)
    let t_out = p.t_reg(p.v_lim);      // 7 bits (reversed!)
    let h = p.h_lanes;                 // 5 clean helpers
    let p_val = (1u64 << p.n) - p.c_p; // 65521
    let dpool = make_dirty(&p.p_lanes, &[], &[r_reg, t_big, &t_out, &h, &[p.sig_lane]]);

    // Case `T_final == 1`: `t_out[0] ^= sig`
    e.xs(&t_big[1..]);
    let mut cc1 = vec![p.sig_lane];
    cc1.extend_from_slice(t_big);
    e.mcx_dirty(&cc1, t_out[0], &dpool);
    e.xs(&t_big[1..]);

    // Case `T_final == 2`: `t_out[0] ^= 1` (since `r_final` odd, `P` odd!)
    e.x(t_big[0]);
    e.xs(&t_big[2..]);
    e.mcx_dirty(t_big, t_out[0], &dpool);
    e.xs(&t_big[2..]);
    e.x(t_big[0]);

    // Case `T_final = M in 3..128`: compute `r_0 = r_final mod M` (into `r_reg[0..j]`) + `q_0 = r_final // M`
    // in-place, OR even simpler for `N = 16` (`125` constant moduli `M`!):
    // For each constant `M in 3..128`, `t_final = (P * r_final^{-1}) mod M` depends ONLY on `r_final mod M` (`M` values)!
    // Wait: `r_final` has 9 bits (`512` values), `M` has 7 bits (`125` values):
    // Computing `en_m = [T_final == M]` into `h[0]` (Gray-code over `t_big`), then reducing `r_final mod M`
    // (`r_0` in `r_reg[0..j]`, `q_0` in `r_reg[j..9] + h[1]` — only 1 constant-divisor `divmod`!),
    // then `j`-bit Gray-code QROM `r_0 -> (P * r_0^{-1}) mod M` into `t_out[0..j]`, then reversing `divmod`!
    // Total CCX for ALL `M = 3..127`: `~125 * (100 + 64) ~ 20k` CCX (runs in < 10 ms on Simulator!!)!
    let en_m = h[0];
    let c_q = h[1];
    let mut cur_mask = 0usize;
    for step in 0..128usize {
        let m_val = step ^ (step >> 1);
        let want_mask = (!m_val) & 127;
        let diff = cur_mask ^ want_mask;
        for i in 0..7 {
            if (diff >> i) & 1 == 1 { e.x(t_big[i]); }
        }
        cur_mask = want_mask;
        if m_val < 3 { continue; }

        let j = (usize::BITS - m_val.leading_zeros()) as usize; // `2..=7`
        e.mcx_dirty(t_big, en_m, &dpool);

        // Compute `r_0 = r_final mod m_val` in `r_reg[0..j]` and `q_0 = r_final // m_val` in `q_slice`:
        let q_len = 9 - j + 1; // `<= 8` bits (`r_reg[j..9]` + `h[2..]`? Wait: `q_0 < 512 / 2^{j-1} = 2^{10-j}`, `10-j` bits!)
        // Wait: `r_reg[j..9]` has `9 - j` bits, plus `h[2]` gives `10 - j` bits — ALWAYS FITS!
        let mut q_slice: Vec<u16> = r_reg[j..9].to_vec();
        q_slice.push(h[2]);
        debug_assert_eq!(q_slice.len(), q_len);
        let r0_slice = &r_reg[..j];
        //Wait: for constant `m_val`, restoring division on `r_reg` (9 bits) by constant `m_val` (`j` bits):
        // At step `s = q_len - 1` down to `0`: compare `r_reg[s .. min(s + j + 1, 9)] >= m_val` into `q_slice[s]`?
        // Careful: `q_slice[s]` overlaps `r_reg[j..9]`!
        // Look at `s = q_len - 1` down to `0`: at step `s`, `r_reg[s + j]` is ALREADY `0` (becomes `q_slice[s]` AFTER step `s`!),
        // except for `s = q_len - 1 = 9 - j`, `s + j = 9`, which is `h[2] = q_slice[q_len - 1]` (NOT in `r_reg`!).
        // And for `s < 9 - j`, `s + j` IS `r_reg[s + j] = q_slice[s]` — it's bit `j` of `win = r_reg[s .. s + j + 1]`,
        // which becomes `0` right AFTER subtracting `m_val`!
        // Even simpler: use `h[2..5]`? For `j <= 6`, `t_out[j..7]` is also clean; for `j == 7`, `q_len = 3` (`r_reg[7], r_reg[8], h[2]`)!
        // Wait: when `s < 9 - j`, `win[j] = r_reg[s + j]` is STILL `q_slice[s]`'s target!
        // So put `q_bit` in `c_q` (`h[1]`), subtract `m_val` from `win` (`win[j]` becomes `0`!), THEN SWAP `c_q` <-> `win[j]` (`r_reg[s + j]` gets `q_bit`, `c_q` becomes `0`!!)!
        // CHECK THAT!
        //   - At `s = 9 - j`: `win = r_reg[9 - j .. 9]` (`j` bits, disjoint from `h[2]`!) -> `q_bit` goes directly into `h[2]`!
        //   - At `s < 9 - j`: `win = r_reg[s .. s + j + 1]` (`j + 1` bits, `win[j]` becomes `0` after sub!) ->
        //     `c_q = [win >= m_val]`; `if c_q: win -= m_val`; `swap(c_q, win[j])` (`c_q` is `0` again, `win[j]` holds `q_bit`!)!
        let div_const = |e: &mut Emit| {
            let dpool_d = make_dirty(&p.p_lanes, &[], &[&[en_m, c_q, h[2], h[3], h[4]], r_reg, t_big, &t_out]);
            // Helper: `cge_const(ctrls, win, m_val, tgt)` = `clt_const` negated, using `t_big[0..j]` WHICH EQUALS `m_val`!
            // WAIT A SECOND!! `t_big` ALREADY HOLDS `m_val` (`t_big[0..j]` == `m_val`, except currently X-flipped by `cur_mask`)!!
            // Even simpler: compare `win >= m_val` by `cadd_const(2^w - m_val)`? No, just `csub_const_u64`?
            // Use `t_big` un-flipped? No, `cur_mask` is compile-time known -> we know `m_val`, so just load `m_val` or
            // `win >= m_val` <=> `(win + (2^{wl} - m_val)) >= 2^{wl}`!
            // Wait: `cge_const_u64`: for `wl = win.len()` (`<= 8` bits!), `m_val` is constant ->
            // compare `win >= m_val` via `1` carry-out into `tgt`:
            //   `csub_const_u64`? Better: `win_ext = [win, tgt]` (`wl + 1` bits):
            //   `cadd_const_u64(ctrls, &[win, tgt], (1 << wl) - m_val)`: sets `tgt = [win >= m_val]`, then
            //   `csub_const_u64(ctrls, win, (1 << wl) - m_val)` (restores `win` without touching `tgt`!)!
            //   WHOA!! CHECK THAT 2-LINE CONSTANT COMPARATOR!!
            //   - `(win + (2^{wl} - m_val)) >= 2^{wl}`  <=>  `win >= m_val`!!
            //   - Adding `2^{wl} - m_val` to `[win, tgt]` mod `2^{wl + 1}` flips `tgt` iff `win >= m_val`!
            //   - Subtracting `2^{wl} - m_val` from `win` mod `2^{wl}` restores `win` cleanly!
            let cge_const = |e: &mut Emit, ctrls: &[u16], win: &[u16], val: u64, tgt: u16| {
                let wl = win.len();
                let comp = (1u64 << wl) - val;
                let mut w_ext = win.to_vec();
                w_ext.push(tgt);
                e.cadd_const_u64(ctrls, &w_ext, comp, &dpool_d);
                e.csub_const_u64(ctrls, win, comp, &dpool_d);
            };
            for s in (0..q_len).rev() {
                if s == 9 - j {
                    let win = &r_reg[s..9];
                    cge_const(e, &[en_m], win, m_val as u64, h[2]);
                    e.csub_const_u64(&[en_m, h[2]], win, m_val as u64, &dpool_d);
                } else {
                    let win = &r_reg[s..s + j + 1];
                    cge_const(e, &[en_m], win, m_val as u64, c_q);
                    e.csub_const_u64(&[en_m, c_q], win, m_val as u64, &dpool_d);
                    e.cswap(&[en_m], c_q, r_reg[s + j], &dpool_d);
                }
            }
        };
        div_const(e);

        // Now `r0_slice = r_reg[0..j]` holds `r_final mod m_val` (`0 <= r_0 < m_val`), `t_out[0..j]` is clean `0`!
        // Build `2^j`-entry inverse table `(P * r_0^{-1}) mod m_val` (0 for non-coprime `r_0`, never hit)!
        let mut inv_tbl = vec![0u64; 1usize << j];
        for r0 in 1..m_val {
            // Extended Euclid for `r0^{-1} mod m_val`:
            let (mut a, mut b) = (m_val as i64, r0 as i64);
            let (mut u0, mut u1) = (0i64, 1i64);
            while b != 0 {
                let q = a / b;
                let (na, nb) = (b, a - q * b);
                let (nu0, nu1) = (u1, u0 - q * u1);
                a = na; b = nb; u0 = nu0; u1 = nu1;
            }
            if a == 1 {
                let inv = ((u0 % m_val as i64) + m_val as i64) as u64 % m_val as u64;
                inv_tbl[r0] = ((p_val % m_val as u64) * inv) % m_val as u64;
            }
        }
        let dpool_q = make_dirty(&p.p_lanes, &[], &[&[en_m, c_q], r_reg, t_big, &t_out, &h]);
        gray_qrom_xor(e, en_m, r0_slice, &t_out[..j], &inv_tbl, c_q, false, &[], &dpool_q);

        e.reverse(div_const);
        e.mcx_dirty(t_big, en_m, &dpool);
    }
    for i in 0..7 {
        if (cur_mask >> i) & 1 == 1 { e.x(t_big[i]); }
    }
}

/// Helper: in-place controlled multiplication of `reg[0..w]` by odd constant `(-977) mod 2^w` (`w <= 31`),
/// using `0` clean ancillas (`e.reverse` is the exact inverse)!
fn emit_mul_neg977_mod2w(e: &mut Emit, en: u16, reg: &[u16], dpool: &[u16]) {
    let w = reg.len();
    if w <= 1 { return; }
    assert!(w <= 31);
    let mask = (1u64 << w) - 1;
    let c = ((1u64 << w) - (977u64 & mask)) & mask;
    debug_assert_eq!(c & 1, 1);
    let c_half = (c - 1) >> 1;
    for i in (0..w - 1).rev() {
        let rem_w = w - (i + 1);
        let add_val = c_half & ((1u64 << rem_w) - 1);
        e.cadd_const_u64(&[en, reg[i]], &reg[i + 1..w], add_val, dpool);
    }
}

/// Helper for `emit_t_final_n256`: computes `t_out[0..L] ^= (P_secp256k1 * u_signed) mod T_odd`
/// when `en == 1` (identity when `en == 0`), where `T_odd = w_lsb[e_min..127]` (`L = 127 - e_min`) is ODD,
/// `u_lsb[0..j] = u_signed`, `u_lsb[j..127] = q_hi` (`j = bl(T_final) >= 100`),
/// `ov` (`h[4]`) and `ge` (`r_reg[0]`) are clean `0`, and `e_rem` holds `e - e_min` (`0..=e_max - e_min`).
fn emit_mul_p_mod_todd(
    e: &mut Emit,
    en: u16,
    t_out: &[u16],
    w_lsb: &[u16],
    u_lsb: &[u16],
    e_min: usize,
    e_max: usize,
    e_rem: &[u16],
    ov: u16,
    ge: u16,
    dpool: &[u16],
) {
    emit_mul_p_mod_todd_sp(e, en, t_out, w_lsb, u_lsb, e_min, e_max, e_rem, ov, ge, &[], dpool);
}

#[allow(clippy::too_many_arguments)]
fn compare_sub_digit(
    e: &mut Emit, en: u16, a: &[u16], b: &[u16], top: u16, ge: u16,
    guarded: bool, dirty: &[u16],
) {
    let n = a.len();
    assert_eq!(n,b.len());
    e.cx(en,ge);
    if n < 2 || dirty.is_empty() {
        e.x(top);
        e.clt(&[en,top],b,a,ge,dirty);
        e.x(top);
        if guarded { e.csub_cout(&[en,ge],a,b,top,dirty); }
        else { e.csub_cout(&[ge],a,b,top,dirty); }
        return;
    }
    // Borrow(b-a) is carry(!b+a). Its two taps first update ge
    // under en & !top, then update top using the finalized ge.
    let k = n-1;
    e.xs(b);
    for i in 1..n { e.cx(a[i],b[i]); }
    e.x(top);
    e.mcx_dirty(&[en,top,a[k]],ge,dirty);
    for i in (1..k).rev() { e.cx(a[i],a[i+1]); }
    for i in 0..k { e.ccx(b[i],a[i],a[i+1]); }
    e.mcx_dirty(&[en,top,b[k],a[k]],ge,dirty);
    e.x(top);
    let d = if guarded { dirty[0] } else { ge };
    if guarded {
        e.mcx_dirty(&[en,ge,b[k],a[k]],top,dirty);
        // These changes preserve each b[i] AND a[i] until its carry is undone.
        for i in 0..n { e.ccx(d,a[i],b[i]); e.cx(d,b[i]); }
        e.ccx(en,ge,d);
    } else {
        e.mcx_dirty(&[ge,b[k],a[k]],top,dirty);
    }
    for i in (0..n).rev() {
        e.ccx(d,a[i],b[i]);
        if i>0 { e.ccx(b[i-1],a[i-1],a[i]); }
    }
    for i in 1..k { e.cx(a[i],a[i+1]); }
    if guarded {
        e.ccx(en,ge,d);
        for &q in b { e.cx(d,q); }
        e.mcx_dirty(&[en,ge,a[k]],top,dirty);
    } else {
        e.ccx(ge,a[k],top);
    }
    for i in 1..n { e.cx(a[i],b[i]); }
    e.xs(b);
}

// Add the product of the two length-masked high slices, once at
// weight 198. On an odd modulus this replaces 29 Horner injections.
// On an even modulus only the canonical range and clean flag matter.
fn terminal_high_product(e: &mut Emit, r: &[u16], t: &[u16], m: &[u16],
                         d: &[u16], top: u16, flag: u16, pool: &[u16]) {
    let full=m[127];
    let (lo,hi)=d.split_at(58);
    let (tap,scratch)=(pool[0],&pool[1..]);
    // The larger index determines admission of both factors.
    // Each pair on the diagonal is counted only once.
    let product=|s: &mut Emit, out: u16| {
        let acc=[lo,&[out]].concat();
        for i in 0..29 {
            let j=99+i;
            let row=|u: &mut Emit, bit: u16, a: &[u16]| {
                if a.is_empty() { return; }
                let dest=&acc[i..];
                let (pad,work)=scratch.split_at(dest.len()-a.len());
                let (tmp,rest)=(work[0],&work[1..]);
                let toggle=|v: &mut Emit| {
                    v.cx(bit,tmp);
                    prefix_echo(v,&[bit],&m[j..],tmp,rest);
                };
                echo_row(u,&[a,pad].concat(),dest,tmp,toggle);
                if !pad.is_empty() {
                    u.reverse(|v| echo_row(v,pad,&dest[a.len()..],tmp,toggle));
                }
            };
            row(s,t[j],&r[99..=j]);
            row(s,r[j],&t[99..j]);
        }
    };
    // For the low borrow b=[lo<Y], toggle flag by b restricted to
    // zero upper digits (or their complement). The dirty tap changes
    // by b under subtraction. The matching addition restores it.
    let borrow=|s: &mut Emit, nonzero: bool| {
        let read=|u: &mut Emit| {
            if nonzero { u.cx(tap,flag); }
            u.zero_test(&[tap],hi,flag,scratch);
            u.zero_test(&[tap,full,top],hi,flag,scratch);
        };
        read(s);
        s.reverse(|v| product(v,tap));
        read(s);
        product(s,tap);
    };
    product(e,flag);
    e.cinc_dirty(&[flag],hi,pool);
    e.zero_test(&[flag,full],hi,top,pool);
    // Leave only overflow of the selected 127/128-bit word.
    borrow(e,true);
    reduce_odd(e,m,d,top,flag,pool);
    borrow(e,false);
}

// The fixed low half is below M on the terminal support.
fn terminal_slice(e: &mut Emit, en: u16, a: &[u16], m: &[u16], x: &[u16],
                  flag: u16, guarded: bool, pool: &[u16]) {
    let n=x.len();
    e.cadd_asym_guarded(en,&[en],a,x,flag,pool);
    let low=|s: &mut Emit| {
        let (lo,hi)=x.split_at(a.len());
        s.xs(hi);
        s.clt(&[&[en][..],hi].concat(),lo,a,flag,pool);
        s.xs(hi);
    };
    if m[0]==en { cge_odd_m_prefix_n(e,&[en],x,m,n,false,flag,pool); }
    else { e.cge(&[en],x,m,flag,pool); }
    low(e);
    if guarded { e.csub_mod(&[en,flag],m,x,pool); }
    else { e.csub_mod(&[flag],m,x,pool); }
    low(e);
}

// M has at least 69 bits. Add the next 64-bit word Y, with
// quotient positions j..128 excluded, to a canonical residue.
#[allow(clippy::too_many_arguments)]
fn terminal_upper(e: &mut Emit, en: u16, u: &[u16], w: &[u16], m: &[u16],
                  x: &[u16], flag: u16, guarded: bool, er: &[u16],
                  span: usize, pool: &[u16]) {
    let (lo,hi)=x.split_at(64);
    let (tap,scratch)=(pool[0],&pool[1..]);
    let min=128-m.len();
    let add=|s: &mut Emit, out: u16| {
        let align=|v: &mut Emit| v.barrel_rot_left(&[],&w[100-span..],er,scratch);
        align(s);
        // Before and after reduction X < 2^(j-min). In the interval
        // between, X < 2^(j-min+1), so use the extra one-bit offset.
        let park=|v: &mut Emit| {
            let bank=&scratch[..27];
            let ladder=|t:&mut Emit| {
                for i in (100..126).rev(){ t.ccx(w[i],bank[i-99],bank[i-100]); }
            };
            let pulse=|t:&mut Emit| {
                t.reverse(ladder);
                t.ccx(w[127],w[126],bank[26]);
                ladder(t);
            };
            let read=|t:&mut Emit| {
                for i in 100..127 {t.cswap(&[bank[i-100]],u[i],x[i+1-min],&[]);}
            };
            v.xs(&w[100..]);
            read(v);pulse(v);read(v);pulse(v);
            v.xs(&w[100..]);
        };
        park(s);
        s.cadd_cout(&[en],&u[64..],lo,out,scratch);
        // No slot for digit 127. Cancel it in the two top columns.
        s.x(w[127]);
        s.cdec_dirty(&[en,w[127],u[127]],&[lo[63],out],scratch);
        s.x(w[127]);
        s.reverse(park);
        s.reverse(align);
    };
    let borrow=|s: &mut Emit, nonzero: bool| {
        let read=|v: &mut Emit| {
            if nonzero { v.cx(tap,flag); }
            v.zero_test(&[tap],hi,flag,scratch);
        };
        read(s);
        s.reverse(|v| add(v,tap));
        read(s);
        add(s,tap);
    };
    add(e,flag);
    e.cinc_dirty(&[en,flag],hi,pool);
    borrow(e,true);
    if m[0]==en { cge_odd_m_prefix_n(e,&[en],x,m,x.len(),false,flag,pool); }
    else { e.cge(&[en],x,m,flag,pool); }
    if guarded { e.csub_mod(&[en,flag],m,x,pool); }
    else { e.csub_mod(&[flag],m,x,pool); }
    borrow(e,false);
}

#[allow(clippy::too_many_arguments)]
fn residue_run(e:&mut Emit,x:&[u16],m:&[u16],q:u16,count:usize,pool:&[u16]) {
    // The first pass starts from zero on unselected sectors.
    // Keep only the upper bits of its implicitly odd modulus.
    let a=&m[1..];
    let n=x.len();
    let mut z=x.to_vec();
    e.xs(a);
    e.add_cout(a,&z[..n-1],z[n-1]);
    e.xs(a);
    e.x(z[n-1]);
    for _ in 1..count {
        z.rotate_right(1);
        e.cx(z[0],q);
        e.x(q);
        for &v in &z {e.cx(q,v);}
        e.add_cout(a,&z[..n-1],z[n-1]);
        for &v in &z {e.cx(q,v);}
        e.x(q);
        e.cx(a[0],q);e.cx(z[0],q);
    }
    z.rotate_right(1);
    e.cx(z[0],q);
    e.x(z[0]);
    e.xs(a);
    e.csub_mod(&[q],a,&z[1..],pool);
    e.xs(a);
    e.x(q);e.cx(z[0],q);
    e.crot_left(&[],&z,count%n,pool);
}

fn terminal_poly(e: &mut Emit, en: u16, u: &[u16], w: &[u16], m: &[u16], x: &[u16],
                 ov: u16, guarded: bool, er: &[u16], span: usize, pool: &[u16],
                 reduce: impl Fn(&mut Emit,&[u16],u16)) {
    // On entry the enabled accumulator is zero. The leading word
    // is canonical even at the largest supported trailing-zero count.
    let align=|v: &mut Emit| v.barrel_rot_left(&[],&w[100-span..],er,pool);
    align(e);
    for i in 64..128 {
        e.ccx(en,u[i],x[i-64]);
        if i>=100 { e.zero_test(&[en,u[i]],&w[i..],x[i-64],pool); }
    }
    e.reverse(align);
    let shift=|s: &mut Emit, by: usize| {
        if x.len()==125 && span==28 {
            residue_run(s,x,m,ov,by,pool);
            return;
        }
        // Rotate by relabeling, undo the permutation on disabled lanes.
        let n=x.len();
        let mut ring=[x,&[ov]].concat();
        for _ in 0..by {
            ring.rotate_right(1);
            reduce(s,&ring[..n],ring[n]);
        }
        s.x(en);
        s.crot_right(&[en],&ring,by,pool);
        s.x(en);
        s.crot_left(&[],&ring,by,pool);
    };
    let mut prev=320;
    for (k,j,neg) in [(0,256,false),(64,32,true),(64,10,true),(64,6,false),
                      (64,4,true),(64,0,true),(0,32,true),(0,10,true),(0,6,false),
                      (0,4,true),(0,0,true)] {
        shift(e,prev-(k+j));
        let add=|s: &mut Emit| {
            if k==0 { terminal_slice(s,en,&u[..64],m,x,ov,guarded,pool); }
            else { terminal_upper(s,en,u,w,m,x,ov,guarded,er,span,pool); }
        };
        if neg { e.reverse(add); } else { add(e); }
        prev=k+j;
    }
}

// The enabled CTZ normalization shifted er zero bits out at the bottom,
// so the top er are zero. Reconstruct just the suffix for the length
// test, then restore it before using the modulus. Disabled rotations
// cancel even for a dirty shift register.
fn inject_digit(e: &mut Emit, en: u16, u: u16, dst: u16, w: &[u16], b: usize,
                er: &[u16], span: usize, clean: &[u16], pool: &[u16]) {
    let align = |s: &mut Emit| s.barrel_rot_left(&[], &w[b-span..], er, pool);
    align(e);
    e.ccx(en, u, dst);
    e.zero_test_hybrid(&[en, u], &w[b..], dst, clean, pool);
    e.reverse(align);
}

#[allow(clippy::too_many_arguments)]
fn emit_mul_p_mod_todd_sp(
    e: &mut Emit,
    en: u16,
    t_out: &[u16],
    w_lsb: &[u16],
    u_lsb: &[u16],
    e_min: usize,
    e_max: usize,
    e_rem: &[u16],
    ov: u16,
    ge: u16,
    sp_slice: &[u16],
    dpool: &[u16],
) {
    let n = w_lsb.len();
    let l_len = n - e_min;
    let t_odd = &w_lsb[e_min..n];
    let t_acc = &t_out[..l_len];

    // Bijective doubling `t_acc <- (2 * t_acc) mod t_odd` when `en == 1` (`t_odd` is ODD!).
    let double_mod = |e: &mut Emit| {
        for &q in t_acc {
            e.cswap(&[en], q, ov, dpool);
        }
        compare_sub_digit(e,en,t_odd,t_acc,ov,ge,false,dpool);
        e.ccx(en, t_acc[0], ge);
    };
    let half_mod = |e: &mut Emit| {
        e.reverse(double_mod);
    };

    // Bijective negation `if en && t_acc != 0: t_acc <- t_odd - t_acc` (uses `ge` clean `0`, ~800 CCX!).
    let neg_mod = |e: &mut Emit| {
        e.cx(en, ge);
        if !sp_slice.is_empty() {
            e.zero_test_hybrid(&[en], t_acc, ge, sp_slice, dpool);
        } else {
            e.zero_test(&[en], t_acc, ge, dpool);
        }
        for &q in t_odd { e.x(q); }
        e.cadd_mod(&[ge], t_odd, t_acc, dpool);
        for &q in t_odd { e.x(q); }
        for &q in t_acc { e.cx(ge, q); }
        if !sp_slice.is_empty() {
            e.zero_test_hybrid(&[en], t_acc, ge, sp_slice, dpool);
        } else {
            e.zero_test(&[en], t_acc, ge, dpool);
        }
        e.cx(en, ge);
    };

    // `S_add` (`t_acc <- (2^n * t_acc + u_signed) mod t_odd`) using fused `double_plus_bit_mod` (`765` CCX/bit!):
    let emit_s_add = |e: &mut Emit| {
        for b in (0..n).rev() {
            for &q in t_acc { e.cswap(&[en], q, ov, dpool); }
            if b < 100 {
                e.ccx(en, u_lsb[b], t_acc[0]);
                compare_sub_digit(e,en,t_odd,t_acc,ov,ge,false,dpool);
                e.ccx(en, t_acc[0], ge);
                e.ccx(en, u_lsb[b], ge);
            } else {
                // `b in 100..n`: toggle `u_eff = en & u_lsb[b] & [b < j]`.
                let inject = |s: &mut Emit, dst| {
                    inject_digit(s, en, u_lsb[b], dst, w_lsb, b, e_rem, e_max-e_min, sp_slice, dpool);
                };
                inject(e, t_acc[0]);
                compare_sub_digit(e,en,t_odd,t_acc,ov,ge,false,dpool);
                e.ccx(en, t_acc[0], ge);
                inject(e, ge);
            }
        }
    };
    let emit_s = |e: &mut Emit, is_sub: bool| {
        if is_sub { neg_mod(e); }
        emit_s_add(e);
        if is_sub { neg_mod(e); }
    };

    // Exact NAF sequence for `P_secp256k1 = 2^{256} - 2^{32} - 2^{10} + 2^6 - 2^4 - 1`:
    emit_s(e, false);
    for _ in 0..(224 - n) { double_mod(e); }
    emit_s(e, true);
    for _ in 0..(n - 22) { half_mod(e); }
    emit_s(e, true);
    for _ in 0..(n - 4) { half_mod(e); }
    emit_s(e, false);
    for _ in 0..(n - 2) { half_mod(e); }
    emit_s(e, true);
    for _ in 0..(n - 4) { half_mod(e); }
    emit_s(e, true);
}

/// Helper: CRT lift from `t_out = (P * u_signed) mod T_odd` to `t_out = (P * u_signed) mod (2^e * T_odd)`
/// for `e in e_min..=e_max` (`1 <= e_min <= e_max <= 31`).
fn emit_crt_lift_2e(
    e: &mut Emit,
    en: u16,
    t_out: &[u16],
    w_lsb: &[u16],
    u_lsb: &[u16],
    e_min: usize,
    e_max: usize,
    e_rem: &[u16],
    ov: u16,
    ge: u16,
    dpool: &[u16],
) {
    let n = w_lsb.len();
    let l_len = n - e_min;
    let t_odd = &w_lsb[e_min..n];
    emit_mul_neg977_mod2w(e, en, &u_lsb[..e_max], dpool);

    for i in 0..e_max {
        if i < e_min {
            // `i < e` unconditionally when `en == 1`; `(t_out >> i) + T_odd` can reach `2^L` -> carry into `t_out[i + l_len]`!
            e.ccx(en, t_out[i], ov);
            e.ccx(en, u_lsb[i], ov);
            e.cadd_cout(&[ov], t_odd, &t_out[i..i + l_len], t_out[i + l_len], dpool);
            // Uncompute `ov = en & [(t_out[i + l_len] || t_out[i..i + l_len]) >= t_odd]`:
            e.cx(en, ov);
            e.x(t_out[i + l_len]);
            e.clt(&[en, t_out[i + l_len]], &t_out[i..i + l_len], t_odd, ov, dpool);
            e.x(t_out[i + l_len]);
        } else {
            // `i >= e_min`: active iff `en == 1 && e_rem >= (i - e_min + 1)` -> store `step_en` into `ge`!
            let nb = e_rem.len();
            let compute_step_en = |e: &mut Emit| {
                let mut cc = Vec::with_capacity(1 + nb);
                for er in (i - e_min + 1)..=(e_max - e_min) {
                    for bit in 0..nb {
                        if (er >> bit) & 1 == 0 { e.x(e_rem[bit]); }
                    }
                    cc.clear();
                    cc.push(en);
                    cc.extend_from_slice(e_rem);
                    e.mcx_dirty(&cc, ge, dpool);
                    for bit in 0..nb {
                        if (er >> bit) & 1 == 0 { e.x(e_rem[bit]); }
                    }
                }
            };
            let rem_len = n - i;
            compute_step_en(e);
            e.ccx(ge, t_out[i], ov);
            e.ccx(ge, u_lsb[i], ov);
            e.cadd_mod(&[ov], &t_odd[..rem_len], &t_out[i..n], dpool);
            e.cx(ge, ov);
            e.clt(&[ge], &t_out[i..n], &t_odd[..rem_len], ov, dpool);
            compute_step_en(e);
        }
    }

    e.reverse(|e| emit_mul_neg977_mod2w(e, en, &u_lsb[..e_max], dpool));
}

/// Clean-room domain-exact `emit_t_final_n256` (`0` `Hmr`, `max_q <= 626`, domain `bl(T_final) >= 100 && ctz(T_final) <= 31`):
/// Computes `t_final = (P_secp256k1 * r_final^{-1}) mod T_final` into `t_out = p.t_reg(127)` using hybrid
/// `walkgen(Inner, real=6)` forward (`6.24M` CCX, using `t_out[0..7]` while clean) +
/// `relay(back=true, alt_dirty=true)` reverse (`16.36M` CCX, using `0` bits of `t_out`!).
pub fn emit_t_final_n256(e: &mut Emit, p: &WalkParams) {
    assert_eq!(p.n, 256);
    assert_eq!(p.r_lim, 129);
    assert_eq!(p.v_lim, 127);
    let n = 127usize;
    let r_reg = &p.r_lanes[..129];
    let t_big = &p.v_lanes[..127];
    let t_out = p.t_reg(127);
    let h = p.h_lanes;
    let dpool = &p.p_lanes;

    // Step 1: `divmod_loop` (`sh = 0..=27`, `j = 127 - sh in 100..=127`):
    //   `r_reg[0..129] -> r_0 = r_final mod T_final` in `r_reg[0..127]`,
    //   `q_0` packed into `[h[0], r_reg[127], r_reg[128], t_out[j..127]]`.
    let divmod_loop = |e: &mut Emit| {
        for sh in 0..=27usize {
            let j = 127 - sh;
            let toggle_en_sh = |e: &mut Emit| {
                for &q in &t_big[j..127] { e.x(q); }
                e.mcx_dirty(&t_big[j - 1..127], h[4], dpool);
                for &q in &t_big[j..127] { e.x(q); }
            };
            toggle_en_sh(e);
            // Top bit `s = 129 - j = 2 + sh`: `win = r_reg[s..129]` (len `j`), quotient bit -> `h[0]`.
            let s_top = 129 - j;
            let win_top = &r_reg[s_top..129];
            e.cx(h[4], h[0]);
            e.clt(&[h[4]], win_top, &t_big[..j], h[0], dpool);
            e.csub_mod(&[h[4], h[0]], &t_big[..j], win_top, dpool);
            // Lower bits `s = 128 - j` down to `0`: `win = r_reg[s..s + j + 1]` (len `j + 1`).
            for s in (0..s_top).rev() {
                let win = &r_reg[s..s + j + 1];
                e.cx(h[4], h[1]);
                e.x(win[j]);
                e.clt(&[h[4], win[j]], &win[..j], &t_big[..j], h[1], dpool);
                e.x(win[j]);
                e.csub_cout(&[h[1]], &t_big[..j], &win[..j], win[j], dpool);
                let dst = if s + j >= 127 { r_reg[s + j] } else { t_out[s + j] };
                e.cswap(&[h[4]], h[1], dst, dpool);
            }
            toggle_en_sh(e);
        }
    };
    divmod_loop(e);

    // Step 2: `fwd = prelude + walkgen(Inner { real: 6 }) + X(sign)` (`6.24M` CCX, uses `t_out[0..7]` clean!).
    let mut l_vec: Vec<i32> = t_big.iter().map(|&q| q as i32).collect();
    l_vec.push(h[1] as i32);
    let mut r_vec: Vec<i32> = r_reg[..n].iter().map(|&q| q as i32).collect();
    r_vec.push(h[2] as i32);
    let loan_vec: Vec<i32> = dpool.iter().map(|&q| q as i32).collect();
    let sign_q = h[3];
    let fire_q = h[4];

    // Prelude (exact match to `relay.rs` lines 410-434):
    {
        let high = r_reg[n - 1];
        e.cx(high, sign_q);
        e.x(high);
        e.clt(&[high], &t_big[1..n], &r_reg[..n - 1], sign_q, dpool);
        e.x(high);
        for &q in t_big { e.x(q); }
        e.cadd_mod(&[sign_q], t_big, &r_reg[..n], dpool);
        for &q in t_big { e.x(q); }
        for &q in &r_reg[..n] { e.cx(sign_q, q); }
        e.x(h[2]);
    }
    let wg_cfg = walkgen::Cfg {
        n,
        kind: walkgen::Kind::Inner { real: 6 },
        tags: 7,
        l: l_vec.clone(),
        r: r_vec.clone(),
        loan: loan_vec.clone(),
        ws_tag: vec![
            t_out[0] as i32, t_out[1] as i32, t_out[2] as i32,
            t_out[3] as i32, t_out[4] as i32, t_out[5] as i32, -1,
        ],
        sign: sign_q as i32,
        fire: fire_q as i32,
        tst: t_out[6] as i32,
        aux: -1,
    };
    walkgen::run(&wg_cfg, &mut |row| {
        match row[0] {
            OP_X => e.x(row[1]),
            OP_CX => e.cx(row[1], row[2]),
            OP_CCX => e.ccx(row[1], row[2], row[3]),
            other => panic!("unexpected walkgen row kind {}", other),
        }
    }).expect("emit_t_final_n256: walkgen Inner real=6");
    e.x(sign_q);

    // Step 3: Extract `t_final = (P * (-1)^{sign} * u_pos) mod T_final` into `t_out[0..127]`.
    // At Step 2 exit:
    //   `u_lsb = [h[1], t_big[126], ..., t_big[1]]` = `u_pos < T_final < 2^j`
    //   `w_lsb = [h[2], r_reg[126], ..., r_reg[1]]` = `T_final < 2^j`
    //   `t_big[0] == 1`, `r_reg[0] == 0`, `h[3] == sign`, `h[4] == 0`.
    let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_vec[j] as u16).collect();
    let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_vec[j] as u16).collect();

    // Step 3a: Apply `sign` -> `u_lsb = u_signed = r_0^{-1} mod T_final` (`u_lsb[j..127]` remains `0`!).
    let apply_sign = |e: &mut Emit| {
        for &q in &w_lsb { e.x(q); }
        e.cadd_mod(&[sign_q], &w_lsb, &u_lsb, dpool);
        for &q in &w_lsb { e.x(q); }
        for &q in &u_lsb { e.cx(sign_q, q); }
    };
    apply_sign(e);

    // Step 3b: Park `q_hi` (`t_out[j..127]`) into `u_lsb[j..127]` (`sh = 1..=27`) so `t_out[0..127]` is 100% clean `0`!
    let park_q_hi = |e: &mut Emit| {
        for sh in 1..=27usize {
            let j = 127 - sh;
            let toggle_en_sh = |e: &mut Emit| {
                for &q in &w_lsb[j..127] { e.x(q); }
                e.mcx_dirty(&w_lsb[j - 1..127], h[4], dpool);
                for &q in &w_lsb[j..127] { e.x(q); }
            };
            toggle_en_sh(e);
            for i in j..127 {
                e.cswap(&[h[4]], t_out[i], u_lsb[i], dpool);
            }
            toggle_en_sh(e);
        }
    };
    park_q_hi(e);

    // Step 3c: Compute `t_final = (P * u_signed) mod T_final` across the 4 disjoint `e = ctz(T_final)` branches (`0..=31`):
    let ov = h[4];
    let ge = r_reg[0];
    let en_even = t_big[0]; // currently `1` -> flip to `0` for Branches 2..4, then restore to `1`!

    // Branch 1 (`e = 0`, `T_final` odd): `en = w_lsb[0]`!
    emit_mul_p_mod_todd(e, w_lsb[0], &t_out, &w_lsb, &u_lsb, 0, 0, &[], ov, ge, dpool);

    e.x(en_even); // `t_big[0]` is now clean `0`!

    // Branch 2 (`e = 1`): `en = [w_lsb[0] == 0 && w_lsb[1] == 1]`!
    {
        let toggle = |e: &mut Emit| {
            e.x(w_lsb[0]);
            e.ccx(w_lsb[0], w_lsb[1], en_even);
            e.x(w_lsb[0]);
        };
        toggle(e);
        emit_mul_p_mod_todd(e, en_even, &t_out, &w_lsb, &u_lsb, 1, 1, &[], ov, ge, dpool);
        emit_crt_lift_2e(e, en_even, &t_out, &w_lsb, &u_lsb, 1, 1, &[], ov, ge, dpool);
        toggle(e);
    }

    // Branch 3 (`e = 2..=5`): `en = [w_lsb[0..2] == 0] ^ [w_lsb[0..6] == 0]`, `e_rem` (`2` bits) in `w_lsb[0..2]`!
    {
        let toggle = |e: &mut Emit| {
            e.zero_test(&[], &w_lsb[..2], en_even, dpool);
            e.zero_test(&[], &w_lsb[..6], en_even, dpool);
        };
        toggle(e);
        e.ctz_and_norm_right(&[en_even], &w_lsb[2..127], &w_lsb[..2], dpool);
        emit_mul_p_mod_todd(e, en_even, &t_out, &w_lsb, &u_lsb, 2, 5, &w_lsb[..2], ov, ge, dpool);
        emit_crt_lift_2e(e, en_even, &t_out, &w_lsb, &u_lsb, 2, 5, &w_lsb[..2], ov, ge, dpool);
        e.un_ctz_and_norm_right(&[en_even], &w_lsb[2..127], &w_lsb[..2], dpool);
        toggle(e);
    }

    // Branch 4 (`e = 6..=31`): `en = [w_lsb[0..6] == 0] ^ [w_lsb[0..32] == 0]`, `e_rem` (`5` bits) in `w_lsb[0..5]`!
    {
        let toggle = |e: &mut Emit| {
            e.zero_test(&[], &w_lsb[..6], en_even, dpool);
            e.zero_test(&[], &w_lsb[..32], en_even, dpool);
        };
        toggle(e);
        e.ctz_and_norm_right(&[en_even], &w_lsb[6..127], &w_lsb[..5], dpool);
        emit_mul_p_mod_todd(e, en_even, &t_out, &w_lsb, &u_lsb, 6, 31, &w_lsb[..5], ov, ge, dpool);
        emit_crt_lift_2e(e, en_even, &t_out, &w_lsb, &u_lsb, 6, 31, &w_lsb[..5], ov, ge, dpool);
        e.un_ctz_and_norm_right(&[en_even], &w_lsb[6..127], &w_lsb[..5], dpool);
        toggle(e);
    }

    e.x(en_even); // Restore `t_big[0] == 1`!

    // Step 3d & 3e: Un-park `q_hi` back to `t_out[j..127]` and un-apply `sign` -> restores `u_lsb = u_pos`!
    park_q_hi(e);
    e.reverse(apply_sign);

    // Step 4: `rev = relay::emit_stream_opt(back = true, spare = false, alt_dirty = true)` (`16.36M` CCX, 0 `t_out` touches!).
    let rel_cfg = relay::SignedRelayCfg {
        n,
        l: l_vec,
        r: r_vec,
        loan: loan_vec,
        fire: fire_q as i32,
        sign: Some(sign_q as i32),
        back: true,
        all_gcd: false,
        normalize_pos: false,
    };
    relay::emit_stream_opt(&rel_cfg, false, true, |kind, a, b, t| {
        match kind {
            0 => e.x(t),
            1 => e.cx(b, t),
            _ => e.ccx(a, b, t),
        }
    }).expect("emit_t_final_n256: relay rev");

    // Step 5: Exact reverse of `divmod_loop` -> restores `r_reg[0..129] = r_final`, clears `h[0]` and `t_out[j..127]`!
    e.reverse(divmod_loop);
}

/// Complete coupled `W1` core (`k = 0 .. v_lim`, followed by `Hmr` erasure of `t_final` into `b_t_final`)!
/// Entry: `r_lanes[0..n] = u`, `v_lanes[0] = 1`, `v_lanes[1..v_lim] = 0`, `sig_lane = 0`, `h_lanes = 0`.
/// Exit:  `r_lanes[0..r_lim] = r_final`, `r_lanes[r_lim..n] = 0`, `v_lanes[0..v_lim] = T_final`,
///        `sig_lane = sig_final`, `h_lanes = 0`.
pub fn emit_w1_core(e: &mut Emit, p: &WalkParams, cfg: WalkConfig) {
    emit_w1_level_0(e, p);
    for k in 1..p.v_lim {
        if k >= 2 && k <= cfg.k_fast_w1 {
            emit_w1_level_fast(e, p, k, cfg);
        } else {
            emit_w1_level_exact(e, p, k, cfg);
        }
    }
    // Erase `t_final` (`r_lanes[r_lim..n]` reversed) into `b_t_final[0..v_lim]`!
    let t_fin = p.t_reg(p.v_lim);
    for (j, &q) in t_fin.iter().enumerate() {
        e.hmr(q, p.b_t_final(j));
    }
}

/// Complete coupled `W2` core (`emit_t_final` + repay `b_t_final`, then `k = v_lim - 1` down to `0`)!
/// Entry: `r_lanes[0..r_lim] = r_final`, `r_lanes[r_lim..n] = 0`, `v_lanes[0..v_lim] = T_final`,
///        `sig_lane = sig_final`, `h_lanes = 0`.
/// Exit:  `r_lanes[0..n] = u`, `v_lanes[0] = 1`, `v_lanes[1..v_lim] = 0`, `sig_lane = 0`, `h_lanes = 0`,
///        ALL private classical bits cleared via `BitStore0`!
pub fn emit_w2_core(e: &mut Emit, p: &WalkParams, cfg: WalkConfig) {
    if p.n == 16 {
        emit_t_final_n16(e, p);
    } else {
        emit_t_final_n256(e, p);
    }
    // Repay & clear all `v_lim` `b_t_final` bits!
    let t_fin = p.t_reg(p.v_lim);
    for (j, &q) in t_fin.iter().enumerate() {
        e.z_c(q, p.b_t_final(j));
        e.bstore0(p.b_t_final(j));
    }
    for k in (1..p.v_lim).rev() {
        if k >= 2 && k <= cfg.k_fast_w2 {
            emit_w2_level_fast(e, p, k, cfg);
        } else {
            emit_w2_level_exact(e, p, k, cfg);
        }
    }
    emit_w2_level_0(e, p);
}

/// Exact 16-bit `+977` carry toggle: `dst ^= [reg16 + 977 >= 2^16] == [reg16 >= 64559]` (~32 CCX, 0 Hmr).
pub fn toggle_carry16_977(e: &mut Emit, reg16: &[u16], dst: u16, anc16: &[u16], dpool: &[u16]) {
    const THRESH: u16 = 64559; // 65536 - 977 = 0xFC2F
    assert_eq!(reg16.len(), 16);
    assert_eq!(anc16.len(), 16);
    for i in 0..16 {
        if (THRESH >> i) & 1 == 1 {
            e.x(anc16[i]);
        }
    }
    e.cge(&[], reg16, anc16, dst, dpool);
    for i in 0..16 {
        if (THRESH >> i) & 1 == 1 {
            e.x(anc16[i]);
        }
    }
}

/// Exact reverse-order uncomputation of ALL 15 propagated 16-bit chunk carries
/// `carries[k] = carry_out_chunk_k(w + 2^32 + 977)` (`k = 0..15`, `q532..=q546`) left live at `Patch(0)` exit.
/// Uses `15` clean scratch qubits `tmp[0..15]` (`q516..=q530`, strictly disjoint from `w` and `carries`),
/// `463` CCX + `26` CX = `489` pure-NCT ops, `0` Hmr, `max_q <= 546`.
///
/// Uncomputes in reverse order `k = 14, 13, ..., 0` so `carries[k - 1]` is still live when uncomputing `carries[k]`.
pub fn uncompute_patch0_carries_977(e: &mut Emit, w: &[u16], carries: &[u16], tmp: &[u16]) {
    assert_eq!(w.len(), 256);
    assert_eq!(carries.len(), 15);
    assert_eq!(tmp.len(), 15);

    // Chunks k = 14 down to 3 (bits 16k..16k+16): constant chunk = 0 => carry_out = carries[k-1] & AND(w[16k..16k+16]).
    for k in (3..15usize).rev() {
        let base = k * 16;
        e.ccx(w[base], carries[k - 1], tmp[0]);
        for j in 1..15 {
            e.ccx(w[base + j], tmp[j - 1], tmp[j]);
        }
        e.ccx(w[base + 15], tmp[14], carries[k]);
        for j in (1..15).rev() {
            e.ccx(w[base + j], tmp[j - 1], tmp[j]);
        }
        e.ccx(w[base], carries[k - 1], tmp[0]);
    }

    // Chunk k = 2 (bits 32..48): constant chunk = 1 (+2^32) => bit 32 carry = OR(w[32], carries[1]), bits 33..47 = 0.
    {
        let base = 32usize;
        e.ccx(w[base], carries[1], tmp[0]);
        e.cx(w[base], tmp[0]);
        e.cx(carries[1], tmp[0]);
        for j in 1..15 {
            e.ccx(w[base + j], tmp[j - 1], tmp[j]);
        }
        e.ccx(w[base + 15], tmp[14], carries[2]);
        for j in (1..15).rev() {
            e.ccx(w[base + j], tmp[j - 1], tmp[j]);
        }
        e.cx(carries[1], tmp[0]);
        e.cx(w[base], tmp[0]);
        e.ccx(w[base], carries[1], tmp[0]);
    }

    // Chunk k = 1 (bits 16..32): constant chunk = 0 => carry_out = carries[0] & AND(w[16..32]).
    {
        let base = 16usize;
        e.ccx(w[base], carries[0], tmp[0]);
        for j in 1..15 {
            e.ccx(w[base + j], tmp[j - 1], tmp[j]);
        }
        e.ccx(w[base + 15], tmp[14], carries[1]);
        for j in (1..15).rev() {
            e.ccx(w[base + j], tmp[j - 1], tmp[j]);
        }
        e.ccx(w[base], carries[0], tmp[0]);
    }

    // Chunk k = 0 (bits 0..16): constant chunk = 977 = 0x03D1 (bits 0, 4, 6, 7, 8, 9 set).
    {
        const C0: u16 = 977;
        // Bit 0 has constant bit 1 and carry-in 0 => carry out of bit 0 is w[0].
        e.cx(w[0], tmp[0]);
        for j in 1..15usize {
            e.ccx(w[j], tmp[j - 1], tmp[j]);
            if (C0 >> j) & 1 == 1 {
                e.cx(w[j], tmp[j]);
                e.cx(tmp[j - 1], tmp[j]);
            }
        }
        // Bit 15 has constant bit 0 => carry out of bit 15 is w[15] & tmp[14].
        e.ccx(w[15], tmp[14], carries[0]);
        for j in (1..15usize).rev() {
            if (C0 >> j) & 1 == 1 {
                e.cx(tmp[j - 1], tmp[j]);
                e.cx(w[j], tmp[j]);
            }
            e.ccx(w[j], tmp[j - 1], tmp[j]);
        }
        e.cx(w[0], tmp[0]);
    }
}

/// Complete standalone Layer-3 `Q = 627, e = 18` `W1` (`max_q <= 626`, runs inside `Patch(0)`'s open `PushCondition(768)` scope).
/// Entry (`1-in`): `q0..256 = u`, `q256..512 = w`, `q532 = carry16(w[0..16] + 977)`, `(512..627)\{532} = 0`.
/// Exit (`1-cut`): `q0..129 = r_final`, `B_V_LANES_E18_627 = |v_final|`, `q503 = sig_v`, `q256..494 = w_0`,
/// `132` clean `|0>` (`q129..256` + `H_LANES_627`), `18` `W1_ENTRY_HMR_E18` + private bits in `62552..=63999`.
pub fn emit_w1_e18_627(e: &mut Emit, cfg: WalkConfig) {
    let p = WalkParams::n256_e18_627();
    let w16: Vec<u16> = (256..272).collect();
    let anc16: Vec<u16> = (512..528).collect();
    let dp16: Vec<u16> = (533..565).collect();
    toggle_carry16_977(e, &w16, 532, &anc16, &dp16);
    for &(q, b) in &W1_ENTRY_HMR_E18 {
        e.hmr(q, b);
    }
    e.x(p.v_lanes[0]);
    emit_w1_core(e, &p, cfg);
}

/// Complete standalone Layer-3 `Q = 627, e = 18` `W2` (`max_q <= 626`, runs inside `Patch(0)`'s open `PushCondition(768)` scope).
/// Entry (`W2` pre-Hmr): `q0..129 = r_final`, `B_V_LANES_E18_627 = |v_final|`, `q503 = sig_v`, `q256..494 = λ_0`,
/// `q494..512 = λ[238..256]` (erased by `W2_ENTRY_HMR_E18`), `q129..256 + H_LANES_627 = 0`.
/// Exit (`7-cut`): `q0..256 = u`, `q256..494 = λ_0`, `q532 = carry16(u[0..16] + 977)`, `132` clean `|0>`,
/// ALL private bits in `62552..=63999` `BitStore0`-cleared!
pub fn emit_w2_e18_627(e: &mut Emit, cfg: WalkConfig) {
    let p = WalkParams::n256_e18_627();
    let u16_lo: Vec<u16> = (0..16).collect();
    let anc16: Vec<u16> = (512..528).collect();
    let dp16: Vec<u16> = (533..565).collect();
    for &(q, b) in &W2_ENTRY_HMR_E18 {
        e.hmr(q, b);
    }
    emit_w2_core(e, &p, cfg);
    e.x(p.v_lanes[0]);
    toggle_carry16_977(e, &u16_lo, 532, &anc16, &dp16);
}

/// Standalone `Q = 626, e = 19, Sym-(128, 128)` `t_final` Case B (`T_final[127] == 1, r_final < T_final`)
/// using STRICTLY 4 clean helpers `h[0..4]` (`max_q <= 625`, `0` Hmr, handles all `bl(t_final) == 128`!).
pub fn emit_t_final_sym128_lt(
    e: &mut Emit,
    r_reg: &[u16],   // 128 bits (`r_final < T_final < 2^128`)
    t_big: &[u16],   // 128 bits (`T_final`, `2^127 <= T_final < 2^128`)
    t_out: &[u16],   // 128 clean bits -> `t_final` (incl. `bl(t_final) == 128`!)
    h4: [u16; 4],    // EXACTLY 4 clean helpers!
    dpool: &[u16],   // 237 dirty passenger bits (`256..493`)
) {
    let n = 128usize;
    assert_eq!(r_reg.len(), n);
    assert_eq!(t_big.len(), n);
    assert_eq!(t_out.len(), n);
    let mut l_vec: Vec<i32> = t_big.iter().map(|&q| q as i32).collect();
    l_vec.push(h4[0] as i32);
    let mut r_vec: Vec<i32> = r_reg.iter().map(|&q| q as i32).collect();
    r_vec.push(h4[1] as i32);
    let loan_vec: Vec<i32> = dpool.iter().map(|&q| q as i32).collect();
    let sign_q = h4[2];
    let fire_q = h4[3];

    // Prelude (exact `relay.rs` prelude on `n = 128`):
    {
        let high = r_reg[n - 1];
        e.cx(high, sign_q);
        e.x(high);
        e.clt(&[high], &t_big[1..n], &r_reg[..n - 1], sign_q, dpool);
        e.x(high);
        for &q in t_big { e.x(q); }
        e.cadd_mod(&[sign_q], t_big, r_reg, dpool);
        for &q in t_big { e.x(q); }
        for &q in r_reg { e.cx(sign_q, q); }
        e.x(h4[1]);
    }
    let wg_cfg = walkgen::Cfg {
        n,
        kind: walkgen::Kind::Inner { real: 6 },
        tags: 7,
        l: l_vec.clone(),
        r: r_vec.clone(),
        loan: loan_vec.clone(),
        ws_tag: vec![
            t_out[0] as i32, t_out[1] as i32, t_out[2] as i32,
            t_out[3] as i32, t_out[4] as i32, t_out[5] as i32, -1,
        ],
        sign: sign_q as i32,
        fire: fire_q as i32,
        tst: t_out[6] as i32,
        aux: -1,
    };
    walkgen::run(&wg_cfg, &mut |row| match row[0] {
        OP_X => e.x(row[1]),
        OP_CX => e.cx(row[1], row[2]),
        OP_CCX => e.ccx(row[1], row[2], row[3]),
        other => panic!("unexpected walkgen row {}", other),
    }).expect("emit_t_final_sym128_lt: walkgen 128");
    e.x(sign_q);

    let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_vec[j] as u16).collect();
    let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_vec[j] as u16).collect();
    let apply_sign = |e: &mut Emit| {
        for &q in &w_lsb { e.x(q); }
        e.cadd_mod(&[sign_q], &w_lsb, &u_lsb, dpool);
        for &q in &w_lsb { e.x(q); }
        for &q in &u_lsb { e.cx(sign_q, q); }
    };
    apply_sign(e);

    let ov = h4[3];
    let ge = r_reg[0];
    let en_even = t_big[0];
    emit_mul_p_mod_todd(e, w_lsb[0], t_out, &w_lsb, &u_lsb, 0, 0, &[], ov, ge, dpool);
    e.x(en_even);
    {
        let toggle = |e: &mut Emit| {
            e.x(w_lsb[0]);
            e.ccx(w_lsb[0], w_lsb[1], en_even);
            e.x(w_lsb[0]);
        };
        toggle(e);
        emit_mul_p_mod_todd(e, en_even, t_out, &w_lsb, &u_lsb, 1, 1, &[], ov, ge, dpool);
        emit_crt_lift_2e(e, en_even, t_out, &w_lsb, &u_lsb, 1, 1, &[], ov, ge, dpool);
        toggle(e);
    }
    {
        let toggle = |e: &mut Emit| {
            e.zero_test(&[], &w_lsb[..2], en_even, dpool);
            e.zero_test(&[], &w_lsb[..6], en_even, dpool);
        };
        toggle(e);
        e.ctz_and_norm_right(&[en_even], &w_lsb[2..n], &w_lsb[..2], dpool);
        emit_mul_p_mod_todd(e, en_even, t_out, &w_lsb, &u_lsb, 2, 5, &w_lsb[..2], ov, ge, dpool);
        emit_crt_lift_2e(e, en_even, t_out, &w_lsb, &u_lsb, 2, 5, &w_lsb[..2], ov, ge, dpool);
        e.un_ctz_and_norm_right(&[en_even], &w_lsb[2..n], &w_lsb[..2], dpool);
        toggle(e);
    }
    {
        let toggle = |e: &mut Emit| {
            e.zero_test(&[], &w_lsb[..6], en_even, dpool);
            e.zero_test(&[], &w_lsb[..32], en_even, dpool);
        };
        toggle(e);
        e.ctz_and_norm_right(&[en_even], &w_lsb[6..n], &w_lsb[..5], dpool);
        emit_mul_p_mod_todd(e, en_even, t_out, &w_lsb, &u_lsb, 6, 31, &w_lsb[..5], ov, ge, dpool);
        emit_crt_lift_2e(e, en_even, t_out, &w_lsb, &u_lsb, 6, 31, &w_lsb[..5], ov, ge, dpool);
        e.un_ctz_and_norm_right(&[en_even], &w_lsb[6..n], &w_lsb[..5], dpool);
        toggle(e);
    }
    e.x(en_even);
    e.reverse(apply_sign);

    let rel_cfg = relay::SignedRelayCfg {
        n,
        l: l_vec,
        r: r_vec,
        loan: loan_vec,
        fire: fire_q as i32,
        sign: Some(sign_q as i32),
        back: true,
        all_gcd: false,
        normalize_pos: false,
    };
    relay::emit_stream_opt(&rel_cfg, false, true, |kind, a, b, t| match kind {
        0 => e.x(t),
        1 => e.cx(b, t),
        _ => e.ccx(a, b, t),
    }).expect("emit_t_final_sym128_lt: relay rev 128");
}

/// Private classical bit for Route (A) `Sym-(128, 128)` `emit_t_final_sym128` (`t_final[0]` erasure),
/// strictly inside Census-free `62552..=63999` and disjoint from `W1/W2` (`62552..=63182`) and `SYM128_K127_BITS`.
pub const SYM128_TFINAL_T0_BIT: u16 = 63188;

/// Alias-free unsigned comparator `tgt ^= all(ctrls) & [d_reg[0..128] < m_reg[0..m_len]]`
/// under precondition that whenever `all(ctrls) == 1`: `m_reg[0] == 1`, `m_reg[m_len..128] == 0`,
/// and if `m_top1` then `m_reg[m_len - 1] == 1`. Never touches `m_reg[0]`, `m_reg[m_len..128]`, or
/// (if `m_top1`) `m_reg[m_len - 1]`, allowing `ctrls` to contain those bits without aliasing.
#[allow(clippy::too_many_arguments)]
fn clt_odd_m_prefix(
    e: &mut Emit,
    ctrls: &[u16],
    d_reg: &[u16],
    m_reg: &[u16],
    m_len: usize,
    m_top1: bool,
    tgt: u16,
    dirty: &[u16],
) {
    assert_eq!(d_reg.len(), 128);
    assert_eq!(m_reg.len(), 128);
    let lim = if m_top1 { m_len - 1 } else { m_len };
    assert!(lim >= 2);
    let hi_d = &d_reg[m_len..128];
    e.xs(hi_d);
    let mut cc = Vec::with_capacity(ctrls.len() + hi_d.len() + 2);
    cc.extend_from_slice(ctrls);
    cc.extend_from_slice(hi_d);
    if m_top1 {
        // If `d_reg[m_len - 1] == 0` then `d_reg[0..m_len] < 2^{m_len - 1} <= m_reg[0..m_len]`.
        let d_top = d_reg[m_len - 1];
        e.x(d_top);
        cc.push(d_top);
        e.mcx_dirty(&cc, tgt, dirty);
        e.x(d_top);
        // Now `d_top` stays in `cc` (`d_reg[m_len - 1] == 1`): compare `d_reg[0..lim] < m_reg[0..lim]`.
    }
    // Knowing `m_reg[0] == 1`:
    //   - `d_reg[0] == 1`: `d_reg[1..lim] < m_reg[1..lim]`
    //   - `d_reg[0] == 0`: `d_reg[1..lim] <= m_reg[1..lim]` == `1 ^ (m_reg[1..lim] < d_reg[1..lim])`
    let d0 = d_reg[0];
    cc.push(d0);
    e.clt(&cc, &d_reg[1..lim], &m_reg[1..lim], tgt, dirty);
    e.x(d0);
    e.mcx_dirty(&cc, tgt, dirty);
    e.clt(&cc, &m_reg[1..lim], &d_reg[1..lim], tgt, dirty);
    e.x(d0);
    e.xs(hi_d);
}

/// Alias-free `tgt ^= all(ctrls) & [d_reg[0..128] >= m_reg[0..m_len]]` (same preconditions as `clt_odd_m_prefix`).
#[allow(clippy::too_many_arguments)]
fn cge_odd_m_prefix(
    e: &mut Emit,
    ctrls: &[u16],
    d_reg: &[u16],
    m_reg: &[u16],
    m_len: usize,
    m_top1: bool,
    tgt: u16,
    dirty: &[u16],
) {
    e.mcx_dirty(ctrls, tgt, dirty);
    clt_odd_m_prefix(e, ctrls, d_reg, m_reg, m_len, m_top1, tgt, dirty);
}

/// 1-clean-helper modular doubling: `if en: d_reg <- (2 * d_reg) mod m_reg`, where `m_reg` is odd (`m_reg[0] == 1`
/// whenever `en == 1`), `0 <= d_reg < m_reg`, and `h3` is the ONLY clean `|0>` helper (`d_reg[0]` serves as `ge`).
fn double_mod_1h_sp(
    e: &mut Emit,
    en: u16,
    d_reg: &[u16],
    m_reg: &[u16],
    h3: u16,
    sp_opt: Option<u16>,
    dirty: &[u16],
) {
    let n = d_reg.len();
    assert_eq!(n, m_reg.len());
    for &q in d_reg {
        e.cswap(&[en], q, h3, dirty);
    }
    e.ccx(en, h3, d_reg[0]);
    e.x(h3);
    if let Some(sp) = sp_opt {
        e.ccx(en, h3, sp);
        e.clt(&[sp], &m_reg[1..n], &d_reg[1..n], d_reg[0], dirty);
        e.ccx(en, h3, sp);
    } else {
        e.clt(&[en, h3], &m_reg[1..n], &d_reg[1..n], d_reg[0], dirty);
    }
    e.x(h3);
    // Subtract `ge * (m_reg[1..n] + 1)` from `(h3 || d_reg[1..n])` using 1's-complement add `~m_reg[1..n]`:
    e.ccx(en, d_reg[0], h3);
    e.xs(&m_reg[1..n]);
    if let Some(sp) = sp_opt {
        e.ccx(en, d_reg[0], sp);
        e.cadd_cout(&[sp], &m_reg[1..n], &d_reg[1..n], h3, dirty);
        e.ccx(en, d_reg[0], sp);
    } else {
        e.cadd_cout(&[en, d_reg[0]], &m_reg[1..n], &d_reg[1..n], h3, dirty);
    }
    e.xs(&m_reg[1..n]);
}

/// 1-clean-helper modular increment `if all(ctrls): d_reg <- (d_reg + 1) mod m_reg` (`0 <= d_reg < m_reg < 2^128`).
fn add_1_mod_1h(e: &mut Emit, ctrls: &[u16], d_reg: &[u16], m_reg: &[u16], h3: u16, dirty: &[u16]) {
    e.cinc_dirty(ctrls, d_reg, dirty);
    for i in 0..d_reg.len() {
        e.cx(m_reg[i], d_reg[i]);
    }
    e.zero_test(ctrls, d_reg, h3, dirty);
    for i in 0..d_reg.len() {
        e.cx(m_reg[i], d_reg[i]);
    }
    for i in 0..d_reg.len() {
        e.ccx(h3, m_reg[i], d_reg[i]);
    }
    e.zero_test(ctrls, d_reg, h3, dirty);
}

/// 1-clean-helper modular addition `if all(ctrls): d_reg <- (d_reg + (a_slice << a_off)) mod m_reg`
/// using the exact 4-step mod-2^128 disjoint-range identity (`0 <= d_reg < m_reg`, `0 <= (a_slice << a_off) < m_reg`,
/// `h3 == 0` clean helper, zero `cout_128`).
#[allow(clippy::too_many_arguments)]
fn add_mod_1h_slice_sp(
    e: &mut Emit,
    ctrls: &[u16],
    a_slice: &[u16],
    a_off: usize,
    d_reg: &[u16],
    m_reg: &[u16],
    m_len: usize,
    m_top1: bool,
    h3: u16,
    sp_opt: Option<u16>,
    base_pool: &[u16],
) {
    if let Some(sp) = sp_opt {
        if ctrls.len() >= 2 {
            let dp_sp = make_dirty(base_pool, &[], &[ctrls, &[h3, sp]]);
            e.mcx_hybrid(ctrls, sp, &[h3], &dp_sp);
            if m_len < 128 {
                e.xs(&m_reg[m_len..128]);
            }
            add_mod_1h_slice_sp(e, &[sp], a_slice, a_off, d_reg, m_reg, m_len, m_top1, h3, None, base_pool);
            if m_len < 128 {
                e.xs(&m_reg[m_len..128]);
            }
            e.mcx_hybrid(ctrls, sp, &[h3], &dp_sp);
            return;
        }
    }
    let a_end = a_off + a_slice.len();
    assert!(a_end < 128);
    let dp_add = make_dirty(base_pool, &[], &[ctrls, a_slice, d_reg, &[h3]]);
    let dp_m = make_dirty(base_pool, &[], &[ctrls, d_reg, m_reg, &[h3]]);
    let dp_a = make_dirty(base_pool, &[], &[ctrls, a_slice, d_reg, &[h3]]);

    // 1. Plain mod-2^128 add: `d_reg <- (d_reg + en * (a_slice << a_off)) mod 2^128` (`h3` is clean `0` temp!)
    if m_len < 128 && ctrls.len() >= 3 {
        // Conditionally-clean carry-out: when h3 = all(ctrls) == 1, un-inverted m_reg[127] == 0;
        // when h3 == 0, both cadd_cout_with_mid(&[h3], ..) and cinc_dirty(&[h3, m_reg[127]], ..) are identities.
        let dp_c1 = make_dirty(base_pool, &[], &[a_slice, d_reg, &[h3, m_reg[127]]]);
        e.mcx_dirty(ctrls, h3, &dp_add);
        e.xs(&m_reg[m_len..128]);
        e.cadd_cout_with_mid(&[h3], a_slice, &d_reg[a_off..a_end], m_reg[127], &dp_c1, |e| {
            e.cinc_dirty(&[h3, m_reg[127]], &d_reg[a_end..128], &dp_c1);
        });
        e.xs(&m_reg[m_len..128]);
        e.mcx_dirty(ctrls, h3, &dp_add);
    } else {
        e.cadd_asym(ctrls, a_slice, &d_reg[a_off..128], h3, &dp_add);
    }

    // 2. Exact disjoint wrap flag: `h3 = en & ([d_reg >= m_reg] ^ [d_reg < (a_slice << a_off)])`
    cge_odd_m_prefix(e, ctrls, d_reg, m_reg, m_len, m_top1, h3, &dp_m);
    let toggle_d_lt_a = |e: &mut Emit| {
        let hi_d = &d_reg[a_end..128];
        e.xs(hi_d);
        let mut cc = Vec::with_capacity(ctrls.len() + hi_d.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(hi_d);
        e.clt(&cc, &d_reg[a_off..a_end], a_slice, h3, &dp_a);
        e.xs(hi_d);
    };
    toggle_d_lt_a(e);

    // 3. Conditional wrap subtract: `d_reg <- (d_reg - h3 * m_reg) mod 2^128` (`1-ctrl` `&[h3]`).
    if m_len < 128 && ctrls.len() >= 2 {
        e.xs(&m_reg[m_len..128]);
    }
    e.csub_mod(&[h3], m_reg, d_reg, &dp_m);
    if m_len < 128 && ctrls.len() >= 2 {
        e.xs(&m_reg[m_len..128]);
    }

    // 4. Uncompute `h3 = en & [d_reg < (a_slice << a_off)]` -> `h3 == 0` clean!
    toggle_d_lt_a(e);
}

/// Fused 1-clean-helper modular addition for `r_hi = r_reg[99..j]` (`< 2^29 < M`) at `p = 198 + s` (`s in 0..29`):
/// `if en_odd & t_out[99 + s] & [99 + s < j]: d_reg <- (d_reg + r_reg[99..j]) mod m_reg`!
/// Replaces `28 - s` separate `cge + csub_mod + 130-ctrl clt` calls with ONE `cge/csub_mod` per `s` and a
/// 4-step dirty involution on `d_z = dp_rest[0]` for `[d_reg[29..128] == 0]`.
#[allow(clippy::too_many_arguments)]
fn add_rhi_mod_1h_s_sp(
    e: &mut Emit,
    s: usize,
    en_odd: u16,
    t_s: u16,
    r_reg: &[u16],
    d_reg: &[u16],
    m_reg: &[u16],
    h3: u16,
    sp_opt: Option<u16>,
    dp_rest: &[u16],
    base_pool: &[u16],
) {
    let n = 128usize;
    let pos_s = 99 + s;
    if let Some(sp) = sp_opt {
        e.ccx(en_odd, t_s, sp);
    }
    let c_ts_v: Vec<u16> = if let Some(sp) = sp_opt { vec![sp] } else { vec![en_odd, t_s] };
    let c_ts = c_ts_v.as_slice();
    let dp_add = make_dirty(base_pool, &[], &[c_ts, &[en_odd, t_s], &r_reg[99..n], d_reg, &m_reg[99..n], &[h3]]);
    let dp_c1 = make_dirty(base_pool, &[], &[c_ts, &[en_odd, t_s], &r_reg[99..n], d_reg, &[h3, m_reg[127]]]);
    let dp_m = make_dirty(base_pool, &[], &[c_ts, &[en_odd, t_s], d_reg, m_reg, &[h3]]);

    // 1. Plain mod-2^128 add: `d_reg <- (d_reg + en_s * r_reg[99..j]) mod 2^128` (`h3` is clean `0` temp!)
    e.cadd_asym(c_ts, &r_reg[99..n], d_reg, h3, &dp_add);
    if pos_s >= 100 {
        e.xs(&m_reg[pos_s..n]);
        let mut c_hi = Vec::with_capacity(c_ts.len() + (n - pos_s));
        c_hi.extend_from_slice(c_ts);
        c_hi.extend_from_slice(&m_reg[pos_s..n]);
        if pos_s <= 126 {
            e.mcx_dirty(&c_hi, h3, &dp_add);
            e.xs(&m_reg[pos_s..n]);
            e.reverse(|e| {
                e.cadd_cout_with_mid(&[h3], &r_reg[99..n], &d_reg[0..29], m_reg[127], &dp_c1, |e| {
                    e.cinc_dirty(&[h3, m_reg[127]], &d_reg[29..n], &dp_c1);
                });
            });
            e.xs(&m_reg[pos_s..n]);
            e.mcx_dirty(&c_hi, h3, &dp_add);
        } else {
            e.csub_asym(&c_hi, &r_reg[99..n], d_reg, h3, &dp_add);
        }
        e.xs(&m_reg[pos_s..n]);
    }
    for sh in 1..=(28 - s) {
        let j = n - sh;
        let off = j - 99;
        e.xs(&m_reg[j..n]);
        let mut c_sh = Vec::with_capacity(c_ts.len() + 1 + sh);
        c_sh.extend_from_slice(c_ts);
        c_sh.extend_from_slice(&m_reg[j - 1..n]);
        if sh >= 8 {
            e.mcx_dirty(&c_sh, h3, &dp_add);
            e.xs(&m_reg[j..n]);
            e.reverse(|e| {
                e.cadd_cout_with_mid(&[h3], &r_reg[j..n], &d_reg[off..off + sh], m_reg[127], &dp_c1, |e| {
                    e.cinc_dirty(&[h3, m_reg[127]], &d_reg[off + sh..n], &dp_c1);
                });
            });
            e.xs(&m_reg[j..n]);
            e.mcx_dirty(&c_sh, h3, &dp_add);
        } else {
            e.csub_asym(&c_sh, &r_reg[j..n], &d_reg[off..n], h3, &dp_add);
        }
        e.xs(&m_reg[j..n]);
    }

    // 2. Exact disjoint wrap flag: `h3 = en_s & ([d_reg >= m_reg] ^ [d_reg < r_reg[99..j]])`
    cge_odd_m_prefix(e, c_ts, d_reg, m_reg, n, false, h3, &dp_m);
    if pos_s >= 100 {
        e.xs(&m_reg[pos_s..n]);
        let mut c_hi = Vec::with_capacity(c_ts.len() + (n - pos_s));
        c_hi.extend_from_slice(c_ts);
        c_hi.extend_from_slice(&m_reg[pos_s..n]);
        cge_odd_m_prefix(e, &c_hi, d_reg, m_reg, pos_s, false, h3, &dp_m);
        e.xs(&m_reg[pos_s..n]);
    }

    let d_z = dp_rest[0];
    let dp_z = make_dirty(base_pool, &[], &[c_ts, &[en_odd, t_s], d_reg, &[d_z, h3]]);
    let dp_leaf = make_dirty(base_pool, &[], &[c_ts, &[en_odd, t_s], &d_reg[0..29], &r_reg[99..n], &m_reg[99..n], &[d_z, h3]]);
    let toggle_d_lt_rhi = |e: &mut Emit| {
        let leaf = |e: &mut Emit| {
            for sh in 0..=(28 - s) {
                let j = n - sh;
                let off = j - 99;
                e.xs(&m_reg[j..n]);
                e.xs(&d_reg[off..29]);
                let mut cc = Vec::with_capacity(2 * sh + 2);
                cc.push(d_z);
                cc.extend_from_slice(&m_reg[j - 1..n]);
                cc.extend_from_slice(&d_reg[off..29]);
                e.clt(&cc, &d_reg[0..off], &r_reg[99..j], h3, &dp_leaf);
                e.xs(&d_reg[off..29]);
                e.xs(&m_reg[j..n]);
            }
        };
        let toggle_dz = |e: &mut Emit| {
            e.zero_test(c_ts, &d_reg[29..n], d_z, &dp_z);
        };
        leaf(e);
        toggle_dz(e);
        leaf(e);
        toggle_dz(e);
    };
    toggle_d_lt_rhi(e);

    // 3. Single conditional wrap subtract per `s`: `d_reg <- (d_reg - h3 * m_reg) mod 2^128`
    e.csub_mod(&[h3], m_reg, d_reg, &dp_m);

    // 4. Uncompute `h3 = en_s & [d_reg < r_reg[99..j]]` -> `h3 == 0` clean!
    toggle_d_lt_rhi(e);
    if let Some(sp) = sp_opt {
        e.ccx(en_odd, t_s, sp);
    }
}

/// Route (A) 100% exact `0`-failure `Q = 626, e = 19, Sym-(128, 128)` `emit_t_final_sym128`:
/// Computes `t_out = (P_secp256k1 * r_final^{-1}) mod T_final` for ALL `bl(T_final) in 100..=128`,
/// `ctz(T_final) <= 31`, `1 <= r_final < 2^128` (`gcd(r_final, T_final) == 1`), including `q_top == 1`,
/// `T_final[127] == 1 && r_final >= T_final`, and `bl(t_final) == 128`!
/// Uses strictly 4 clean helpers `h4` (`max_q <= 625`), `0` edits to `relay.rs`/`walkgen.rs`,
/// `+1 Hmr` on `t_out[0]` (`b_t0`, cleared via `BitStore0`), and 100% passenger-independent dirty-register
/// parity recovery of `t_final[0]`.
#[allow(clippy::too_many_arguments)]
pub fn emit_t_final_sym128(
    e: &mut Emit,
    r_reg: &[u16],  // 128 bits (`r_final`)
    t_big: &[u16],  // 128 bits (`T_final`)
    t_out: &[u16],  // 128 clean bits -> `t_final`
    h4: [u16; 4],   // STRICTLY 4 clean helpers!
    dpool: &[u16],  // 237 dirty passenger bits (`256..493`)
    b_t0: u16,      // 1 private classical bit (`SYM128_TFINAL_T0_BIT`), cleared via `BitStore0`
) {
    emit_t_final_sym128_ex(e, r_reg, t_big, t_out, h4, dpool, b_t0, false);
}

#[allow(clippy::too_many_arguments)]
pub fn emit_t_final_sym128_ex(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    h4: [u16; 4],
    dpool: &[u16],
    b_t0: u16,
    mutant_drop_repay: bool,
) {
    let n = 128usize;
    assert_eq!(r_reg.len(), n);
    assert_eq!(t_big.len(), n);
    assert_eq!(t_out.len(), n);
    assert!(dpool.len() >= 237);
    let [h0, h1, h2, h3] = h4;

    // Step 1: `divmod_loop` (`sh = 0..=28`, `j = 128 - sh in 100..=128`):
    //   `r_reg[0..128] -> r_0 = r_final mod T_final`,
    //   `q_top = q_0[sh]` -> `h0`, `q_0[0..sh]` -> `t_out[j..128]`, `t_out[0..j] = 0`, `h1 = h2 = h3 = 0`.
    let divmod_loop = |e: &mut Emit| {
        for sh in 0..=28usize {
            let j = n - sh;
            let toggle_en_sh = |e: &mut Emit| {
                e.xs(&t_big[j..n]);
                e.mcx_dirty(&t_big[j - 1..n], h3, dpool);
                e.xs(&t_big[j..n]);
            };
            toggle_en_sh(e);
            // Top quotient bit `s = sh`: `win_top = r_reg[sh..128]` (len `j`), quotient bit -> `h0`.
            let win_top = &r_reg[sh..n];
            e.cx(h3, h0);
            e.clt(&[h3], win_top, &t_big[..j], h0, dpool);
            e.csub_mod(&[h3, h0], &t_big[..j], win_top, dpool);
            // Lower quotient bits `s = sh - 1` down to `0`: `win = r_reg[s..s + j + 1]` (len `j + 1`).
            for s in (0..sh).rev() {
                let win = &r_reg[s..s + j + 1];
                e.cx(h3, h1);
                e.x(win[j]);
                e.clt(&[h3, win[j]], &win[..j], &t_big[..j], h1, dpool);
                e.x(win[j]);
                e.csub_cout(&[h1], &t_big[..j], &win[..j], win[j], dpool);
                e.cswap(&[h3], h1, t_out[s + j], dpool);
            }
            toggle_en_sh(e);
        }
    };
    divmod_loop(e);

    // Step 2: Prelude + `walkgen(Inner { real: 6 })` + `X(sign_q)` on `n = 128` (`h0 = q_top` untouched!).
    //   Clean `t_out[0..8]` hosts `ws_tag[0..6]`, `tst = t_out[6]`, and `sign_q = t_out[7]`.
    let mut l_vec: Vec<i32> = t_big.iter().map(|&q| q as i32).collect();
    l_vec.push(h1 as i32);
    let mut r_vec: Vec<i32> = r_reg.iter().map(|&q| q as i32).collect();
    r_vec.push(h2 as i32);
    let loan_vec: Vec<i32> = dpool.iter().map(|&q| q as i32).collect();
    let sign_q = t_out[7];
    let fire_fwd = h3;

    // Prelude: `sign_0 = [2 * r_0 > T_final]` into `sign_q`, `if sign_0: r_0 <- T_final - r_0`, `X(h2)`.
    {
        let high = r_reg[n - 1];
        e.cx(high, sign_q);
        e.x(high);
        e.clt(&[high], &t_big[1..n], &r_reg[..n - 1], sign_q, dpool);
        e.x(high);
        e.xs(t_big);
        e.cadd_mod(&[sign_q], t_big, r_reg, dpool);
        e.xs(t_big);
        for &q in r_reg {
            e.cx(sign_q, q);
        }
        e.x(h2);
    }
    let wg_cfg = walkgen::Cfg {
        n,
        kind: walkgen::Kind::Inner { real: 6 },
        tags: 7,
        l: l_vec.clone(),
        r: r_vec.clone(),
        loan: loan_vec.clone(),
        ws_tag: vec![
            t_out[0] as i32, t_out[1] as i32, t_out[2] as i32,
            t_out[3] as i32, t_out[4] as i32, t_out[5] as i32, -1,
        ],
        sign: sign_q as i32,
        fire: fire_fwd as i32,
        tst: t_out[6] as i32,
        aux: t_out[8] as i32,
    };
    walkgen::run_clean_spares(
        &wg_cfg,
        Some(t_out[9] as i32),
        Some(t_out[10] as i32),
        &mut |row| match row[0] {
            OP_X => e.x(row[1]),
            OP_CX => e.cx(row[1], row[2]),
            OP_CCX => e.ccx(row[1], row[2], row[3]),
            other => panic!("unexpected walkgen row {}", other),
        },
    )
    .expect("emit_t_final_sym128: walkgen 128");
    e.x(sign_q);

    // Step 3: Exact `t_final = (P * r_0^{-1}) mod T_final` into `t_out[0..j]` (`0 Hmr`):
    //   `u_lsb = u_pos` satisfies `1 <= u_pos < T_final / 2` for all `T_final > 2`,
    //   so after `apply_sign`, `[2 * u_signed > T_final] == sign_out` exactly!
    let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_vec[j] as u16).collect();
    let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_vec[j] as u16).collect();
    let apply_sign = |e: &mut Emit, sg: u16| {
        e.xs(&w_lsb);
        e.cadd_mod(&[sg], &w_lsb, &u_lsb, dpool);
        e.xs(&w_lsb);
        for &q in &u_lsb {
            e.cx(sg, q);
        }
    };
    let toggle_sign_from_usigned = |e: &mut Emit, sg: u16| {
        let high = u_lsb[n - 1];
        e.cx(high, sg);
        e.x(high);
        e.clt(&[high], &w_lsb[1..n], &u_lsb[..n - 1], sg, dpool);
        e.x(high);
    };
    // 3a: Apply `sign_out` and uncompute `t_out[7]` to clean `0` (`0 Hmr`)!
    apply_sign(e, sign_q);
    toggle_sign_from_usigned(e, sign_q);

    // 3b: Park `q_0[0..sh]` (`t_out[j..128]`) into `u_lsb[j..128]` -> `t_out[0..128] == 0` clean!
    let park_q_hi = |e: &mut Emit| {
        for sh in 1..=28usize {
            let j = n - sh;
            let toggle_en_sh = |e: &mut Emit| {
                e.xs(&w_lsb[j..n]);
                e.mcx_hybrid(&w_lsb[j - 1..n], h3, &[r_reg[0]], dpool);
                e.xs(&w_lsb[j..n]);
            };
            toggle_en_sh(e);
            for i in j..n {
                e.cswap(&[h3], t_out[i], u_lsb[i], dpool);
            }
            toggle_en_sh(e);
        }
    };
    park_q_hi(e);

    // 3c: Compute `t_final = (P * u_signed) mod T_final` across the 4 disjoint `ctz(T_final)` branches (`0..=31`):
    //     The 4 branches are mutually exclusive and commute exactly. Running ctz 6..=31 first exposes
    //     t_out[122..128] (6 clean |0> spares on all inputs); running ctz 0 last inside e.x(en_even)
    //     exposes en_even = t_big[0] (clean |0> on all inputs).
    let ov = h3;
    let ge = r_reg[0];
    let en_even = t_big[0];
    e.x(en_even);
    {
        e.zero_test_hybrid(&[], &w_lsb[..6], en_even, &t_out[122..128], dpool);
        e.zero_test_hybrid(&[], &w_lsb[..32], en_even, &t_out[122..128], dpool);
        e.ctz_and_norm_right(&[en_even], &w_lsb[6..n], &w_lsb[..5], dpool);
        emit_mul_p_mod_todd_sp(e, en_even, t_out, &w_lsb, &u_lsb, 6, 31, &w_lsb[..5], ov, ge, &t_out[122..128], dpool);
        emit_crt_lift_2e(e, en_even, t_out, &w_lsb, &u_lsb, 6, 31, &w_lsb[..5], ov, ge, dpool);
        e.un_ctz_and_norm_right(&[en_even], &w_lsb[6..n], &w_lsb[..5], dpool);
        e.zero_test(&[], &w_lsb[..6], en_even, dpool);
        e.zero_test(&[], &w_lsb[..32], en_even, dpool);
    }
    {
        let toggle = |e: &mut Emit| {
            e.zero_test(&[], &w_lsb[..2], en_even, dpool);
            e.zero_test(&[], &w_lsb[..6], en_even, dpool);
        };
        toggle(e);
        e.ctz_and_norm_right(&[en_even], &w_lsb[2..n], &w_lsb[..2], dpool);
        emit_mul_p_mod_todd_sp(e, en_even, t_out, &w_lsb, &u_lsb, 2, 5, &w_lsb[..2], ov, ge, &[], dpool);
        emit_crt_lift_2e(e, en_even, t_out, &w_lsb, &u_lsb, 2, 5, &w_lsb[..2], ov, ge, dpool);
        e.un_ctz_and_norm_right(&[en_even], &w_lsb[2..n], &w_lsb[..2], dpool);
        toggle(e);
    }
    {
        let toggle = |e: &mut Emit| {
            e.x(w_lsb[0]);
            e.ccx(w_lsb[0], w_lsb[1], en_even);
            e.x(w_lsb[0]);
        };
        toggle(e);
        emit_mul_p_mod_todd_sp(e, en_even, t_out, &w_lsb, &u_lsb, 1, 1, &[], ov, ge, &[], dpool);
        emit_crt_lift_2e(e, en_even, t_out, &w_lsb, &u_lsb, 1, 1, &[], ov, ge, dpool);
        toggle(e);
    }
    emit_mul_p_mod_todd_sp(e, w_lsb[0], t_out, &w_lsb, &u_lsb, 0, 0, &[], ov, ge, &[en_even], dpool);
    e.x(en_even);

    // 3d: Unpark `q_0[0..sh]` back into `t_out[j..128]`.
    park_q_hi(e);

    // 3e: Recompute `sign_out` into `h3` and restore `u_lsb: u_signed -> u_pos`!
    toggle_sign_from_usigned(e, h3);
    e.reverse(|sub| apply_sign(sub, h3));

    // Step 4: `+1 Hmr` on `t_out[0]` (`b_t0`), park `q_top` (`h0`) into `t_out[0]`,
    //         and run SHIPPED `relay(sign = Some(h3), fire = h0, back = true)` (`0` edits to `relay.rs`, `max_q <= 625`)!
    e.hmr(t_out[0], b_t0);
    e.cswap(&[], h0, t_out[0], dpool);
    let rel_cfg = relay::SignedRelayCfg {
        n,
        l: l_vec,
        r: r_vec,
        loan: loan_vec,
        fire: h0 as i32,
        sign: Some(h3 as i32),
        back: true,
        all_gcd: false,
        normalize_pos: false,
    };
    relay::emit_stream_opt(&rel_cfg, false, true, |kind, a, b, t| match kind {
        0 => e.x(t),
        1 => e.cx(b, t),
        _ => e.ccx(a, b, t),
    })
    .expect("emit_t_final_sym128: relay rev 128");
    e.cswap(&[], h0, t_out[0], dpool);
    // Now: `t_big = T_final`, `r_reg = r_0`, `t_out[0] = 0`, `t_out[1..j] = t_final[1..j]`,
    //      `t_out[j..128] = q_0[0..sh]`, `h0 = q_top`, `h1 = h2 = h3 = 0`!

    // Step 5: Exact `0`-failure, 100% passenger-independent recovery of `t_final[0]` into `t_out[0]`:
    // 5b runs before 5a (5b is exact identity on all qubits when en_odd == 0), keeping t_out[0] clean |0>
    // throughout forward add_mod_full!
    let en_odd = t_big[0];

    // 5b: `T_final` odd (`en_odd == 1`): 1-helper dirty-register parity recovery using `d_reg = dpool[0..128]`!
    {
        let d_reg = &dpool[0..n];
        let dp_rest = &dpool[n..];
        let mut base_pool: Vec<u16> = Vec::with_capacity(dp_rest.len() + 99 + 98 + 98);
        base_pool.extend_from_slice(dp_rest);
        base_pool.extend_from_slice(&r_reg[0..99]);
        base_pool.extend_from_slice(&t_out[1..99]);
        base_pool.extend_from_slice(&t_big[1..99]);

        let toggle_en_sh_odd = |e: &mut Emit, sh: usize, tgt: u16| {
            let j = n - sh;
            e.xs(&t_big[j..n]);
            let mut cc = Vec::with_capacity(sh + 2);
            cc.push(en_odd);
            cc.extend_from_slice(&t_big[j - 1..n]);
            e.mcx_dirty(&cc, tgt, dp_rest);
            e.xs(&t_big[j..n]);
        };

        // 5b.1: Park `d_reg[j..128]` <-> `r_reg[j..128]` under `en_odd & [bl(T_final) == j]` (`sh = 1..=28`).
        let park_d_hi = |e: &mut Emit| {
            for sh in 1..=28usize {
                let j = n - sh;
                let toggle_hi = |e: &mut Emit| {
                    e.xs(&t_big[j..n]);
                    let mut cc = Vec::with_capacity(sh + 2);
                    cc.push(en_odd);
                    cc.extend_from_slice(&t_big[j - 1..n]);
                    e.mcx_hybrid(&cc, h3, &[h1, h2], dp_rest);
                    e.xs(&t_big[j..n]);
                };
                toggle_hi(e);
                for i in j..n {
                    e.cswap(&[h3], d_reg[i], r_reg[i], dp_rest);
                }
                toggle_hi(e);
            }
        };
        park_d_hi(e);

        // 5b.2: Reduce `d_reg` (`< 2^j <= 2*M`) into `[0, M)` with `h1 = en_odd & [d_reg >= M]`:
        cge_odd_m_prefix(e, &[en_odd], d_reg, t_big, n, false, h1, dp_rest);
        e.csub_mod(&[h1], t_big, d_reg, dp_rest);

        // 5b.3: Compute `h2 = en_odd & [d_reg + r_0 >= M]` (exact mod-2^128 disjoint-range check, `h3 == 0`!):
        let toggle_c_wrap = |e: &mut Emit| {
            let add_r0_mod2_128 = |e: &mut Emit| {
                e.cadd_asym(&[en_odd], &r_reg[0..99], d_reg, h3, dp_rest);
                e.cadd_mod(&[en_odd], &r_reg[99..n], &d_reg[99..n], dp_rest);
                for sh in 1..=28usize {
                    let j = n - sh;
                    toggle_en_sh_odd(e, sh, h3);
                    e.csub_mod(&[h3], &r_reg[j..n], &d_reg[j..n], dp_rest);
                    toggle_en_sh_odd(e, sh, h3);
                }
            };
            add_r0_mod2_128(e);
            cge_odd_m_prefix(e, &[en_odd], d_reg, t_big, n, false, h2, dp_rest);
            for sh in 0..=28usize {
                let j = n - sh;
                toggle_en_sh_odd(e, sh, h3);
                e.xs(&d_reg[j..n]);
                let mut cc = Vec::with_capacity(sh + 1);
                cc.push(h3);
                cc.extend_from_slice(&d_reg[j..n]);
                e.clt(&cc, &d_reg[..j], &r_reg[..j], h2, dp_rest);
                e.xs(&d_reg[j..n]);
                toggle_en_sh_odd(e, sh, h3);
            }
            e.reverse(add_r0_mod2_128);
        };
        toggle_c_wrap(e);

        // 5b.4: Single-pass 1-helper `AddMod_1h`: `d_reg -> (d_reg + P - r_0 * t_even) mod M = (d_reg + b * r_0) mod M`!
        //   Never reads or modifies `t_out[0]`, so `reverse(add_mod_full)` works identically after `t_out[0]` is updated!
        let add_mod_full_sp = |e: &mut Emit, sp_opt: Option<u16>| {
            let dp_1 = make_dirty(&base_pool, &[], &[&[en_odd, h3], d_reg, t_big]);
            for _ in 0..256 {
                e.reverse(|sub| double_mod_1h_sp(sub, en_odd, d_reg, t_big, h3, sp_opt, dp_rest));
            }
            add_1_mod_1h(e, &[en_odd], d_reg, t_big, h3, &dp_1); // +2^256
            for p in (0..256usize).rev() {
                double_mod_1h_sp(e, en_odd, d_reg, t_big, h3, sp_opt, dp_rest);
                if p == 32 || p == 10 || p == 4 || p == 0 {
                    e.reverse(|sub| add_1_mod_1h(sub, &[en_odd], d_reg, t_big, h3, &dp_1));
                } else if p == 6 {
                    add_1_mod_1h(e, &[en_odd], d_reg, t_big, h3, &dp_1);
                }

                // -2^198 * r_hi * t_hi (`p = 198 + s`, `s in 0..29`, `pos_s = 99 + s`, fused 1-csub per `s`!)
                if (198..=226).contains(&p) {
                    let s = p - 198;
                    let pos_s = 99 + s;
                    e.reverse(|sub| {
                        add_rhi_mod_1h_s_sp(sub, s, en_odd, t_out[pos_s], r_reg, d_reg, t_big, h3, sp_opt, dp_rest, &base_pool);
                    });
                }

                // -2^100 * r_hi * t_lo_shift (`p = 100 + s`, `s in 0..29`, `pos_s = 99 + s`, `t_lo_shift = t_out[1..99]`)
                if (100..=128).contains(&p) {
                    let s = p - 100;
                    let pos_s = 99 + s;
                    let c_rs = [en_odd, r_reg[pos_s]];
                    e.reverse(|sub| {
                        add_mod_1h_slice_sp(sub, &c_rs, &t_out[1..99], 0, d_reg, t_big, n, false, h3, sp_opt, &base_pool);
                    });
                    if pos_s >= 100 {
                        e.xs(&t_big[pos_s..n]);
                        let mut c_hi = Vec::with_capacity(2 + (n - pos_s));
                        c_hi.push(en_odd);
                        c_hi.push(r_reg[pos_s]);
                        c_hi.extend_from_slice(&t_big[pos_s..n]);
                        add_mod_1h_slice_sp(e, &c_hi, &t_out[1..99], 0, d_reg, t_big, pos_s, false, h3, sp_opt, &base_pool);
                        e.xs(&t_big[pos_s..n]);
                    }
                }

                // -r_lo * t_even (`p in 1..=127`, NEVER `p == 0`!)
                if (1..=127).contains(&p) {
                    let c_tp = [en_odd, t_out[p]];
                    e.reverse(|sub| {
                        add_mod_1h_slice_sp(sub, &c_tp, &r_reg[0..99], 0, d_reg, t_big, n, false, h3, sp_opt, &base_pool);
                    });
                    if p >= 100 {
                        e.xs(&t_big[p..n]);
                        let mut c_hi = Vec::with_capacity(2 + (n - p));
                        c_hi.push(en_odd);
                        c_hi.push(t_out[p]);
                        c_hi.extend_from_slice(&t_big[p..n]);
                        add_mod_1h_slice_sp(e, &c_hi, &r_reg[0..99], 0, d_reg, t_big, p, false, h3, sp_opt, &base_pool);
                        e.xs(&t_big[p..n]);
                    }
                }
            }
        };

        // Exact `ctz(r_0)` (when `!h2`) / `ctz(M ^ r_0)` (when `h2`) parity XOR into `t_out[0]`:
        let mut dp_ctz: Vec<u16> = Vec::with_capacity(dp_rest.len() + n - 1);
        dp_ctz.extend_from_slice(dp_rest);
        dp_ctz.extend_from_slice(&t_out[1..n]);
        let xor_ctz_parity = |e: &mut Emit| {
            // Case `h2 == 0`: `k = ctz(r_0)` (`h3` is clean `0` throughout `xor_ctz_parity`).
            e.x(h2);
            for k in 0..n {
                e.xs(&r_reg[..k]);
                let mut cc = Vec::with_capacity(k + 4);
                cc.push(en_odd);
                cc.push(h2);
                cc.push(d_reg[k]);
                cc.extend_from_slice(&r_reg[..=k]);
                e.mcx_hybrid(&cc, t_out[0], &[h3], &dp_ctz);
                e.xs(&r_reg[..k]);
            }
            e.x(h2);
            // Case `h2 == 1`: `k' = ctz(M - r_0) == ctz(M ^ r_0)` (`t_big[j..n] == 0`, so `r_reg[j..n]` untouched!)
            for m in 0..n {
                e.cx(t_big[m], r_reg[m]);
            }
            for k in 0..n {
                e.xs(&r_reg[..k]);
                let mut cc = Vec::with_capacity(k + 4);
                cc.push(en_odd);
                cc.push(h2);
                cc.push(d_reg[k]);
                cc.extend_from_slice(&r_reg[..=k]);
                e.mcx_hybrid(&cc, t_out[0], &[h3], &dp_ctz);
                e.xs(&r_reg[..k]);
            }
            for m in 0..n {
                e.cx(t_big[m], r_reg[m]);
            }
        };

        // Forward `AddMod_1h` (using clean `t_out[0]`), read `D'[k]`,
        // reverse `AddMod_1h` (using conditionally-clean `m_reg[127]` carry-out), read `D[k]` -> `t_out[0] == t_final[0]`!
        add_mod_full_sp(e, Some(t_out[0]));
        xor_ctz_parity(e);
        e.reverse(|sub| add_mod_full_sp(sub, None));
        xor_ctz_parity(e);

        // 5b.7: Uncompute `h2` (`c_wrap`), restore `d_reg` (`h1`), and unpark `d_reg[j..128]` <-> `r_reg[j..128]`!
        toggle_c_wrap(e);
        e.cadd_mod(&[h1], t_big, d_reg, dp_rest);
        cge_odd_m_prefix(e, &[en_odd], d_reg, t_big, n, false, h1, dp_rest);
        park_d_hi(e);
    }

    // 5a (deferred): `T_final` even (`t_big[0] == 0`): `gcd(r_0, T_final) == 1` and `P` odd => `t_final[0] == 1`!
    e.x(en_odd);
    e.cx(en_odd, t_out[0]);
    e.x(en_odd);

    // 5c: Repay `b_t0` phase and clear `b_t0` via `BitStore0`!
    if !mutant_drop_repay {
        e.z_c(t_out[0], b_t0);
    }
    e.bstore0(b_t0);

    // Step 6: Exact reverse of `divmod_loop` -> restores `r_reg = r_final`, clears `h0` and `t_out[j..128]`!
    e.reverse(divmod_loop);
}

// =================================================================================================
// BAND A FAST LEVELS (`2 <= k <= k_fast`, 1 SINGLE `case123` CALL PER LEVEL IN BOTH `W1` AND `W2`!)
// =================================================================================================

#[inline]
pub fn band_a_wb(p: &WalkParams, k: usize) -> usize {
    let extra_len = p.v_lim - 1 - k;
    assert!(extra_len >= 8, "band_a_wb requires extra_v.len() >= 8 (k={}, extra={})", k, extra_len);
    38.min(extra_len - 3)
}

/// Add (`!is_sub`) or subtract (`is_sub`) `(src << shift_left) >> shift_right` into `acc` (`mod 2^{acc.len()}`).
#[allow(clippy::too_many_arguments)]
fn emit_add_shifted_hi_clean(
    e: &mut Emit,
    ctrls: &[u16],
    src: &[u16],
    acc: &[u16],
    net_left_shift: isize,
    is_sub: bool,
    tmp_c: u16,
    clean: &[u16],
    dpool: &[u16],
) {
    let (s, dst) = if net_left_shift >= 0 {
        let sl = net_left_shift as usize;
        if sl >= acc.len() { return; }
        let acc_hi = &acc[sl..];
        let s = &src[..src.len().min(acc_hi.len())];
        (s, acc_hi)
    } else {
        let sr = (-net_left_shift) as usize;
        if sr >= src.len() { return; }
        let s = &src[sr..];
        let s = &s[..s.len().min(acc.len())];
        (s, acc)
    };
    if s.is_empty() { return; }
    let use_cand = OPT_MAC_CAND.load(Ordering::Relaxed);
    if use_cand && ctrls.len() == 2 {
        if s.len() == dst.len() {
            e.ccx(ctrls[0], ctrls[1], tmp_c);
            if is_sub {
                e.csub_mod(&[tmp_c], s, dst, dpool);
            } else {
                e.cadd_mod(&[tmp_c], s, dst, dpool);
            }
            e.ccx(ctrls[0], ctrls[1], tmp_c);
            return;
        } else if !clean.is_empty() {
            let c_and = clean[0];
            let cinc_clean = &clean[1..];
            e.ccx(ctrls[0], ctrls[1], c_and);
            if is_sub {
                e.csub_asym_hybrid(&[c_and], s, dst, tmp_c, cinc_clean, dpool);
            } else {
                e.cadd_asym_hybrid(&[c_and], s, dst, tmp_c, cinc_clean, dpool);
            }
            e.ccx(ctrls[0], ctrls[1], c_and);
            return;
        } else {
            if is_sub { e.reverse(|s0| s0.add_two(ctrls, s, dst, tmp_c, dpool)); }
            else { e.add_two(ctrls, s, dst, tmp_c, dpool); }
            return;
        }
    }
    if use_cand && !clean.is_empty() {
        if is_sub {
            e.csub_asym_hybrid(ctrls, s, dst, tmp_c, clean, dpool);
        } else {
            e.cadd_asym_hybrid(ctrls, s, dst, tmp_c, clean, dpool);
        }
    } else if is_sub {
        e.csub_asym(ctrls, s, dst, tmp_c, dpool);
    } else {
        e.cadd_asym(ctrls, s, dst, tmp_c, dpool);
    }
}

fn emit_add_shifted_hi(
    e: &mut Emit,
    ctrls: &[u16],
    src: &[u16],
    acc: &[u16],
    net_left_shift: isize,
    is_sub: bool,
    tmp_c: u16,
    dpool: &[u16],
) {
    emit_add_shifted_hi_clean(e, ctrls, src, acc, net_left_shift, is_sub, tmp_c, &[], dpool);
}

/// Exact compile-time count of active terms emitted by `emit_mac_prod_hi`.
#[inline]
pub fn count_mac_active(a_len: usize, b_len: usize, acc_len: usize, sh_bit: usize) -> usize {
    let mut active = 0usize;
    for i in 0..b_len {
        let net_left = i as isize - sh_bit as isize;
        let has_bits = if net_left >= 0 {
            (net_left as usize) < acc_len && a_len > 0
        } else {
            ((-net_left) as usize) < a_len
        };
        if has_bits { active += 1; }
    }
    active
}

/// Optional emission-time test/certification hooks (all `None`/`false` by default -> zero effect on production circuits).
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default)]
pub struct WalkTestHooks {
    pub f_one_sided_override: Option<bool>,
    pub f_guard_override: Option<usize>,
    pub f_wb_cap: Option<usize>,
    pub f_passenger_guard_neg_ctrl: bool,
    pub w1_flip_ehi_k: Option<usize>,
    pub shared_flip_ehi_k: Option<usize>,
    pub qrom_plus_delta: Option<(usize, u64)>,
    pub qwant_plus1_k: Option<usize>,
    pub w2_force_g1_zero_k: Option<usize>,
    pub w2_force_g2_zero_k: Option<usize>,
}

thread_local! {
    static WALK_TEST_HOOKS: std::cell::Cell<WalkTestHooks> = std::cell::Cell::new(WalkTestHooks::default());
}

#[doc(hidden)]
pub fn with_test_hooks<R>(hooks: WalkTestHooks, f: impl FnOnce() -> R) -> R {
    let prev = WALK_TEST_HOOKS.with(|c| c.replace(hooks));
    struct Reset(WalkTestHooks);
    impl Drop for Reset {
        fn drop(&mut self) {
            WALK_TEST_HOOKS.with(|c| c.set(self.0));
        }
    }
    let _guard = Reset(prev);
    f()
}

#[inline]
fn current_test_hooks() -> WalkTestHooks {
    WALK_TEST_HOOKS.with(|c| c.get())
}

// Difference of two row-truncated products. Keep an offset
// +/-U_i after row i, where U_i=2 U_{i-1}+u_i. The most recent
// unequal factor pair chooses its sign. An equal pair propagates
// the sign and injects the discarded digit into the virtual carry.
fn paired_rows(e:&mut Emit,a:&[u16],x:&[u16],y:&[u16],z:&[u16],g:usize,
               pad:&[u16],seed:u16){
    let m=x.len();
    assert!(m>0 && m==y.len() && a.len()==m && z.len()>=m);
    let carry=|i:usize|if i==0 {seed}else{x[i-1]};
    let update=|s:&mut Emit,i:usize|{
        let (u,v,c)=(x[i],y[i],carry(i));
        s.x(v);s.cx(u,v);s.cx(u,c);s.ccx(v,c,u);
    };
    let mut prev=0;
    for i in 0..m {
        let l=i+1;
        let w=if g==0 {l+1} else {l.max(g)+2};
        let w=w.min(z.len());
        if prev>0 {for &q in &z[prev..w]{e.cx(z[prev-1],q);}}
        let t=m-l;
        let src=[&a[t..],pad,&z[w..]].concat();
        let (u,v,c)=(x[i],y[i],carry(i));
        e.cx(u,v);e.cx(v,c);e.x(v);
        for &q in &z[..w]{e.cx(c,q);}
        e.add_mod(&src[..w+1],&[&[v][..],&z[..w]].concat());
        e.cx(a[t],v);
        for &q in &z[..w]{e.cx(c,q);}
        e.x(v);e.cx(v,c);e.cx(u,v);
        update(e,i);
        prev=w;
    }
    for &q in &z[prev..]{e.cx(z[prev-1],q);}
    let last=x[m-1];
    e.x(last);
    for &q in z {e.cx(last,q);}
    e.add_mod(&[a,&pad[..z.len()-m]].concat(),z);
    for &q in z {e.cx(last,q);}
    e.x(last);
    e.reverse(|s|for i in 0..m {update(s,i);});
}

// Accumulate two signed products with the same low source. The
// discarded digits are still discarded independently, row for row.
fn delta_mac(e: &mut Emit, r: &[u16], big: &[u16], small: &[u16], sh: usize,
             z: &[u16], pad: &[u16], pool: &[u16]) {
    let a=&r[..r.len()-1];
    let n=z.len();
    let m=(a.len()+big.len()).saturating_sub(sh+1);
    if m>0 && m<=big.len() && m<=n && n-m<=pad.len() && pad.len()>=2 && !pool.is_empty(){
        paired_rows(e,&a[a.len()-m..],&big[big.len()-m..],&small[small.len()-m..],z,0,pad,pool[0]);
    }else{
        let mut width=0;
        for (i,(&b,&t)) in big.iter().zip(small).enumerate() {
            if i+a.len()<=sh { continue; }
            let lo=sh-i;
            let len=a.len()-lo;
            let k=(len+2).min(n);
            if width!=0 { for &q in &z[width..k] { e.cx(z[width-1],q); } }
            let src=[&a[lo..],&pad[..k-len]].concat();
            e.cx(t,b);
            for &q in &z[..k] { e.cx(t,q); }
            e.cadd_mod(&[b],&src,&z[..k],pool);
            for &q in &z[..k] { e.cx(t,q); }
            e.cx(t,b);
            width=k;
        }
        if width>0 { for &q in &z[width..] { e.cx(z[width-1],q); } }
    }
    let i=sh.saturating_sub(a.len());
    if i<small.len() {
        let pos=a.len().saturating_sub(sh);
        let len=small.len()-i;
        let src=[&small[i..],&pad[..n-pos-len]].concat();
        // Both quotient consumers arm only on the high digit of r.
        // The unused sector reverses this translation after the tap.
        e.sub_mod(&src,&z[pos..]);
    }
}


// First high product inside a compute / guarded read / uncompute.
// At enabled entry dst holds G < 2^g. After digit i the signed value
// is G +/- (sum b_j U_j - U_i). Two sign/guard bits suffice because
// sum_{j<=i} U_j <= 2 U_i. Borrow the still-unused zero suffix for
// padding. Disabled intermediate values are never read outside en.
#[allow(clippy::too_many_arguments)]
// Read the sign of x+c. A descending pass cancels the arbitrary
// initial carry wires. The ascending pass supplies the carry differences.
fn shifted_sign(e: &mut Emit, en: u16, x: &[u16], c: u64, out: u16, pool: &[u16]) {
    let n=x.len()-1;
    let bit=|j: usize| (c>>j)&1!=0;
    e.ccx(en,x[n],out);
    if bit(n) { e.cx(en,out); }
    let a=c.trailing_zeros() as usize;
    if a>=n { return; }
    let p:Vec<_>=pool.iter().copied().filter(|&q| q!=out && q!=en && !x.contains(&q)).take(n-a).collect();
    if p.len()<n-a {
        e.ccx(en,x[n],out);
        if bit(n) { e.cx(en,out); }
        let add=|s: &mut Emit| s.cadd_const_u64(&[en],x,c,pool);
        add(e); e.ccx(en,x[n],out); e.reverse(add); return;
    }
    let d=|i: usize| p[i-a];
    let step=|s: &mut Emit,i: usize| {
        if bit(i) { s.x(x[i]); }
        s.ccx(x[i],d(i-1),d(i));
        if bit(i) { s.x(x[i]); }
    };
    let run=|s: &mut Emit| {
        for i in (a+1..n).rev() { step(s,i); }
        s.cx(x[a],d(a));
        for i in a+1..n {
            step(s,i);
            if bit(i) { s.cx(x[i],d(i)); }
        }
    };
    e.ccx(en,d(n-1),out);
    run(e);
    e.ccx(en,d(n-1),out);
    e.reverse(run);
}

fn growing_mac(e: &mut Emit, en: u16, a: &[u16], b: &[u16], dst: &[u16],
               sh: usize, sub: bool, tmp: u16, clean: &[u16], pool: &[u16], g: usize) {
    let n = dst.len();
    let len = (a.len()+b.len()).saturating_sub(sh+1);
    let m = len.min(b.len());
    let first = len+1-m;
    // With G=0 the residual magnitude is at most U_i < 2^l.
    let width = |l: usize| (l.max(g)+1+usize::from(g!=0)).min(n);
    if !OPT_MAC_CAND.load(Ordering::Relaxed) || sh<b.len() || m<4 || len>n
        || width(first)+width(first)-first>n+clean.len() {
        emit_mac_prod_hi_clean(e,&[en],a,b,dst,sh,sub,tmp,clean,pool);
        return;
    }
    let a = &a[a.len()-len..];
    let b = &b[b.len()-m..];
    debug_assert!(!a.iter().any(|q| dst.contains(q)));
    let mut prev = width(first);
    let mut used = 0;
    if first>1 {
        let h = &a[m..];
        if sub { e.cadd_asym(&[],h,&dst[..prev],tmp,pool); }
        else { e.csub_asym(&[],h,&dst[..prev],tmp,pool); }
    }
    for (i,&bit) in b.iter().enumerate() {
        let l = first+i;
        let k = width(l);
        if k+k-l>n+clean.len() { break; }
        let t = len-l;
        let v = [&a[t+1..],&[tmp],clean,&dst[k..]].concat();
        let h = &v[..k];
        if i==0 {
            for j in 0..l-1 { e.cx(h[j],dst[j]); }
            for j in (1..l).rev() { e.cx(h[j-1],h[j]); }
            e.x(bit);
            for &q in &dst[..k] { e.cx(bit,q); }
        } else {
            // The previous sign bit is still masked by !b[i-1].
            // Extending it also extends that mask.
            if k>prev { e.cx(dst[prev-1],dst[prev]); }
            e.cx(h[0],h[1]);
            for j in 0..l-1 { e.cx(h[j+1],dst[j]); }
            e.cx(b[i-1],bit);
            for &q in &dst[..k] { e.cx(bit,q); }
            e.cx(b[i-1],bit);
            e.x(bit);
        }
        let row = |s: &mut Emit| sum_ladder(s,h,&dst[..k],bit,a[t]);
        if sub { e.reverse(row); } else { row(e); }
        e.x(bit);
        prev=k;
        used=i+1;
    }
    let l = first+used-1;
    let last = b[used-1];
    let h = [&a[len-l+1..],&[tmp]].concat();
    for j in 1..l { e.cx(h[j-1],h[j]); }
    for j in 0..l-1 { e.cx(h[j],dst[j]); }
    e.x(last);
    for &q in &dst[..prev] { e.cx(last,q); }
    e.x(last);
    for &q in &dst[prev..] { e.cx(dst[prev-1],q); }
    let apply = |s: &mut Emit| {
        s.cadd_asym(&[],&a[len-l..],dst,tmp,pool);
        for i in used..m {
            s.cadd_asym(&[b[i]],&a[m-1-i..],dst,tmp,pool);
        }
    };
    if sub { e.reverse(apply); } else { apply(e); }
}

// Signed sliding windows for a high product. Set U_i = A >> (sh-i),
// U_(i-1) = H, s = U_i mod 2. The signed row adds H if selected,
// -H-s otherwise. Its fixed bias H-U_i telescopes, even with the
// growing odd dirty extension described below.
#[allow(clippy::too_many_arguments)]
fn sliding_mac(e: &mut Emit, en: u16, a: &[u16], b: &[u16], dst: &[u16],
               one: u16, sel: u16, pool: &[u16]) {
    let n = dst.len();
    let m = b.len();
    let first = a.len()+1-m;
    let d = &pool[..n-first];
    let v = [a,&[one],d].concat();
    let cut = a.len()+1;
    // The initial and final corrections use -D, D = 1 + 2*d.
    e.x(one);
    e.xs(d);
    e.sub_mod(&v[m..],dst);
    e.xs(d);
    for j in 0..n { e.cx(v[m+j],dst[j]); }
    for j in (m+1..v.len()).rev() { e.cx(v[j-1],v[j]); }
    if sel!=en { e.x(sel); }
    for (i,&bit) in b.iter().enumerate() {
        let t = m-1-i;
        let h = &v[t+1..t+1+n];
        let l = first+i;
        if sel==en { e.cx(bit,sel); } else { e.ccx(en,bit,sel); }
        if i == 0 {
            for &q in &dst[..l] { e.cx(sel,q); }
        } else {
            // The two selection masks overlap on the first l-1 digits.
            e.x(sel);
            for &q in &dst[..l-1] { e.cx(sel,q); }
            if sel==en { e.cx(b[i-1],sel); } else { e.ccx(en,b[i-1],sel); }
            e.x(sel);
            e.cx(sel,dst[l-1]);
            e.cx(h[0],h[1]);
            for j in 0..n { e.cx(v[t+2+j],dst[j]); }
        }
        // Reflection negates the odd extension by flipping just its
        // upper bits. In the difference basis this costs a single CX.
        if l<n { e.cx(sel,v[cut]); }
        sum_ladder(e,h,dst,sel,v[t]);
        if l<n { e.cx(sel,v[cut]); }
    }
    for j in 2..v.len() { e.cx(v[j-1],v[j]); }
    for &q in &dst[..a.len()] { e.cx(sel,q); }
    if sel==en { e.cx(b[m-1],sel); } else { e.ccx(en,b[m-1],sel); }
    if sel!=en { e.x(sel); }
    for j in 0..n { e.cx(v[1+j],dst[j]); }
    e.xs(d);
    e.add_mod(&v[..n],dst);
    e.xs(d);
    e.x(one);
}

/// Top-word truncated MAC: `acc ±= sum_{i=0}^{b_reg.len()-1} b_reg[i] * floor((a_reg << i) / 2^{sh_bit}) (mod 2^{acc.len()})`.
/// Returns the number of active terms (`a_reg.len() + i > sh_bit` and `i < sh_bit + acc.len()`).
#[allow(clippy::too_many_arguments)]
fn emit_mac_prod_hi_clean(
    e: &mut Emit,
    ctrls: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    acc: &[u16],
    sh_bit: usize,
    is_sub: bool,
    tmp_c: u16,
    clean: &[u16],
    dpool: &[u16],
) -> usize {
    if OPT_MAC_CAND.load(Ordering::Relaxed) && ctrls.len()==1 && sh_bit>=b_reg.len()
        && !b_reg.is_empty() && !clean.is_empty() {
        let lo = sh_bit+1-b_reg.len();
        let len = a_reg.len().saturating_sub(lo);
        let count = len.min(b_reg.len());
        if count>=4 && len<=acc.len() && dpool.len()>=acc.len()-len+count-1 {
            let a = &a_reg[lo..];
            let b = &b_reg[b_reg.len()-count..];
            let run = |s: &mut Emit| sliding_mac(s,ctrls[0],a,b,acc,tmp_c,clean[0],dpool);
            if is_sub { e.reverse(run); } else { run(e); }
            return count;
        }
    }
    let mut active = 0usize;
    let mut cc = Vec::with_capacity(ctrls.len() + 1);
    for i in 0..b_reg.len() {
        let net_left = i as isize - sh_bit as isize;
        let has_bits = if net_left >= 0 {
            (net_left as usize) < acc.len() && !a_reg.is_empty()
        } else {
            ((-net_left) as usize) < a_reg.len()
        };
        if !has_bits { continue; }
        active += 1;
        cc.clear();
        cc.extend_from_slice(ctrls);
        cc.push(b_reg[i]);
        emit_add_shifted_hi_clean(e, &cc, a_reg, acc, net_left, is_sub, tmp_c, clean, dpool);
    }
    active
}

fn emit_mac_prod_hi(
    e: &mut Emit,
    ctrls: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    acc: &[u16],
    sh_bit: usize,
    is_sub: bool,
    tmp_c: u16,
    dpool: &[u16],
) -> usize {
    emit_mac_prod_hi_clean(e, ctrls, a_reg, b_reg, acc, sh_bit, is_sub, tmp_c, &[], dpool)
}

/// Exact shared `W1` Step 2 / `W2` Step 6 signed top-word MAC computing `(out_ehi, out_elo)`!
/// Preconditions:
/// - `t_ext` (`k + 1` bits) + `h_ov` (`1` bit) hold `T_hat = t_old + q_hat * T_old` (when `fire1 == 1`).
/// - `en_mac == fire1 & (!h_ov)` (`h_ov == 1` => `e_hi = 0, e_lo = 1`, handled by `CX(h_ov, out_elo)`!).
/// - `acc` (`wb + 2` bits) and `tmp_c` (`1` bit) are clean `0`, disjoint from `r_reg, t_big, t_ext, en_mac, h_ov, out_ehi, out_elo`.
#[allow(clippy::too_many_arguments)]
fn emit_w1_mac_ehi_elo(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    wb: usize,
    en_mac: u16,
    h_ov: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_ext: &[u16],
    acc: &[u16],
    tmp_c: u16,
    out_ehi: u16,
    out_elo: u16,
    dpool: &[u16],
) {
    let m = p.n - k;
    let g = if p.n >= 64 && r_reg.len() >= wb + 20 { 10usize } else { 0usize };
    assert!(g == 0 || m >= wb + 2 * g, "emit_w1_mac_ehi_elo guard alias: m={} wb={} g={}", m, wb, g);
    debug_assert!(r_reg[..g].iter().all(|q| !dpool.contains(q)));
    let mut acc_full: Vec<u16> = Vec::with_capacity(g + acc.len());
    acc_full.extend_from_slice(&r_reg[..g]);
    acc_full.extend_from_slice(acc);
    let dpool_r = dpool;
    let sh_bit = p.n - wb - g;
    let p_hi = p.p_shr_u128(sh_bit) as u64;
    // Active terms in `mac_hi(r_reg[m], t_ext[k + 1], sh_bit = n - wb - g)`:
    let active_1 = (wb + g).min(k + 1);
    // Airtight one-sided F margin: deterministically guarantees `0` false `e_hi` AND `0` missed `e_lo`!
    let margin_f = if g > 0 { (1u64 << g) + active_1 as u64 + 1 } else { active_1 as u64 + 2 };
    let t_old_net_left = (m - 1) as isize - sh_bit as isize;

    // Overflow `h_ov == 1` => `T_hat >= 2^{k + 1} > T_want` => `e_hi = 0, e_lo = 1` unconditionally!
    e.cx(h_ov, out_elo);

    let clean_f: Vec<u16> = if OPT_MAC_CAND.load(Ordering::Relaxed) && k + 1 + acc.len() < p.v_lanes.len() {
        p.v_lanes[k + 1 + acc.len()..].iter().copied().filter(|q| dpool_r.contains(q)).collect()
    } else {
        Vec::new()
    };
    let dpool_f_use: Vec<u16> = if clean_f.is_empty() {
        dpool_r.to_vec()
    } else {
        dpool_r.iter().copied().filter(|q| !clean_f.contains(q)).collect()
    };
    let f_part1 = |e: &mut Emit| {
        // On the observed sector both the complemented enable
        // and overflow are zero. Use them to finish the ladder.
        if p.n==256 && k>=48 && g==10 && wb>=18 && OPT_MAC_CAND.load(Ordering::Relaxed) {
            e.x(en_mac);
            let padding=[&[en_mac,h_ov][..],&clean_f].concat();
            growing_mac(e,en_mac,r_reg,t_ext,&acc_full,sh_bit,true,tmp_c,&padding,&dpool_f_use,g);
            e.x(en_mac);
        } else {
            growing_mac(e,en_mac,r_reg,t_ext,&acc_full,sh_bit,true,tmp_c,&clean_f,&dpool_f_use,g);
        }
        emit_add_shifted_hi_clean(e, &[en_mac], t_big, &acc_full, t_old_net_left, true, tmp_c, &clean_f, &dpool_f_use);
    };
    let f_part2 = |e: &mut Emit| {
        // This multiply is observed only under en_mac. Lend that
        // known one as the initial reflection selector.
        if sh_bit>=t_big.len() {
            let len=(r_reg.len()+t_big.len()).saturating_sub(sh_bit+1);
            let m=len.min(t_big.len());
            if m>=4 && len<=acc_full.len() && dpool_f_use.len()>=acc_full.len()-len+m-1 {
                sliding_mac(e,en_mac,&r_reg[r_reg.len()-len..],&t_big[t_big.len()-m..],
                            &acc_full,tmp_c,en_mac,&dpool_f_use);
                return;
            }
        }
        let _a2 = emit_mac_prod_hi_clean(e, &[en_mac], r_reg, t_big, &acc_full, sh_bit, false, tmp_c, &clean_f, &dpool_f_use);
    };

    let mark_plain = p.width == 623 && p.p_lanes.len() == 235;
    if mark_plain { e.bstore0(NONE - 1); }
    f_part1(e);
    if mark_plain { e.bstore0(NONE - 1); }
    // `e_hi = en_mac & [F(T_hat) >= 0] = en_mac & (!acc[wb + 1])`
    e.x(acc[wb + 1]);
    shifted_sign(e,en_mac,&acc_full,p_hi - margin_f,out_ehi,&dpool_f_use);
    e.x(acc[wb + 1]);

    if p.n==256 && k>=48 && g==10 && wb>=18 {
        // Rebuild the second threshold from the same entering offset.
        // Simultaneously accumulate both products at their original
        // per-row precision. Only the selected sign is observed.
        if mark_plain { e.bstore0(NONE - 1); }
        e.reverse(f_part1);
        if mark_plain { e.bstore0(NONE - 1); }
        let diff=|s:&mut Emit| {
            let n=acc_full.len();
            let start=k+1-wb-g;
            s.x(en_mac);
            let pad=[tmp_c,h_ov,en_mac];
            let low=&r_reg[sh_bit-k..];
            paired_rows(s,&low[1..],&t_big[start..],&t_ext[start..k],&acc_full,g,&pad,dpool_f_use[0]);
            s.csub_mod(&[t_ext[k]],&[low,&pad[..n-low.len()]].concat(),&acc_full,&dpool_f_use);
            s.x(en_mac);
            emit_add_shifted_hi_clean(s,&[en_mac],t_big,&acc_full,t_old_net_left,true,tmp_c,&clean_f,&dpool_f_use);
        };
        if mark_plain { e.bstore0(NONE - 1); }
        diff(e);
        if mark_plain { e.bstore0(NONE - 1); }
        shifted_sign(e,en_mac,&acc_full,p_hi-margin_f,out_elo,&dpool_f_use);
        if mark_plain { e.bstore0(NONE - 1); }
        e.reverse(diff);
        if mark_plain { e.bstore0(NONE - 1); }
        return;
    }
    if mark_plain { e.bstore0(NONE - 1); }
    f_part2(e);
    if mark_plain { e.bstore0(NONE - 1); }
    // `e_lo = en_mac & [F(T_hat - T_old) < 0] = en_mac & acc[wb + 1]`
    shifted_sign(e,en_mac,&acc_full,p_hi - margin_f,out_elo,&dpool_f_use);

    if mark_plain { e.bstore0(NONE - 1); }
    e.reverse(f_part2);
    e.reverse(f_part1);
    if mark_plain { e.bstore0(NONE - 1); }
}

// =================================================================================================
// BUCKETED SINGLE-PASS `q_hat` / `T_hat` ENGINE FOR BAND A (`3..7` BUCKETS INSTEAD OF `28` `d`-BRANCHES!)
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq)]
enum DBucket {
    Range { d_lo: usize, d_hi: usize, w: usize },
    QhiRange { d_lo: usize, d_hi: usize, w: usize },
    ExactSingle { d: usize },
}

/// True iff level `k` uses direct `q_want = floor((P + r_lo*T - r*t) / (r*T))` (zero `h_ov`, zero `MAC`,
/// zero `b_ov`/`b_sbit` Hmr, and `W2` Step 5+6 = 1x `e.reverse(emit_compute_t_want_bucketed)`!).
#[inline]
pub fn is_direct_qwant(p: &WalkParams, k: usize, cfg: WalkConfig) -> bool {
    p.n == 256 && cfg.k_fast_w1 >= 70 && cfg.k_fast_w2 >= 70 && k >= 25 && k <= 58
}

/// Band C `QhiRange` bucket schedule (`p.n >= 64`, `extra_len >= 11` => `k <= 115`, ZERO extra `λ`!).
/// Sized to `W2 Step D` clean pool `avail_pool = 2 + extra_len` (`rem.len() = w + 2` unsigned!).
fn bucket_plan_band_c(p: &WalkParams, k: usize, d_cap: usize, extra_len: usize) -> Vec<DBucket> {
    let d_lim = k.min(d_cap);
    if p.n < 64 || extra_len < 11 {
        return (0..d_lim).map(|d| DBucket::ExactSingle { d }).collect();
    }
    let d_bucket_lim = d_lim.min(k.saturating_sub(1));
    let avail_pool = 2 + extra_len;
    let m = p.n - k;
    let mut out = Vec::new();
    let mut d_lo = 0usize;
    while d_lo < d_bucket_lim {
        let mut chosen: Option<DBucket> = None;
        for &span_try in &[4usize, 2] {
            let s_eff = span_try.min(d_bucket_lim - d_lo);
            if s_eff < 2 { continue; }
            let d_hi = d_lo + s_eff - 1;
            let w = d_hi + 5;
            if k - d_lo <= w + 4 || m <= w { continue; }
            let b_d = ceil_log2(s_eff);
            let q_extra = s_eff + 1;
            let rem_extra = (w + 2).saturating_sub(d_lo + 1);
            let need = q_extra + rem_extra + b_d + 2;
            if need <= avail_pool {
                chosen = Some(DBucket::QhiRange { d_lo, d_hi, w });
                break;
            }
        }
        if let Some(bkt) = chosen {
            let d_hi = match bkt {
                DBucket::QhiRange { d_hi, .. } => d_hi,
                _ => unreachable!(),
            };
            out.push(bkt);
            d_lo = d_hi + 1;
        } else {
            out.push(DBucket::ExactSingle { d: d_lo });
            d_lo += 1;
        }
    }
    if d_lim == k {
        out.push(DBucket::ExactSingle { d: k - 1 });
    }
    out
}

/// Deterministic bucket schedule for Direct `q_want` (`k = 25..=70`, frequency-weighted `w_pad = max(26 - d_lo, 10)`).
/// `pool_all = [h[1..=4], extra_v...]` (`avail_pool = 4 + extra_len >= 60`); `d_lim = d_cap < k` (`0` `ExactSingle`!).
fn bucket_plan_qwant(p: &WalkParams, k: usize, d_cap: usize) -> Vec<DBucket> {
    let d_lim = k.saturating_sub(1).min(d_cap);
    let extra_len = p.v_lim - 1 - k;
    let avail_pool = 4 + extra_len;
    let mut out = Vec::new();
    let mut d_lo = 0usize;
    while d_lo < d_lim {
        let mut chosen = None;
        for &span_try in &[8usize, 4, 2, 1] {
            let s_eff = span_try.min(d_lim - d_lo);
            if s_eff == 0 { continue; }
            let d_hi = d_lo + s_eff - 1;
            let b_d = ceil_log2(s_eff);
            let w_pad = 28usize.saturating_sub(d_lo).max(10);
            let w = (d_hi + w_pad).min(p.n - d_lo);
            let q_extra = s_eff + 1;
            let rem_extra = (w + 1).saturating_sub(d_lo + 1);
            let need = q_extra + rem_extra + w + b_d + 2;
            if need <= avail_pool {
                chosen = Some((d_hi, w));
                break;
            }
        }
        let (d_hi, w) = chosen.expect("bucket_plan_qwant: avail_pool too small");
        out.push(DBucket::Range { d_lo, d_hi, w });
        d_lo = d_hi + 1;
    }
    out
}

/// Deterministic bucket schedule identical across `W1 Step 1`, `W2 Step 5`, and `W2 Step 6` at level `k`.
/// Sized to the tightest clean pool `avail_pool = 1 + extra_v.len()` (`W2 Step 5` with `h_ehi, h_elo, h_ov` live).
/// Uses `Range` (`top_mac`) when `span >= 4` fits, then `QhiRange` (`emit_q_hi_into_rem`, ZERO `d_prod`!) for `k = 71..103`!
fn bucket_plan(p: &WalkParams, k: usize, d_cap: usize) -> Vec<DBucket> {
    let eff_d_cap = if d_cap < usize::MAX && k >= 97 {
        d_cap.min(20)
    } else if d_cap < usize::MAX && k > 70 {
        d_cap.min(22)
    } else {
        d_cap
    };
    let d_lim = k.min(eff_d_cap);
    let d_bucket_lim = d_lim.min(k.saturating_sub(1)); // exclude `d == k - 1` (`T_old == 1`, handled as ExactSingle)
    let extra_len = p.v_lim - 1 - k;
    let avail_pool = 1 + extra_len;
    let m = p.n - k;
    let mut out = Vec::new();
    let mut d_lo = 0usize;
    while d_lo < d_bucket_lim {
        let mut chosen: Option<DBucket> = None;
        for &span_try in &[8usize, 4] {
            let s_eff = span_try.min(d_bucket_lim - d_lo);
            if s_eff < 2 { continue; }
            let d_hi = d_lo + s_eff - 1;
            let b_d = ceil_log2(s_eff);
            let w_pad = if d_hi <= 3 { 7 } else if d_hi <= 11 { 8 } else { 9 };
            let w = (d_hi + w_pad).min(p.n - d_lo);
            let q_extra = s_eff + 1;
            let rem_extra = (w + 3).saturating_sub(d_lo + 1);
            let need = q_extra + rem_extra + w + b_d + 2;
            if need <= avail_pool {
                chosen = Some(DBucket::Range { d_lo, d_hi, w });
                break;
            }
        }
        if chosen.is_none() {
            for &span_try in &[8usize, 4, 2] {
                let s_eff = span_try.min(d_bucket_lim - d_lo);
                if s_eff < 2 { continue; }
                let d_hi = d_lo + s_eff - 1;
                let w = d_hi + 5;
                if k - d_lo <= w + 4 || m <= w { continue; }
                let b_d = ceil_log2(s_eff);
                let q_extra = s_eff + 1;
                let rem_extra = (w + 3).saturating_sub(d_lo + 1);
                let need = q_extra + rem_extra + b_d + 2;
                if need <= avail_pool {
                    chosen = Some(DBucket::QhiRange { d_lo, d_hi, w });
                    break;
                }
            }
        }
        if chosen.is_none() {
            let s_eff = 2usize.min(d_bucket_lim - d_lo);
            if s_eff >= 2 {
                let d_hi = d_lo + s_eff - 1;
                let b_d = ceil_log2(s_eff);
                let w_pad = if d_hi <= 3 { 7 } else if d_hi <= 11 { 8 } else { 9 };
                let w = (d_hi + w_pad).min(p.n - d_lo);
                let q_extra = s_eff + 1;
                let rem_extra = (w + 3).saturating_sub(d_lo + 1);
                let need = q_extra + rem_extra + w + b_d + 2;
                if need <= avail_pool {
                    chosen = Some(DBucket::Range { d_lo, d_hi, w });
                }
            }
        }
        if let Some(bkt) = chosen {
            let d_hi = match bkt {
                DBucket::Range { d_hi, .. } | DBucket::QhiRange { d_hi, .. } => d_hi,
                DBucket::ExactSingle { d } => d,
            };
            out.push(bkt);
            d_lo = d_hi + 1;
        } else {
            out.push(DBucket::ExactSingle { d: d_lo });
            d_lo += 1;
        }
    }
    if d_lim == k {
        out.push(DBucket::ExactSingle { d: k - 1 });
    }
    out
}

/// Toggle `en_b ^= f1 & [d = clz_k(T_old) in d_lo..=d_hi]`.
fn toggle_en_bucket(
    e: &mut Emit,
    f1: u16,
    t_big: &[u16],
    d_lo: usize,
    d_hi: usize,
    en_b: u16,
    dpool: &[u16],
) {
    let k = t_big.len();
    // `d >= d_lo` <=> `t_big[k - d_lo .. k] == 0`
    if d_lo == 0 {
        e.cx(f1, en_b);
    } else {
        e.zero_test(&[f1], &t_big[k - d_lo..k], en_b, dpool);
    }
    // XOR off `d > d_hi` <=> `t_big[k - 1 - d_hi .. k] == 0`
    if d_hi + 1 < k {
        e.zero_test(&[f1], &t_big[k - 1 - d_hi..k], en_b, dpool);
    }
}

// Accumulate the high product into a zero word, low multiplier bits
// first. Before row i the partial sum is below 2^(len(a)+i-sh),
// so the next carry lands on a fresh bit. Truncate only at dst.len().
// Normalization only needs the high w digits and at most span-1
// incoming digits. The first contributing factor bit is j_hi-w+1.
fn first_product(e: &mut Emit, en: u16, a: &[u16], b: &[u16], dst: &[u16],
                 sh: usize, tmp: u16, dirty: &[u16]) {
    if dst.len()>=6 && a.len()+b.len()==sh+dst.len() && sh>=b.len() && b.len()>=dst.len()-1
        && OPT_MAC_CAND.load(Ordering::Relaxed) {
        growing_mac(e,en,a,b,dst,sh,false,tmp,&[],dirty,0);
        return;
    }
    for (i, &bit) in b.iter().enumerate() {
        let lo = i.saturating_sub(sh);
        let skip = sh.saturating_sub(i);
        if lo >= dst.len() || skip >= a.len() { continue; }
        let n = (a.len() - skip).min(dst.len() - lo);
        let src = &a[skip..skip+n];
        let out = &dst[lo..lo+n];
        e.ccx(en, bit, tmp);
        if lo+n == dst.len() {
            e.cadd_mod(&[tmp], src, out, dirty);
        } else {
            e.cadd_cout(&[tmp], src, out, dst[lo+n], dirty);
        }
        e.ccx(en, bit, tmp);
    }
}

// Signed division with a rotating register. Only the quotient taps
// are enabled. All other operations are reversed with the taps intact.
#[allow(clippy::too_many_arguments)]
fn signed_digits(e: &mut Emit, en: u16, rem: &[u16], divisor: &[u16], q: &[u16],
                 first_low: Option<u16>, incoming: Option<&[u16]>,
                 range: Option<(usize,&[u16],u16)>, pool: &[u16]) {
    let w = divisor.len();
    debug_assert_eq!(rem.len(),w+1);
    let mut ring=rem.to_vec();
    let mut steps=Vec::new();
    let mut on=en;
    for i in (0..q.len()).rev() {
        let first=i+1==q.len();
        let prev=if first { None } else { Some(q[i+1]) };
        let feed=if let Some(bit)=prev {
            if let Some(low)=first_low.filter(|_|i+2==q.len()) {
                ring.rotate_right(1);
                ring[0]=low;
                None
            } else {
                ring.rotate_right(1);
                Some((bit,incoming.map(|x|x[i])))
            }
        } else { None };
        let gate=if let Some((span,delta,active))=range {
            if i+1<span {
                on=active;
                Some((span-2-i,delta,active))
            } else {None}
        } else {None};
        let step=|u: &mut Emit, b: &[u16]| {
            if let Some((j,d,c))=gate {
                if j==0 { u.cx(en,c); }
                let neg:Vec<_>=d.iter().enumerate().filter_map(|(k,&v)| (j>>k&1==0).then_some(v)).collect();
                u.xs(&neg);
                u.mcx_dirty(&[&[en][..],d].concat(),c,pool);
                u.xs(&neg);
            }
            if let Some((bit,x))=feed {
                // Old sign XOR the previous decision is one. The
                // two-word numerator takes zeros after its low bit.
                if first_low.is_some() { u.x(b[0]); }
                u.cx(bit,b[0]);
                if let Some(v)=x { u.cx(v,b[0]); }
            }
            let flip=|s: &mut Emit| {
                if let Some(z)=prev { for &v in b { s.cx(z,v); } }
                else { s.xs(b); }
            };
            flip(u);
            if i!=0 || divisor.contains(&on) {
                u.add_cout(divisor,&b[..w],b[w]);
            }
            flip(u);
        };
        let b=ring.clone();
        step(e,&b);
        e.cx(on,q[i]);
        e.ccx(on,b[w],q[i]);
        if i==0 && !divisor.contains(&on) {
            // The final low difference is never consumed. Read the
            // carry into the quotient and reverse just the setup.
            if let Some(z)=prev { for &v in &b[..w] {e.cx(z,v);} }
            else {e.xs(&b[..w]);}
            e.xs(&b[..w]);
            e.clt(&[on],&b[..w],divisor,q[i],pool);
            e.xs(&b[..w]);
            if let Some(z)=prev { for &v in &b[..w] {e.cx(z,v);} }
            else {e.xs(&b[..w]);}
            e.reverse(|s|step(s,&b));
            break;
        }
        steps.push((b,feed,prev,gate));
    }
    for (b,feed,prev,gate) in steps.into_iter().rev() {
        let flip=|s: &mut Emit| {
            if let Some(z)=prev { for &v in &b { s.cx(z,v); } }
            else { s.xs(&b); }
        };
        flip(e);
        e.reverse(|s|s.add_cout(divisor,&b[..w],b[w]));
        flip(e);
        if let Some((bit,x))=feed {
            if let Some(v)=x { e.cx(v,b[0]); }
            e.cx(bit,b[0]);
            if first_low.is_some() { e.x(b[0]); }
        }
        if let Some((j,d,c))=gate {
            let neg:Vec<_>=d.iter().enumerate().filter_map(|(k,&v)| (j>>k&1==0).then_some(v)).collect();
            e.xs(&neg);
            e.mcx_dirty(&[&[en][..],d].concat(),c,pool);
            e.xs(&neg);
            if j==0 { e.cx(en,c); }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn bucket_digits(e: &mut Emit, en: u16, rem: &[u16], divisor: &[u16], q: &[u16],
                 _d_lo: usize, span: usize, delta: &[u16], active: u16,
                 tmp: u16, _aux: Option<u16>, pool: &[u16], ones: bool) {
    let win=if ones { rem.to_vec() } else { [&rem[1..],&[tmp]].concat() };
    signed_digits(e,en,&win,divisor,q,(!ones).then_some(rem[0]),None,Some((span,delta,active)),pool);
}

/// Bucketed single-pass `q_hat` (`q_want_mode = false`) or direct `q_want` (`q_want_mode = true`) calculator!
/// Computes exact unshifted quotient (`d_hi + 2` bits) into `q_reg`, leaving `rem, d_prod, d_reg, in_d, tmp_c == 0`.
#[allow(clippy::too_many_arguments)]
fn compute_q_hat_bucket_ex(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_lo: usize,
    d_hi: usize,
    w: usize,
    q_want_mode: bool,
    en_b: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_reg: &[u16],
    rem: &[u16],
    d_prod: &[u16],
    d_reg: &[u16],
    in_d: u16,
    tmp_c: u16,
    and_bit: Option<u16>,
    dirty: &[u16],
) {
    let span = d_hi - d_lo + 1;
    let b_d = d_reg.len();
    let j_hi = k - d_lo;
    let m = r_reg.len();
    assert_eq!(q_reg.len(), d_hi + 2);
    assert_eq!(rem.len(), w + 1);
    assert_eq!(d_prod.len(), w);
    let t_active = &t_big[..j_hi];
    let t_sm_active = &t_small[..j_hi];
    let sh_n = p.n - w;
    let sh_d = p.n - d_lo - w;
    let p_hi = p.p_shr_u128(sh_n) as u64;
    let bias_d = (w.min(j_hi) / 4) as u64;
    let ab_excl: Vec<u16> = and_bit.into_iter().collect();
    let dpool = make_dirty(
        dirty,
        &[],
        &[&[en_b, in_d, tmp_c], &ab_excl, r_reg, t_active, t_sm_active, q_reg, rem, d_prod, d_reg],
    );

    // 1. Load `N_hi` (or `N_want_hi = P_hi + top_mac(r_lo, T) - top_mac(r, t)`) into `rem[0..w+1]`:
    let n_init = |e: &mut Emit| {
        // d_prod and d_reg have no live data until after this load.
        let spare = [d_prod, d_reg, &[in_d], &ab_excl].concat();
        if q_want_mode && sh_n>=t_active.len() && m+t_active.len()<=sh_n+rem.len()
            && spare.len()>=rem.len().max(2) && m>=2 {
            delta_mac(e,r_reg,t_active,t_sm_active,sh_n,rem,&spare,&dpool);
            e.cadd_const_u64(&[en_b], rem, p_hi, &dpool);
            return;
        }
        growing_mac(e, en_b, r_reg, t_sm_active, rem, sh_n, true, tmp_c, &spare, &dpool, 0);
        if q_want_mode {
            e.cadd_const_u64(&[en_b], rem, p_hi, &dpool);
            let _ = emit_mac_prod_hi_clean(e, &[en_b], &r_reg[..m - 1], t_active, rem, sh_n, false, tmp_c, &spare, &dpool);
        } else {
            e.cadd_const_u64(&[en_b], rem, p_hi + 1, &dpool);
        }
    };
    n_init(e);

    // 2. Normalize `t_active` left by `delta = clz(t_active) in 0..span` into `d_reg[0..b_d]`:
    let use_cand = OPT_MAC_CAND.load(Ordering::Relaxed);
    let norm_t = |e: &mut Emit| {
        if use_cand && b_d>1 {
            e.reflected_shift(&t_active[j_hi.saturating_sub(w+span-1)..],d_reg,0,true,&[],None,Some((&[en_b],&[])),&dpool);
        } else {
            for b in (0..b_d).rev() {
                let s = 1usize << b;
                if s < span && s < j_hi {
                    e.zero_test(&[en_b], &t_active[j_hi - s..j_hi], d_reg[b], &dpool);
                    if use_cand {
                        e.crot_left(&[d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    } else {
                        e.crot_left(&[en_b, d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    }
                }
            }
        }
    };
    norm_t(e);

    // 3. Compute `D_hi = top_mac(r_old, T_norm, n - d_lo - w)` (+ `bias_d` in `q_want` mode) into `d_prod[0..w]`:
    let d_init = |e: &mut Emit| {
        first_product(e, en_b, r_reg, t_active, d_prod, sh_d, tmp_c, &dpool);
        if q_want_mode && bias_d > 0 {
            e.cadd_const_u64(&[en_b], d_prod, bias_d, &dpool);
        }
    };
    d_init(e);

    bucket_digits(e,en_b,rem,d_prod,q_reg,d_lo,span,d_reg,in_d,tmp_c,and_bit,&dpool,false);

    // 6. Unshift `q_reg` right by `(span - 1 - delta)` (`rot_right(span - 1)` then `rot_left(delta)`):
    if span > 1 {
        e.crot_right(&[en_b], q_reg, span - 1, &dpool);
        if use_cand && b_d>1 {
            e.reflected_shift(q_reg,d_reg,0,true,&[],None,None,&dpool);
        } else {
            for b in 0..b_d {
                let s = 1usize << b;
                if s < span {
                    if use_cand {
                        e.crot_left(&[d_reg[b]], q_reg, s, &dpool);
                    } else {
                        e.crot_left(&[en_b, d_reg[b]], q_reg, s, &dpool);
                    }
                }
            }
        }
    }

    // 7. Uncompute `d_prod`, un-normalize `t_active` + `d_reg`, uncompute `rem`:
    e.reverse(d_init);
    e.reverse(norm_t);
    e.reverse(n_init);
}

/// Zero-`d_prod` `QhiRange` bucketed `q_hat` calculator (`w = d_hi + 5`, `j_hi > w + 4`, `m > w`):
/// Loads `Q_hi(r_hi) - t_top` into `rem[0..w]` and divides by in-place normalized `T_norm_hi = t_active[j_hi-w..j_hi]`!
#[allow(clippy::too_many_arguments)]
fn compute_q_hat_qhirange(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_lo: usize,
    d_hi: usize,
    w: usize,
    en_b: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_reg: &[u16],
    rem: &[u16],
    d_reg: &[u16],
    in_d: u16,
    c_bit: u16,
    extra_q: &[u16],
    dirty: &[u16],
) {
    let span = d_hi - d_lo + 1;
    let b_d = d_reg.len();
    let j_hi = k - d_lo;
    let m = r_reg.len();
    assert!(j_hi > w + 4 && m > w && span >= 2);
    assert_eq!(q_reg.len(), d_hi + 2);
    assert_eq!(rem.len(), w + 1);
    let r_lo = &r_reg[m - w..m - 1];
    let p_hi = p.p_shr_u128(p.n - (2 * w - 1));
    let t_active = &t_big[..j_hi];
    let t_top = &t_small[k - w + 1..j_hi]; // `w - 1 - d_lo = span + 3` bits, disjoint from `t_small[j_hi..k]` in `rem`!
    let divisor = &t_active[j_hi - w..j_hi];
    let dpool = make_dirty(
        dirty,
        &[],
        &[&[en_b, in_d, c_bit], r_reg, t_active, t_top, q_reg, rem, d_reg, extra_q],
    );

    // 1. Load `Q_hi - t_top` into `rem[0..w]` (`rem[w] == 0`!):
    let use_cand = OPT_MAC_CAND.load(Ordering::Relaxed);
    let n_init = |e: &mut Emit| {
        let loans=[d_reg,&[in_d],&rem[w..]].concat();
        load_reciprocal(e,p,en_b,r_lo,&rem[..w],p_hi,c_bit,false,extra_q,&dpool,false,&loans);
        if let Some((tk, delta)) = current_test_hooks().qrom_plus_delta {
            if tk == k { e.cadd_const_u64(&[en_b], &rem[..w], delta, &dpool); }
        }
        if use_cand && !extra_q.is_empty() {
            e.csub_asym_hybrid(&[en_b], t_top, &rem[..w], c_bit, extra_q, &dpool);
        } else {
            e.csub_asym(&[en_b], t_top, &rem[..w], c_bit, &dpool);
        }
    };
    n_init(e);

    // 2. Normalize `t_active` left by `delta = clz(t_active) in 0..span` into `d_reg[0..b_d]`:
    let norm_t = |e: &mut Emit| {
        if use_cand && b_d>1 {
            e.reflected_shift(&t_active[j_hi.saturating_sub(w+span-1)..],d_reg,0,true,&[],None,Some((&[en_b],&[])),&dpool);
        } else {
            for b in (0..b_d).rev() {
                let s = 1usize << b;
                if s < span && s < j_hi {
                    e.zero_test(&[en_b], &t_active[j_hi - s..j_hi], d_reg[b], &dpool);
                    if use_cand {
                        e.crot_left(&[d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    } else {
                        e.crot_left(&[en_b, d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    }
                }
            }
        }
    };
    norm_t(e);

    // The selected bucket and normalization certify divisor[w-1] = 1.
    bucket_digits(e,en_b,rem,divisor,q_reg,d_lo,span,d_reg,in_d,c_bit,None,&dpool,true);

    // 5. Unshift `q_reg` right by `(span - 1 - delta)`:
    e.crot_right(&[en_b], q_reg, span - 1, &dpool);
    if use_cand && b_d>1 {
        e.reflected_shift(q_reg,d_reg,0,true,&[],None,None,&dpool);
    } else {
        for b in 0..b_d {
            let s = 1usize << b;
            if s < span {
                if use_cand {
                    e.crot_left(&[d_reg[b]], q_reg, s, &dpool);
                } else {
                    e.crot_left(&[en_b, d_reg[b]], q_reg, s, &dpool);
                }
            }
        }
    }

    // 6. Un-normalize `t_active` + `d_reg`, uncompute `rem`:
    e.reverse(norm_t);
    e.reverse(n_init);
}

/// Zero-`d_prod` `QhiRange` `W2 Step 5` check: computes `(out_ehi, out_elo)` in ONE pass (`rem.len() == w + 3`)!
/// Uses the EXACT same `extra_q.len()` as `compute_q_hat_qhirange` so `Q_hi` is bit-for-bit identical in `W1` & `W2`!
#[allow(clippy::too_many_arguments)]
fn centered_check(e:&mut Emit,en:u16,d:&[u16],rem:&[u16],q:&[u16],
                  tmp:u16,active:u16,feed:bool) {
    // Fixed digits of a signed remainder test. Represent R as
    // R-floor(D/2) between shifts to make both directions unconditional.
    let n=rem.len();
    let high=n-1;
    let zeros=[tmp,active,en];
    let h=[&d[1..],&zeros[..n-d.len()]].concat();
    let offset=|s:&mut Emit| s.add_cout(&h,&rem[..high],rem[high]);
    e.x(en);
    e.reverse(offset);
    for &bit in q.iter().rev() {
        e.cx(rem[high-1],rem[high]);
        e.crot_left(&[],rem,1,&[]);
        if feed {e.x(rem[0]);}
        for &b in rem {e.cx(bit,b);}
        e.add_cout(&[&d[..1],&h].concat(),&[&[bit],&rem[..high]].concat(),rem[high]);
        e.cx(d[0],bit);
        for &b in rem {e.cx(bit,b);}
    }
    offset(e);
    e.x(en);
}

#[allow(clippy::too_many_arguments)]
fn check_row(e:&mut Emit,en:u16,d:&[u16],rem:&[u16],bit:u16,tmp:u16,pool:&[u16]) {
    // The helper and the complemented enable are both zero
    // throughout the admitted check. Outside it only the inverse reads them.
    let k=rem.len()-1;
    e.x(en);
    e.csub_cout(&[bit],&[d,&[tmp,en][..k-d.len()]].concat(),&rem[..k],rem[k],pool);
    e.x(en);
}

#[allow(clippy::too_many_arguments)]
fn check_q_hat_qhirange(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_lo: usize,
    d_hi: usize,
    w: usize,
    en_b: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_reg: &[u16],
    rem: &[u16],
    d_reg: &[u16],
    in_d: u16,
    c_bit: u16,
    out_ehi: u16,
    out_elo: u16,
    extra_q: &[u16],
    dirty: &[u16],
) {
    let span = d_hi - d_lo + 1;
    let b_d = d_reg.len();
    let j_hi = k - d_lo;
    let m = r_reg.len();
    assert!(j_hi > w + 4 && m > w && span >= 2);
    assert_eq!(q_reg.len(), d_hi + 2);
    assert_eq!(rem.len(), w + 3);
    let r_lo = &r_reg[m - w..m - 1];
    let p_hi = p.p_shr_u128(p.n - (2 * w - 1));
    let t_active = &t_big[..j_hi];
    let t_top = &t_small[k - w + 1..j_hi];
    let t_norm_hi = &t_active[j_hi - w..j_hi];
    let dpool = make_dirty(
        dirty,
        &[],
        &[&[en_b, in_d, c_bit, out_ehi, out_elo], r_reg, t_active, t_top, q_reg, rem, d_reg, extra_q],
    );

    let use_cand = OPT_MAC_CAND.load(Ordering::Relaxed);
    let step_fwd = |e: &mut Emit| {
        let loans=[d_reg,&[in_d],&rem[w..]].concat();
        load_reciprocal(e,p,en_b,r_lo,&rem[..w],p_hi,c_bit,false,extra_q,&dpool,false,&loans);
        if let Some((tk, delta)) = current_test_hooks().qrom_plus_delta {
            if tk == k { e.cadd_const_u64(&[en_b], &rem[..w], delta, &dpool); }
        }
        if use_cand && !extra_q.is_empty() {
            e.csub_asym_hybrid(&[en_b], t_top, &rem[..w], c_bit, extra_q, &dpool);
        } else {
            e.csub_asym(&[en_b], t_top, &rem[..w], c_bit, &dpool);
        }
        // Only enabled sign and comparison taps escape this computation.
        if use_cand && b_d>1 {
            e.reflected_shift(&t_active[j_hi.saturating_sub(w+span-1)..],d_reg,0,true,&[],None,Some((&[en_b],&[])),&dpool);
        } else {
            for b in (0..b_d).rev() {
                let s = 1usize << b;
                if s < span && s < j_hi {
                    e.zero_test(&[en_b], &t_active[j_hi - s..j_hi], d_reg[b], &dpool);
                    if use_cand {
                        e.crot_left(&[d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    } else {
                        e.crot_left(&[en_b, d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    }
                }
            }
        }
        // Align `q_reg` left by `(span - 1 - delta)`:
        if use_cand && b_d>1 {
            e.reflected_shift(q_reg,d_reg,0,false,&[],None,None,&dpool);
        } else {
            for b in (0..b_d).rev() {
                let s = 1usize << b;
                if s < span {
                    if use_cand {
                        e.crot_right(&[d_reg[b]], q_reg, s, &dpool);
                    } else {
                        e.crot_right(&[en_b, d_reg[b]], q_reg, s, &dpool);
                    }
                }
            }
        }
        e.crot_left(&[], q_reg, span - 1, &dpool);

        // Signed `(w + 3)`-bit shift-and-subtract (`extra_q[0]` clean -> 1-ctrl `csub_asym_hybrid`!):
        check_row(e,en_b,t_norm_hi,rem,q_reg[d_hi + 1],c_bit,&dpool);
        if d_lo>=4 {
            centered_check(e,en_b,t_norm_hi,rem,&q_reg[d_hi-d_lo..d_hi+1],c_bit,in_d,true);
        }else{
        for u in 0..=d_lo {
            e.cx(rem[w + 1], rem[w + 2]);
            e.crot_left(&[], rem, 1, &dpool);
            e.x(rem[0]);
            check_row(e,en_b,t_norm_hi,rem,q_reg[d_hi - u],c_bit,&dpool);
        }
        }
        e.cx(en_b, in_d);
        let mut eq = EqPrefix::new(en_b, d_reg, &[], &dpool);
        // Unused optional digits are zero after quotient alignment.
        for v in 1..span {
            eq.emit_eq(e, v - 1, in_d);
            e.ccx(in_d, rem[w + 1], rem[w + 2]);
            e.crot_left(&[in_d], rem, 1, &dpool);
            e.cx(in_d, rem[0]);
            check_row(e,en_b,t_norm_hi,rem,q_reg[d_hi-d_lo-v],c_bit,&dpool);
        }
        eq.emit_eq(e, span - 1, in_d);
        eq.finish(e);
    };

    step_fwd(e);

    // Read `(out_ehi, out_elo)` from signed `rem in [-T_norm_hi, 2 * T_norm_hi)`:
    e.ccx(en_b, rem[w + 2], out_ehi);
    e.x(rem[w + 2]);
    e.mcx_dirty(&[en_b, rem[w + 2], rem[w]], out_elo, &dpool);
    e.x(rem[w]);
    e.cge(&[en_b, rem[w + 2], rem[w]], &rem[..w], t_norm_hi, out_elo, &dpool);
    e.x(rem[w]);
    e.x(rem[w + 2]);

    e.reverse(step_fwd);
}

/// Unsigned Band C `QhiRange` `W2 Step D` check (`q_1 <= q_hat <= q_1 + 1`, `rem.len() == w + 2`):
/// Computes `out_diff ^= [q_hat == q_1 + 1]` in ONE pass using the exact same `extra_q` as `W1`!
#[allow(clippy::too_many_arguments)]
fn check_q_hat_qhirange_gt_q1(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_lo: usize,
    d_hi: usize,
    w: usize,
    en_b: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_reg: &[u16],
    rem: &[u16],
    d_reg: &[u16],
    in_d: u16,
    c_bit: u16,
    out_diff: u16,
    extra_q: &[u16],
    dirty: &[u16],
) {
    let span = d_hi - d_lo + 1;
    let b_d = d_reg.len();
    let j_hi = k - d_lo;
    let m = r_reg.len();
    assert!(j_hi > w + 4 && m > w && span >= 2);
    assert_eq!(q_reg.len(), d_hi + 2);
    assert_eq!(rem.len(), w + 2);
    let r_lo = &r_reg[m - w..m - 1];
    let p_hi = p.p_shr_u128(p.n - (2 * w - 1));
    let t_active = &t_big[..j_hi];
    let t_top = &t_small[k - w + 1..j_hi];
    let t_norm_hi = &t_active[j_hi - w..j_hi];
    let dpool = make_dirty(
        dirty,
        &[],
        &[&[en_b, in_d, c_bit, out_diff], r_reg, t_active, t_top, q_reg, rem, d_reg, extra_q],
    );

    let use_cand = OPT_MAC_CAND.load(Ordering::Relaxed);
    let step_fwd = |e: &mut Emit| {
        let loans=[d_reg,&[in_d],&rem[w..]].concat();
        load_reciprocal(e,p,en_b,r_lo,&rem[..w],p_hi,c_bit,false,extra_q,&dpool,false,&loans);
        if let Some((tk, delta)) = current_test_hooks().qrom_plus_delta {
            if tk == k { e.cadd_const_u64(&[en_b], &rem[..w], delta, &dpool); }
        }
        if use_cand && !extra_q.is_empty() {
            e.csub_asym_hybrid(&[en_b], t_top, &rem[..w], c_bit, extra_q, &dpool);
        } else {
            e.csub_asym(&[en_b], t_top, &rem[..w], c_bit, &dpool);
        }
        // Only enabled sign and comparison taps escape this computation.
        if use_cand && b_d>1 {
            e.reflected_shift(&t_active[j_hi.saturating_sub(w+span-1)..],d_reg,0,true,&[],None,Some((&[en_b],&[])),&dpool);
        } else {
            for b in (0..b_d).rev() {
                let s = 1usize << b;
                if s < span && s < j_hi {
                    e.zero_test(&[en_b], &t_active[j_hi - s..j_hi], d_reg[b], &dpool);
                    if use_cand {
                        e.crot_left(&[d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    } else {
                        e.crot_left(&[en_b, d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    }
                }
            }
        }
        if use_cand && b_d>1 {
            e.reflected_shift(q_reg,d_reg,0,false,&[],None,None,&dpool);
        } else {
            for b in (0..b_d).rev() {
                let s = 1usize << b;
                if s < span {
                    if use_cand {
                        e.crot_right(&[d_reg[b]], q_reg, s, &dpool);
                    } else {
                        e.crot_right(&[en_b, d_reg[b]], q_reg, s, &dpool);
                    }
                }
            }
        }
        e.crot_left(&[], q_reg, span - 1, &dpool);

        // Unsigned `(w + 2)`-bit shift-and-subtract (`extra_q[0]` clean -> 1-ctrl `csub_asym_hybrid`!):
        check_row(e,en_b,t_norm_hi,rem,q_reg[d_hi + 1],c_bit,&dpool);
        if d_lo>=4 {
            centered_check(e,en_b,t_norm_hi,rem,&q_reg[d_hi-d_lo..d_hi+1],c_bit,in_d,true);
        }else{
        for u in 0..=d_lo {
            e.crot_left(&[], rem, 1, &dpool);
            e.x(rem[0]);
            check_row(e,en_b,t_norm_hi,rem,q_reg[d_hi - u],c_bit,&dpool);
        }
        }
        e.cx(en_b, in_d);
        let mut eq = EqPrefix::new(en_b, d_reg, &[], &dpool);
        // Unused optional digits are zero after quotient alignment.
        for v in 1..span {
            eq.emit_eq(e, v - 1, in_d);
            e.crot_left(&[in_d], rem, 1, &dpool);
            e.cx(in_d, rem[0]);
            check_row(e,en_b,t_norm_hi,rem,q_reg[d_hi-d_lo-v],c_bit,&dpool);
        }
        eq.emit_eq(e, span - 1, in_d);
        eq.finish(e);
    };

    step_fwd(e);

    // `rem in [0, 2 * T_norm_hi)` (`rem[w + 1] == 0`): `q_hat == q_1 + 1` <=> `rem >= T_norm_hi`!
    e.ccx(en_b, rem[w], out_diff);
    e.x(rem[w]);
    // No scratch wire inside the live estimate is assumed clean.
    e.cge(&[en_b, rem[w]], &rem[..w], t_norm_hi, out_diff, &dpool);
    e.x(rem[w]);

    e.reverse(step_fwd);
}

// Equal-precision bands have the same numerator and normalized product.
// Store the optional digits on the leading zeros of the old small
// member, then move them into the released divisor before restoring it.
fn joined_want(e:&mut Emit,p:&WalkParams,k:usize,r:&[u16],big:&[u16],small:&[u16],
               bank:&[u16],free:&[u16],en:u16,lo:usize,hi:usize,w:usize,stride:usize){
    let d=&p.p_lanes;
    let span=hi-lo+1;
    let j=k-lo;
    let f=r[r.len()-1];
    toggle_en_bucket(e,f,big,lo,hi,en,d);
    let t=&big[..j];
    let b=&small[..j];
    let rem=[&bank[j..=k],&free[..w-lo]].concat();
    let (prod,rest)=free[w-lo..].split_at(w);
    let (tag,rest)=rest.split_at(ceil_log2(span));
    let (go,tmp)=(rest[0],rest[1]);
    let fixed=[&big[j..],&rest[2..4]].concat();
    let var:Vec<_>=b.iter().rev().take(span-1).copied().collect();
    let q:Vec<_>=var.iter().rev().chain(&fixed).copied().collect();
    let prepare=|s:&mut Emit| {
        delta_mac(s,r,t,b,p.n-w,&rem,&prod[span-1..],d);
        s.cadd_const_u64(&[en],&rem,p.p_shr_u128(p.n-w) as u64,d);
    };
    prepare(e);
    let norm=|s:&mut Emit| {
        s.reflected_shift(t,tag,0,true,&[],None,Some((&[en],&[])),d);
    };
    norm(e);
    let form=|s:&mut Emit| {
        growing_mac(s,en,r,t,prod,p.n-lo-w,false,tmp,&[],d,0);
        let bias=w.min(j)/4;
        s.cadd_const_u64(&[en],prod,bias as u64,d);
        let upper=&tag[stride.trailing_zeros() as usize..];
        for a in 1..span/stride {
            let delta=bias-w.min(j-a*stride)/4;
            if delta==0 {continue;}
            let neg:Vec<_>=upper.iter().enumerate().filter_map(|(i,&q)|(a>>i&1==0).then_some(q)).collect();
            s.xs(&neg);
            s.csub_const_u64(upper,prod,delta as u64,d);
            s.xs(&neg);
        }
    };
    form(e);
    bucket_digits(e,en,&rem,prod,&q,lo,span,tag,go,tmp,None,d,false);
    e.reverse(form);
    let eq=|s:&mut Emit,i:usize| {
        let neg:Vec<_>=tag.iter().enumerate().filter_map(|(a,&q)|(i>>a&1==0).then_some(q)).collect();
        s.xs(&neg);
        s.mcx_dirty(&[&[en][..],tag].concat(),go,d);
        s.xs(&neg);
    };
    e.cx(en,go);
    for i in 0..span-1 {
        eq(e,i);
        e.cswap(&[go],var[i],prod[span-2-i],d);
    }
    eq(e,span-1);
    let packed=[&prod[..span-1],&fixed].concat();
    e.crot_right(&[en],&packed,span-1,d);
    for (i,&q) in tag.iter().enumerate(){ e.crot_left(&[q],&packed,1<<i,d); }
    e.reverse(norm);
    e.reverse(prepare);
    park_quotient(e,en,bank,t,&packed,d);
    toggle_en_bucket(e,f,big,lo,hi,en,d);
}

/// Direct `T_want = t_old + q_want * T_old` into `t_ext` (`k + 1` bits, ZERO `h_ov`!) for `k = 25..=70`!
fn emit_compute_t_want_bucketed(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    extra_v: &[u16],
) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(p.v_lanes[k]);
    let h = p.h_lanes;
    let en_b = h[0];

    let mut pool_all: Vec<u16> = Vec::with_capacity(4 + extra_v.len());
    pool_all.push(h[1]);
    pool_all.push(h[2]);
    pool_all.push(h[3]);
    pool_all.push(h[4]);
    pool_all.extend_from_slice(extra_v);

    let limit=d_cap.min(k-1);
    let pack=p.n==256 && (25..=58).contains(&k) && (4..=32).contains(&limit);
    let last=pool_all.len()-1;
    let bank=[&t_ext[..],&pool_all[last..]].concat();
    let plan=bucket_plan_qwant(p,k,d_cap);
    let mut skip=0;
    for (idx,bkt) in plan.iter().enumerate() {
        if idx<skip {continue;}
        let bkt=*bkt;
        let DBucket::Range { d_lo, d_hi, w } = bkt else { unreachable!() };
        let stride=d_hi-d_lo+1;
        if pack && limit==24 && stride.is_power_of_two() {
            let mut end=d_hi;
            for b in &plan[idx+1..] {
                if let &DBucket::Range{d_lo:l,d_hi:h,w:z}=b {
                    let span=h-d_lo+1;
                    if z!=w || h+1-l!=stride || 2*w-d_lo+ceil_log2(span)+4>pool_all.len(){break;}
                    end=h;
                }
            }
            if end>d_hi {
                joined_want(e,p,k,r_reg,t_big,&t_small,&bank,&pool_all,en_b,d_lo,end,w,stride);
                skip=idx+(end+1-d_lo)/stride;
                continue;
            }
        }
        let span = d_hi - d_lo + 1;
        let b_d = ceil_log2(span);
        let j_hi = k - d_lo;
        let dpool_en = make_dirty(&p.p_lanes, extra_v, &[&[en_b, r_reg[m - 1]], t_big]);
        toggle_en_bucket(e, r_reg[m - 1], t_big, d_lo, d_hi, en_b, &dpool_en);

        let mut pos = 0usize;
        let mut q_reg: Vec<u16> = Vec::with_capacity(d_hi + 2);
        q_reg.extend_from_slice(&t_big[j_hi..k]);
        q_reg.extend_from_slice(&pool_all[pos..pos + span + 1]);
        pos += span + 1;

        let scratch = &pool_all[pos..];
        let mut sp = 0usize;
        let mut rem: Vec<u16> = Vec::with_capacity(w + 1);
        rem.extend_from_slice(&t_small[j_hi..k]);
        rem.push(p.v_lanes[k]);
        let rem_more = (w + 1).saturating_sub(rem.len());
        rem.extend_from_slice(&scratch[sp..sp + rem_more]);
        sp += rem_more;
        let d_prod = &scratch[sp..sp + w]; sp += w;
        let d_reg = &scratch[sp..sp + b_d]; sp += b_d;
        let in_d = scratch[sp]; sp += 1;
        let tmp_c = scratch[sp]; sp += 1;
        let ab_q = scratch.get(sp).copied();
        let dpool_q = make_dirty(&p.p_lanes, &scratch[(sp + 1).min(scratch.len())..], &[&[en_b, p.sig_lane]]);

        compute_q_hat_bucket_ex(
            e, p, k, d_lo, d_hi, w, true, en_b, r_reg, t_big, &t_small,
            &q_reg, &rem, d_prod, d_reg, in_d, tmp_c, ab_q, &dpool_q,
        );

        let ok_bit = pool_all[pos];
        let and_bit = pool_all.get(pos + 1).copied();
        let ab_excl: Vec<u16> = and_bit.into_iter().collect();
        let dpool_dm = make_dirty(
            &p.p_lanes,
            &pool_all[(pos + 2).min(pool_all.len())..],
            &[&[en_b, ok_bit, p.sig_lane], &ab_excl, &t_ext, &t_big[..j_hi], &q_reg],
        );
        if pack {
            park_quotient(e,en_b,&bank,&t_big[..j_hi],&q_reg,&p.p_lanes);
        } else { e.reverse(|sub| {
            sub.divmod_inplace_any_d(&[en_b], &t_ext, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
        }); }

        toggle_en_bucket(e, r_reg[m - 1], t_big, d_lo, d_hi, en_b, &dpool_en);
    }
    if pack {
        e.reverse(|s|packed_division(s,r_reg[m-1],en_b,&bank,t_big,limit,&pool_all[..last],&p.p_lanes));
    }
}

/// Single-pass `W2` bucket check: given `q_reg` ALREADY holding `q_want in {q_hat - 1, q_hat, q_hat + 1}`,
/// computes BOTH `out_ehi ^= en_b & [q_want == q_hat + 1]` AND `out_elo ^= en_b & [q_want == q_hat - 1]`
/// in ONE pass with ZERO `q_hat_tmp` register! Requires `rem.len() == w + 3` (signed 2's complement).
#[allow(clippy::too_many_arguments)]
fn check_q_hat_bucket(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_lo: usize,
    d_hi: usize,
    w: usize,
    en_b: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_reg: &[u16],
    rem: &[u16],
    d_prod: &[u16],
    d_reg: &[u16],
    in_d: u16,
    tmp_c: u16,
    out_ehi: u16,
    out_elo: u16,
    and_bit: Option<u16>,
    dirty: &[u16],
) {
    let span = d_hi - d_lo + 1;
    let b_d = d_reg.len();
    let j_hi = k - d_lo;
    assert_eq!(q_reg.len(), d_hi + 2);
    assert_eq!(rem.len(), w + 3);
    assert_eq!(d_prod.len(), w);
    let t_active = &t_big[..j_hi];
    let t_sm_active = &t_small[..j_hi];
    let sh_n = p.n - w;
    let sh_d = p.n - d_lo - w;
    let p_hi = p.p_shr_u128(sh_n) as u64;
    let ab_excl: Vec<u16> = and_bit.into_iter().collect();
    let dpool = make_dirty(
        dirty,
        &[],
        &[&[en_b, in_d, tmp_c, out_ehi, out_elo], &ab_excl, r_reg, t_active, t_sm_active, q_reg, rem, d_prod, d_reg],
    );

    let use_cand = OPT_MAC_CAND.load(Ordering::Relaxed);
    let step_fwd = |e: &mut Emit| {
        // 1. Load `N_hi` into `rem[0..w+3]`:
        let spare = [d_prod, d_reg, &[in_d], &ab_excl].concat();
        growing_mac(e, en_b, r_reg, t_sm_active, rem, sh_n, true, tmp_c, &spare, &dpool, 0);
        e.cadd_const_u64(&[en_b], rem, p_hi + 1, &dpool);

        // 2. Normalize `t_active` -> `d_reg`, compute `D_hi` into `d_prod`:
        // Only enabled sign and comparison taps escape this computation.
        if use_cand && b_d>1 {
            e.reflected_shift(&t_active[j_hi.saturating_sub(w+span-1)..],d_reg,0,true,&[],None,Some((&[en_b],&[])),&dpool);
        } else {
            for b in (0..b_d).rev() {
                let s = 1usize << b;
                if s < span && s < j_hi {
                    e.zero_test(&[en_b], &t_active[j_hi - s..j_hi], d_reg[b], &dpool);
                    if use_cand {
                        e.crot_left(&[d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    } else {
                        e.crot_left(&[en_b, d_reg[b]], &t_active[j_hi.saturating_sub(w+span-1)..], s, &dpool);
                    }
                }
            }
        }
        first_product(e, en_b, r_reg, t_active, d_prod, sh_d, tmp_c, &dpool);

        // 3. Align `q_reg` left by `(span - 1 - delta)` (`rot_right(delta)` then `rot_left(span - 1)`):
        if span > 1 {
            if use_cand && b_d>1 {
                e.reflected_shift(q_reg,d_reg,0,false,&[],None,None,&dpool);
            } else {
                for b in (0..b_d).rev() {
                    let s = 1usize << b;
                    if s < span {
                        if use_cand {
                            e.crot_right(&[d_reg[b]], q_reg, s, &dpool);
                        } else {
                            e.crot_right(&[en_b, d_reg[b]], q_reg, s, &dpool);
                        }
                    }
                }
            }
            e.crot_left(&[], q_reg, span - 1, &dpool);
        }

        // 4. Signed `(w + 3)`-bit shift-and-subtract `N_hi * 2^{d_lo + delta} - q_want * D_hi`:
        // 4a. `s = d + 1`:
        check_row(e,en_b,d_prod,&rem[1..w + 3],q_reg[d_hi + 1],tmp_c,&dpool);
        // 4b. `s = d`:
        check_row(e,en_b,d_prod,rem,q_reg[d_hi],tmp_c,&dpool);
        // 4c. Fixed `u = 1..=d_lo`: reversible arithmetic left shift (`rem[w+2] == rem[w+1]` before every shift!)
        if d_lo>=4 {
            centered_check(e,en_b,d_prod,rem,&q_reg[d_hi-d_lo..d_hi],tmp_c,in_d,false);
        }else{
        for u in 1..=d_lo {
            e.cx(rem[w + 1], rem[w + 2]);
            e.crot_left(&[], rem, 1, &dpool);
            check_row(e,en_b,d_prod,rem,q_reg[d_hi - u],tmp_c,&dpool);
        }
        // 4d. Dynamic `v = 1..span`:
        }
        e.cx(en_b, in_d);
        let mut eq = EqPrefix::new(en_b, d_reg, &[], &dpool);
        // Unused optional digits are zero after quotient alignment.
        for v in 1..span {
            eq.emit_eq(e, v - 1, in_d);
            e.ccx(in_d, rem[w + 1], rem[w + 2]);
            e.crot_left(&[in_d], rem, 1, &dpool);
            check_row(e,en_b,d_prod,rem,q_reg[d_hi-d_lo-v],tmp_c,&dpool);
        }
        eq.emit_eq(e, span - 1, in_d);
        eq.finish(e);
    };

    step_fwd(e);

    // Read `(out_ehi, out_elo)` from final signed `rem in [-D_hi, 2 * D_hi)`:
    // - `rem < 0` <=> `rem[w + 2] == 1` <=> `q_want == q_hat + 1` (`out_ehi`)
    // - `rem >= D_hi` <=> `rem[w + 2] == 0 && (rem[w] == 1 || rem[0..w] >= d_prod)` <=> `q_want == q_hat - 1` (`out_elo`)
    e.ccx(en_b, rem[w + 2], out_ehi);
    e.x(rem[w + 2]);
    e.mcx_dirty(&[en_b, rem[w + 2], rem[w]], out_elo, &dpool);
    e.x(rem[w]);
    e.cge(&[en_b, rem[w + 2], rem[w]], &rem[..w], d_prod, out_elo, &dpool);
    e.x(rem[w]);
    e.x(rem[w + 2]);

    e.reverse(step_fwd);
}

/// Bucketed `T_hat = t_old + q_hat * T_old` into `[t_ext, h_ov]` (`h_ov = h[3]`) for Band A `W1 Step 1` & `W2 Step 6`!
/// Uses the exact same `bucket_plan(p, k, d_cap)` as `emit_w2_step5_bucketed`!
fn emit_compute_t_hat_bucketed(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    extra_v: &[u16],
) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(p.v_lanes[k]);
    let h = p.h_lanes;
    let en_b = h[0];
    let ov_q = h[3];
    let mut t_ext_ov = t_ext.clone();
    t_ext_ov.push(ov_q);

    // Pool of clean bits available when `en_b == 1` (`h[1], h[2], h[4]` + `extra_v`; plus `ov_q = h[3]` during `compute_q_hat`!):
    let mut pool_all: Vec<u16> = Vec::with_capacity(3 + extra_v.len());
    pool_all.push(h[1]);
    pool_all.push(h[2]);
    pool_all.push(h[4]);
    pool_all.extend_from_slice(extra_v);

    let plan=bucket_plan(p, k, d_cap);
    let limit=plan.last().map_or(0, |b| match b { DBucket::Range{d_hi,..}|DBucket::QhiRange{d_hi,..}=>d_hi+1, DBucket::ExactSingle{d}=>d+1 });
    let limit=limit.min(k.saturating_sub(1));
    let pack=p.n==256 && k>=12 && (4..=32).contains(&limit) && k>limit && p.p_lanes.len()>=64 && pool_all.len()>=4;
    let divide=|s: &mut Emit| packed_division(s,r_reg[m - 1],en_b,&t_ext_ov,t_big,limit,&pool_all,&p.p_lanes);
    for bkt in plan {
        match bkt {
            DBucket::Range { d_lo, d_hi, w } => {
                let span = d_hi - d_lo + 1;
                let b_d = ceil_log2(span);
                let j_hi = k - d_lo;
                let dpool_en = make_dirty(&p.p_lanes, extra_v, &[&[en_b, r_reg[m - 1]], t_big]);
                toggle_en_bucket(e, r_reg[m - 1], t_big, d_lo, d_hi, en_b, &dpool_en);

                // Allocate `q_reg` (`d_hi + 2`: `t_big[j_hi..k]` + `span + 1` from `pool_all`),
                // then during `compute_q_hat_bucket` we ALSO have `ov_q = h[3]` clean!
                let mut pos = 0usize;
                let mut q_reg: Vec<u16> = Vec::with_capacity(d_hi + 2);
                q_reg.extend_from_slice(&t_big[j_hi..k]);
                q_reg.extend_from_slice(&pool_all[pos..pos + span + 1]);
                pos += span + 1;

                // Clean scratch pool for `rem, d_prod, d_reg, in_d, tmp_c`: `&pool_all[pos..]` + `[ov_q]`
                let scratch = &pool_all[pos..];
                let mut sp = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w + 1);
                rem.extend_from_slice(&t_small[j_hi..k]);
                rem.push(p.v_lanes[k]);
                let rem_more = (w + 1).saturating_sub(rem.len());
                rem.extend_from_slice(&scratch[sp..sp + rem_more]);
                sp += rem_more;
                let d_prod = &scratch[sp..sp + w]; sp += w;
                let d_reg = &scratch[sp..sp + b_d]; sp += b_d;
                let in_d = scratch[sp]; sp += 1;
                let tmp_c = scratch[sp]; sp += 1;
                let ab_q = scratch.get(sp).copied();
                let dpool_q = make_dirty(&p.p_lanes, &scratch[(sp + 1).min(scratch.len())..], &[&[en_b, p.sig_lane]]);

                compute_q_hat_bucket_ex(
                    e, p, k, d_lo, d_hi, w, false, en_b, r_reg, t_big, &t_small,
                    &q_reg, &rem, d_prod, d_reg, in_d, tmp_c, ab_q, &dpool_q,
                );

                // Consume `q_reg` into `t_ext_ov` (`T_hat = t_old + q_hat * T_old`) via `play_rev(divmod_inplace_any_d)`!
                let ok_bit = pool_all[pos];
                let and_bit = pool_all.get(pos + 1).copied();
                let ab_excl: Vec<u16> = and_bit.into_iter().collect();
                let dpool_dm = make_dirty(
                    &p.p_lanes,
                    &pool_all[(pos + 2).min(pool_all.len())..],
                    &[&[en_b, ok_bit, p.sig_lane], &ab_excl, &t_ext_ov, &t_big[..j_hi], &q_reg],
                );
                if pack { park_quotient(e,en_b,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.reverse(|sub| {
                        sub.divmod_inplace_any_d(&[en_b], &t_ext_ov, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                    });
                }

                toggle_en_bucket(e, r_reg[m - 1], t_big, d_lo, d_hi, en_b, &dpool_en);
            }
            DBucket::QhiRange { d_lo, d_hi, w } => {
                let span = d_hi - d_lo + 1;
                let b_d = ceil_log2(span);
                let j_hi = k - d_lo;
                let dpool_en = make_dirty(&p.p_lanes, extra_v, &[&[en_b, r_reg[m - 1]], t_big]);
                toggle_en_bucket(e, r_reg[m - 1], t_big, d_lo, d_hi, en_b, &dpool_en);

                let mut pos = 0usize;
                let mut q_reg: Vec<u16> = Vec::with_capacity(d_hi + 2);
                q_reg.extend_from_slice(&t_big[j_hi..k]);
                q_reg.extend_from_slice(&pool_all[pos..pos + span + 1]);
                pos += span + 1;

                let scratch = &pool_all[pos..];
                let mut sp = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w + 1);
                rem.extend_from_slice(&t_small[j_hi..k]);
                rem.push(p.v_lanes[k]);
                let rem_more = (w + 1).saturating_sub(rem.len());
                rem.extend_from_slice(&scratch[sp..sp + rem_more]);
                sp += rem_more;
                let d_reg = &scratch[sp..sp + b_d]; sp += b_d;
                let in_d = scratch[sp]; sp += 1;
                let c_bit = scratch[sp]; sp += 1;
                // Cap `extra_q` to EXACT `W2 Step 5` slack so `Q_hi` Path 2/3 choice is bit-for-bit identical in W1 & W2!
                let rem_w2_more = (w + 3).saturating_sub(d_lo + 1);
                let w2_slack = (1 + extra_v.len()).saturating_sub((span + 1) + rem_w2_more + b_d + 2);
                let extra_q = &scratch[sp..sp + w2_slack.min(scratch.len() - sp)];

                compute_q_hat_qhirange(
                    e, p, k, d_lo, d_hi, w, en_b, r_reg, t_big, &t_small,
                    &q_reg, &rem, d_reg, in_d, c_bit, extra_q, &p.p_lanes,
                );

                let ok_bit = pool_all[pos];
                let and_bit = pool_all.get(pos + 1).copied();
                let ab_excl: Vec<u16> = and_bit.into_iter().collect();
                let dpool_dm = make_dirty(
                    &p.p_lanes,
                    &pool_all[(pos + 2).min(pool_all.len())..],
                    &[&[en_b, ok_bit, p.sig_lane], &ab_excl, &t_ext_ov, &t_big[..j_hi], &q_reg],
                );
                if pack { park_quotient(e,en_b,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.reverse(|sub| {
                        sub.divmod_inplace_any_d(&[en_b], &t_ext_ov, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                    });
                }

                toggle_en_bucket(e, r_reg[m - 1], t_big, d_lo, d_hi, en_b, &dpool_en);
            }
            DBucket::ExactSingle { d } => {
                let j = k - d;
                let toggle_en_d = |e: &mut Emit| {
                    let dpool_e = make_dirty(&p.p_lanes, extra_v, &[&[en_b, r_reg[m - 1]], t_big]);
                    e.xs(&t_big[j..k]);
                    let mut cc = Vec::with_capacity(d + 2);
                    cc.push(r_reg[m - 1]);
                    cc.push(t_big[j - 1]);
                    cc.extend_from_slice(&t_big[j..k]);
                    e.mcx_dirty(&cc, en_b, &dpool_e);
                    e.xs(&t_big[j..k]);
                };
                toggle_en_d(e);
                let mut q_reg: Vec<u16> = Vec::with_capacity(d + 2);
                q_reg.extend_from_slice(&t_big[j..k]);
                q_reg.push(h[1]);
                q_reg.push(h[2]);
                let mut rem: Vec<u16> = Vec::with_capacity(d + 4);
                rem.extend_from_slice(&t_small[j..k]);
                rem.push(p.v_lanes[k]);
                rem.push(h[4]);
                rem.push(extra_v[0]);
                rem.push(extra_v[1]);
                let c_bit = extra_v[2];
                let extra_q = &extra_v[3..];
                compute_q_hat_d_exact(
                    e, p, k, d, en_b, r_reg, t_big, &t_small, &q_reg, &rem,
                    c_bit, false, extra_q, &p.p_lanes,
                );
                let dpool_dm = make_dirty(&p.p_lanes, extra_v, &[&[en_b, h[4], p.sig_lane], &t_ext_ov, t_big, &q_reg]);
                if pack && j>1 { park_quotient(e,en_b,&t_ext_ov,&t_big[..j],&q_reg,&p.p_lanes); } else if j == 1 {
                    e.mcx_dirty(&[en_b, p.sig_lane], t_ext_ov[0], &dpool_dm);
                    for i in 0..q_reg.len() {
                        e.cswap(&[en_b], q_reg[i], t_ext_ov[i], &dpool_dm);
                    }
                    e.cinc_dirty(&[en_b, p.sig_lane], &t_ext_ov, &dpool_dm);
                } else {
                    e.reverse(|sub| {
                        sub.divmod_with_leading_one(en_b, &t_ext_ov, &t_big[..j], &q_reg, Some(h[4]), &dpool_dm);
                    });
                }
                toggle_en_d(e);
            }
        }
    }
    if pack {
        e.reverse(divide);
    }
}

/// Fused `W2 Band A` Step 5: directly converts `T_want -> ([T_hat, h_ov = h[3]], h_ehi = h[1], h_elo = h[2])`
/// (ZERO `play_rev(compute_q_hat)` inside Step 5, ZERO Step 6 forward rebuild!)
fn emit_w2_step5_bucketed(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    t_ext: &[u16],
    extra_v: &[u16],
) {
    let h = p.h_lanes;
    let en_b = h[0];
    let h_ehi = h[1];
    let h_elo = h[2];
    let h_ov = h[3];
    let f1 = r_reg[r_reg.len() - 1];
    let mut t_ext_ov = t_ext.to_vec();
    t_ext_ov.push(h_ov);

    let mut pool_all: Vec<u16> = Vec::with_capacity(1 + extra_v.len());
    pool_all.push(h[4]);
    pool_all.extend_from_slice(extra_v);

    let plan=bucket_plan(p, k, d_cap);
    let limit=plan.last().map_or(0, |b| match b { DBucket::Range{d_hi,..}|DBucket::QhiRange{d_hi,..}=>d_hi+1, DBucket::ExactSingle{d}=>d+1 });
    let limit=limit.min(k.saturating_sub(1));
    let pack=p.n==256 && k>=12 && (4..=32).contains(&limit) && k>limit && p.p_lanes.len()>=64 && pool_all.len()>=4;
    let divide=|s: &mut Emit| packed_division(s,f1,en_b,&t_ext_ov,t_big,limit,&pool_all,&p.p_lanes);
    if pack { divide(e); }
    for bkt in plan {
        match bkt {
            DBucket::Range { d_lo, d_hi, w } => {
                let span = d_hi - d_lo + 1;
                let b_d = ceil_log2(span);
                let j_hi = k - d_lo;
                let dpool_en = make_dirty(&p.p_lanes, extra_v, &[&[en_b, f1, h_ehi, h_elo, h_ov], t_big]);
                toggle_en_bucket(e, f1, t_big, d_lo, d_hi, en_b, &dpool_en);

                let mut pos = 0usize;
                let mut q_reg: Vec<u16> = Vec::with_capacity(d_hi + 2);
                q_reg.extend_from_slice(&t_big[j_hi..k]);
                q_reg.extend_from_slice(&pool_all[pos..pos + span + 1]);
                pos += span + 1;

                // 1. `divmod_inplace_any_d`: `(T_want, 0) -> (t_old, q_want)`!
                let ok_bit = pool_all[pos];
                let and_bit = pool_all.get(pos + 1).copied();
                let ab_excl: Vec<u16> = and_bit.into_iter().collect();
                let dpool_dm = make_dirty(
                    &p.p_lanes,
                    &pool_all[(pos + 2).min(pool_all.len())..],
                    &[&[en_b, h_ehi, h_elo, h_ov, ok_bit, p.sig_lane], &ab_excl, &t_ext_ov, &t_big[..j_hi], &q_reg],
                );
                if pack { park_quotient(e,en_b,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.divmod_inplace_any_d(&[en_b], t_ext, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                }

                let scratch = &pool_all[pos..];
                let mut sp = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w + 3);
                rem.extend_from_slice(&t_small[j_hi..k]);
                rem.push(p.v_lanes[k]);
                let rem_more = (w + 3).saturating_sub(rem.len());
                rem.extend_from_slice(&scratch[sp..sp + rem_more]);
                sp += rem_more;
                let d_prod = &scratch[sp..sp + w]; sp += w;
                let d_reg = &scratch[sp..sp + b_d]; sp += b_d;
                let in_d = scratch[sp]; sp += 1;
                let tmp_c = scratch[sp]; sp += 1;
                let ab_q = scratch.get(sp).copied();
                let dpool_q = make_dirty(&p.p_lanes, &scratch[(sp + 1).min(scratch.len())..], &[&[en_b, h_ehi, h_elo, h_ov, p.sig_lane]]);

                // 2. Compute `(h_ehi, h_elo)` in ONE pass, adjust `q_want -> q_hat`, consume directly into `[t_ext, h_ov] = T_hat`!
                check_q_hat_bucket(
                    e, p, k, d_lo, d_hi, w, en_b, r_reg, t_big, t_small,
                    &q_reg, &rem, d_prod, d_reg, in_d, tmp_c, h_ehi, h_elo, ab_q, &dpool_q,
                );
                if OPT_MAC_CAND.load(Ordering::Relaxed) && !scratch[sp..].is_empty() {
                    let adj_clean = &scratch[sp..];
                    let dpool_adj = make_dirty(&p.p_lanes, &[], &[&[en_b, h_ehi, h_elo, h_ov], &q_reg, adj_clean]);
                    e.cinc_hybrid(&[en_b, h_elo], &q_reg, adj_clean, &dpool_adj);
                    e.cdec_hybrid(&[en_b, h_ehi], &q_reg, adj_clean, &dpool_adj);
                } else {
                    let dpool_adj = make_dirty(&p.p_lanes, &scratch[sp..], &[&[en_b, h_ehi, h_elo, h_ov], &q_reg]);
                    e.cinc_dirty(&[en_b, h_elo], &q_reg, &dpool_adj);
                    e.cdec_dirty(&[en_b, h_ehi], &q_reg, &dpool_adj);
                }
                if pack { park_quotient(e,en_b,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.reverse(|sub| {
                        sub.divmod_inplace_any_d(&[en_b], &t_ext_ov, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                    });
                }

                toggle_en_bucket(e, f1, t_big, d_lo, d_hi, en_b, &dpool_en);
            }
            DBucket::QhiRange { d_lo, d_hi, w } => {
                let span = d_hi - d_lo + 1;
                let b_d = ceil_log2(span);
                let j_hi = k - d_lo;
                let dpool_en = make_dirty(&p.p_lanes, extra_v, &[&[en_b, f1, h_ehi, h_elo, h_ov], t_big]);
                toggle_en_bucket(e, f1, t_big, d_lo, d_hi, en_b, &dpool_en);

                let mut pos = 0usize;
                let mut q_reg: Vec<u16> = Vec::with_capacity(d_hi + 2);
                q_reg.extend_from_slice(&t_big[j_hi..k]);
                q_reg.extend_from_slice(&pool_all[pos..pos + span + 1]);
                pos += span + 1;

                let ok_bit = pool_all[pos];
                let and_bit = pool_all.get(pos + 1).copied();
                let ab_excl: Vec<u16> = and_bit.into_iter().collect();
                let dpool_dm = make_dirty(
                    &p.p_lanes,
                    &pool_all[(pos + 2).min(pool_all.len())..],
                    &[&[en_b, h_ehi, h_elo, h_ov, ok_bit, p.sig_lane], &ab_excl, &t_ext_ov, &t_big[..j_hi], &q_reg],
                );
                if pack { park_quotient(e,en_b,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.divmod_inplace_any_d(&[en_b], t_ext, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                }

                let scratch = &pool_all[pos..];
                let mut sp = 0usize;
                let mut rem: Vec<u16> = Vec::with_capacity(w + 3);
                rem.extend_from_slice(&t_small[j_hi..k]);
                rem.push(p.v_lanes[k]);
                let rem_more = (w + 3).saturating_sub(rem.len());
                rem.extend_from_slice(&scratch[sp..sp + rem_more]);
                sp += rem_more;
                let d_reg = &scratch[sp..sp + b_d]; sp += b_d;
                let in_d = scratch[sp]; sp += 1;
                let c_bit = scratch[sp]; sp += 1;
                let extra_q = &scratch[sp..];

                check_q_hat_qhirange(
                    e, p, k, d_lo, d_hi, w, en_b, r_reg, t_big, t_small,
                    &q_reg, &rem, d_reg, in_d, c_bit, h_ehi, h_elo, extra_q, &p.p_lanes,
                );
                if OPT_MAC_CAND.load(Ordering::Relaxed) && !extra_q.is_empty() {
                    let dpool_adj = make_dirty(&p.p_lanes, &[], &[&[en_b, h_ehi, h_elo, h_ov], &q_reg, extra_q]);
                    e.cinc_hybrid(&[en_b, h_elo], &q_reg, extra_q, &dpool_adj);
                    e.cdec_hybrid(&[en_b, h_ehi], &q_reg, extra_q, &dpool_adj);
                } else {
                    let dpool_adj = make_dirty(&p.p_lanes, extra_q, &[&[en_b, h_ehi, h_elo, h_ov], &q_reg]);
                    e.cinc_dirty(&[en_b, h_elo], &q_reg, &dpool_adj);
                    e.cdec_dirty(&[en_b, h_ehi], &q_reg, &dpool_adj);
                }
                if pack { park_quotient(e,en_b,&t_ext_ov,&t_big[..j_hi],&q_reg,&p.p_lanes); } else {
                    e.reverse(|sub| {
                        sub.divmod_inplace_any_d(&[en_b], &t_ext_ov, &t_big[..j_hi], &q_reg, ok_bit, and_bit, &dpool_dm);
                    });
                }

                toggle_en_bucket(e, f1, t_big, d_lo, d_hi, en_b, &dpool_en);
            }
            DBucket::ExactSingle { d } => {
                let j = k - d;
                let toggle_en_d = |e: &mut Emit| {
                    let dpool_e = make_dirty(&p.p_lanes, extra_v, &[&[en_b, f1, h_ehi, h_elo, h_ov], t_big]);
                    e.xs(&t_big[j..k]);
                    let mut cc = Vec::with_capacity(d + 2);
                    cc.push(f1);
                    cc.push(t_big[j - 1]);
                    cc.extend_from_slice(&t_big[j..k]);
                    e.mcx_dirty(&cc, en_b, &dpool_e);
                    e.xs(&t_big[j..k]);
                };
                toggle_en_d(e);
                let mut q_final: Vec<u16> = Vec::with_capacity(d + 2);
                q_final.extend_from_slice(&t_big[j..k]);
                q_final.push(h[4]);
                q_final.push(extra_v[0]);
                let dpool_dm = make_dirty(&p.p_lanes, &extra_v[2..], &[&[en_b, h_ehi, h_elo, h_ov, extra_v[1], p.sig_lane], &t_ext_ov, t_big, &q_final]);
                if pack && j>1 { park_quotient(e,en_b,&t_ext_ov,&t_big[..j],&q_final,&p.p_lanes); } else if j == 1 {
                    e.cdec_dirty(&[en_b, p.sig_lane], t_ext, &dpool_dm);
                    for i in 0..q_final.len() {
                        e.cswap(&[en_b], q_final[i], t_ext[i], &dpool_dm);
                    }
                    e.mcx_dirty(&[en_b, p.sig_lane], t_ext[0], &dpool_dm);
                } else {
                    e.divmod_with_leading_one(en_b, t_ext, &t_big[..j], &q_final, Some(extra_v[1]), &dpool_dm);
                }
                let mut rem: Vec<u16> = Vec::with_capacity(d + 4);
                rem.extend_from_slice(&t_small[j..k]);
                rem.push(p.v_lanes[k]);
                rem.push(extra_v[1]);
                rem.push(extra_v[2]);
                rem.push(extra_v[3]);
                let top3 = [extra_v[4], extra_v[5], extra_v[6]];
                let tmp_c = extra_v[7];
                let extra_q = &extra_v[8..];
                let dpool_q = make_dirty(&p.p_lanes, extra_q, &[&[en_b, h_ehi, h_elo, h_ov, tmp_c], &q_final, &rem, &top3]);
                check_q_hat_vs_qwant_d_exact(
                    e, p, k, d, en_b, r_reg, t_big, t_small, &q_final, &rem,
                    top3, tmp_c, h_ehi, h_elo, extra_q, &p.p_lanes,
                );
                e.cinc_dirty(&[en_b, h_elo], &q_final, &dpool_q);
                e.cdec_dirty(&[en_b, h_ehi], &q_final, &dpool_q);
                if pack && j>1 { park_quotient(e,en_b,&t_ext_ov,&t_big[..j],&q_final,&p.p_lanes); } else if j == 1 {
                    e.mcx_dirty(&[en_b, p.sig_lane], t_ext_ov[0], &dpool_dm);
                    for i in 0..q_final.len() {
                        e.cswap(&[en_b], q_final[i], t_ext_ov[i], &dpool_dm);
                    }
                    e.cinc_dirty(&[en_b, p.sig_lane], &t_ext_ov, &dpool_dm);
                } else {
                    e.reverse(|sub| {
                        sub.divmod_with_leading_one(en_b, &t_ext_ov, &t_big[..j], &q_final, Some(extra_v[1]), &dpool_dm);
                    });
                }
                toggle_en_d(e);
            }
        }
    }
    if pack {
        e.reverse(divide);
    }
}

/// Fast Band A `W1` level (`2 <= k <= k_fast_w1`): **1 SINGLE `case123` call per level!**
pub fn emit_w1_level_fast(e: &mut Emit, p: &WalkParams, k: usize, cfg: WalkConfig) {
    emit_w1_level_fast_marked(e, p, k, cfg, None);
}

pub fn emit_w1_level_fast_marked(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    cfg: WalkConfig,
    mut marks: Option<&mut Vec<(&'static str, usize)>>,
) {
    macro_rules! mark {
        ($name:expr) => {
            if let Some(m) = marks.as_deref_mut() {
                m.push(($name, e.ops_count()));
            }
        };
    }
    assert!(k >= 2 && k < p.v_lim);
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(p.v_lanes[k]);
    let extra_v = &p.v_lanes[k + 1..p.v_lim];
    let h = p.h_lanes;

    let h_f1 = h[0];
    if is_direct_qwant(p, k, cfg) {
        // Direct `q_want` (`k = 25..=58`): computes `T_want < 2^{k+1}` directly into `t_ext`!
        // ZERO `h_ov`, ZERO `emit_w1_mac_ehi_elo`, ZERO `cadd/csub` adj, ZERO `b_ov`/`b_sbit` Hmr!
        emit_compute_t_want_bucketed(e, p, k, cfg.d_cap, extra_v);
        mark!("S1_That");
        e.cx(r_reg[m - 1], h_f1);
        mark!("S23_MacAdj");
    } else {
        // 1. Compute unadjusted `T_hat` into `[t_ext, h_ov]` (`h_ov = h[3]`) via bucketed engine!
        let h_ov = h[3];
        emit_compute_t_hat_bucketed(e, p, k, cfg.d_cap, extra_v);
        mark!("S1_That");

        // 2. Defer `h_f1 = h[0]` copy until AFTER `emit_w1_mac_ehi_elo` so `h[0]` is free as `tmp_c`,
        //    widening `F` to `wb_f = 38.min(extra_v.len() - 2)` (+1 bit -> 2x fewer misses, 0 extra ops!).
        let h_ehi = h[1];
        let h_elo = h[2];
        let en_mac = h[4];
        e.x(h_ov);
        e.ccx(r_reg[m - 1], h_ov, en_mac);
        e.x(h_ov);

        let wb_f = 38usize.min(extra_v.len() - 2);
        let acc = &extra_v[..wb_f + 2];
        let tmp_c = h[0];
        let dpool_mac = make_dirty(&p.p_lanes, &extra_v[wb_f + 2..], &[&h, &[p.sig_lane], r_reg, t_big, &t_ext, acc]);
        emit_w1_mac_ehi_elo(e, p, k, wb_f, en_mac, h_ov, r_reg, t_big, &t_ext, acc, tmp_c, h_ehi, h_elo, &dpool_mac);

        e.x(h_ov);
        e.ccx(r_reg[m - 1], h_ov, en_mac);
        e.x(h_ov);
        // Copy `fire1 = r_reg[m - 1]` -> `h_f1 = h[0]` now that `h[0]` is clean `0` again!
        e.cx(r_reg[m - 1], h_f1);
        // `h[4]` is now `0` CLEAN!

        // 3. Adjust `[t_ext, h_ov]` from `T_hat` -> `T_want` (`< 2^{k + 1}`), automatically clearing `h_ov -> 0`!
        let mut t_ext_ov = t_ext.clone();
        t_ext_ov.push(h_ov);
        let dpool_adj = make_dirty(&p.p_lanes, extra_v, &[&h, &[p.sig_lane], t_big, &t_ext_ov]);
        e.cadd_asym(&[h_ehi], t_big, &t_ext, h[4], &dpool_adj);
        e.csub_asym(&[h_elo], t_big, &t_ext_ov, h[4], &dpool_adj);
        // `h_ov = h[3]` is now `0` CLEAN! Emit `b_ov` (= `e_hi`) & `b_sbit` (= `e_lo`)!
        e.hmr(h_ehi, p.b_ov(k));
        e.hmr(h_elo, p.b_sbit(k));
        mark!("S23_MacAdj");
    }

    // 4. ONE SINGLE `case123` CALL (`x = [r_reg, h_f2]`, `A = T_old`, `B = T_want`, `sign_cleanup = true`)!
    let h_f2 = h[1];
    let mut x_ext = r_reg.to_vec();
    x_ext.push(h_f2);
    let mut fc_c1: Vec<u16> = vec![h[2], h[3], h[4]];
    fc_c1.extend_from_slice(extra_v);
    let dpool_c1 = make_dirty(&p.p_lanes, &[], &[&[h_f1, p.sig_lane], &x_ext, t_big, &t_ext, &fc_c1]);
    let ctz_k = cfg.ctz_for(p, k);
    if p.n==256 && p.c_p==0x1000003d1 && (2..=98).contains(&k) && ctz_k==24
        && cfg.d_cap<=24 && p.v_lim>=124 {
        offset_replace(e,h_f1,&x_ext,t_big,&t_ext,&fc_c1,&p.p_lanes,None);
    } else if p.n==256 && p.c_p==0x1000003d1 && (58..=60).contains(&k) && ctz_k==24 {
        compact_product(e,h_f1,&x_ext,t_big,&t_ext,&fc_c1,&p.p_lanes,true,None);
    } else {
        case123_replace_ex_cap(e, p, &[h_f1], &x_ext, t_big, &t_ext, &fc_c1, &dpool_c1, true, None, ctz_k);
    }
    mark!("S4_C123");

    // 5. If `h_f2 == 1`: negate `r_reg` (`2^m - r_2 -> +r_2`, automatically clearing `r_reg[m - 1] -> 0`!),
    //    swap `(T_old, t_small)` under `h_f1`, compute `t_next = T_2 - T_old` into `[t_small, r_reg[m - 1]]` under `h_f2`,
    //    update `sig`, and emit `Hmr(h_f1 -> b_fire1)`, `Hmr(h_f2 -> b_fire2)`!
    let t_new = &p.v_lanes[..k + 1];
    let mut t_next_full = t_small.clone();
    t_next_full.push(r_reg[m - 1]);
    let dpool_fin = make_dirty(&p.p_lanes, extra_v, &[&[h_f1, h_f2, p.sig_lane], r_reg, t_new, &t_small]);
    for &q in r_reg {e.cx(h_f2,q);}
    e.cinc_hybrid(&[h_f2],r_reg,extra_v,&p.p_lanes);
    for j in 0..k {
        e.cswap(&[h_f1], t_big[j], t_small[j], &dpool_fin);
    }
    e.difference(h_f2,t_new,&t_next_full,&dpool_fin);
    e.cx(h_f1, p.sig_lane);
    e.cx(h_f2, p.sig_lane);
    e.hmr(h_f1, p.b_fire1(k));
    e.hmr(h_f2, p.b_fire2(k));
    mark!("S5_Fin");
}

/// Fast Band A `W2` level (`2 <= k <= k_fast_w2`): **1 SINGLE `case123` call per level!**
pub fn emit_w2_level_fast(e: &mut Emit, p: &WalkParams, k: usize, cfg: WalkConfig) {
    emit_w2_level_fast_marked(e, p, k, cfg, None);
}

pub fn emit_w2_level_fast_marked(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    cfg: WalkConfig,
    mut marks: Option<&mut Vec<(&'static str, usize)>>,
) {
    macro_rules! mark {
        ($name:expr) => {
            if let Some(m) = marks.as_deref_mut() {
                m.push(($name, e.ops_count()));
            }
        };
    }
    assert!(k >= 2 && k < p.v_lim);
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_new = &p.v_lanes[..k + 1];
    let t_small = p.t_reg(k);
    let extra_v = &p.v_lanes[k + 1..p.v_lim];
    let h = p.h_lanes;
    let ex = extra_v.len();
    let ctz_k = cfg.ctz_for(p, k);

    // Move `tc[k]` out of `r_reg[m - 1]` into `h_tck = h[0]`.
    let h_tck = h[0];
    let dpool_top = make_dirty(&p.p_lanes, extra_v, &[&h, r_reg, t_new, &t_small, &[p.sig_lane]]);
    e.cswap(&[], r_reg[m - 1], h_tck, &dpool_top);
    let mut tc_full = t_small.clone();
    tc_full.push(h_tck);

    let h_f1 = h[1];
    let h_f2 = h[2];

    // ---------------------------------------------------------------------------------------------
    // STEP 1a: Detect `fire2` into `h_f2 = h[2]` (`0` `case123` calls!):
    //   - Exact Bezout bypass (a collaborating lab): `tc[k] == 1 => fire2 == 1` unconditionally (`1` CX)!
    //   - For `Tc[k] & !tc[k] & [2*tc > Tc]`, widen `G_2` to `wb_g2 = 38.min(ex - 1)` (+2 bits -> 4x fewer misses!)
    //     using free `h[1]` (prepended to `acc_g2`) and `h[4]` (`tmp_c`)!
    // ---------------------------------------------------------------------------------------------
    if p.n==256 && k>=5 && ex>=41 && OPT_MAC_CAND.load(Ordering::Relaxed) {
        // Share the product at the common 38-bit precision. The
        // candidate sector has T >= 2^k. Retain the guard correction below.
    let h_cand = h[3];
    let toggle_cand_f2 = |e: &mut Emit| {
        let dpool_cf = make_dirty(&p.p_lanes, extra_v, &[&[h_cand, p.sig_lane], t_new, &tc_full]);
        e.x(tc_full[k]);
        e.clt(&[t_new[k], tc_full[k], tc_full[k - 1]], &t_new[1..k], &tc_full[..k - 1], h_cand, &dpool_cf);
        e.x(tc_full[k]);
    };
        toggle_cand_f2(e);
        let tmp=h[4];
        let d=&p.p_lanes;
        let gate=extra_v[40];
        let acc=[&r_reg[..10],&extra_v[..40]].concat();
        let sh=p.n-48;
        let ph=p.p_shr_u128(sh) as u64;
        let run=|s:&mut Emit| {
            s.difference(h_cand,t_new,&tc_full,d);
            for &q in &acc[..10] { s.cx(h_cand,q); }
            growing_mac(s,h_cand,r_reg,&t_small,&acc,sh,false,tmp,&extra_v[41..],d,10);
            for &q in &acc { s.cx(h_cand,q); }
            emit_add_shifted_hi_clean(s,&[],t_new,&acc,m as isize-sh as isize,false,tmp,&[],d);
        };
        let mp = p.width == 623 && p.p_lanes.len() == 235;
        if mp { e.bstore0(NONE - 1); }
        run(e);
        if mp { e.bstore0(NONE - 1); }
        e.cx(h_cand,h_f2);
        shifted_sign(e,h_cand,&acc,(ph+((k+1).min(48)/4) as u64-512).wrapping_neg(),h_f2,d);
        let ordinary=|s:&mut Emit| {
            s.cx(t_new[k],gate); s.cx(t_new[k-1],gate);
            s.ccx(t_new[k],t_new[k-1],gate);
            s.cx(h_cand,gate);
            // The high-bit bypass also fires unconditionally.
            s.x(h_cand); s.ccx(h_cand,h_tck,gate); s.x(h_cand);
        };
        ordinary(e);
        e.cx(gate,h_f1);
        shifted_sign(e,gate,&acc,(ph-((k+1).min(48)/4) as u64+512).wrapping_neg(),h_f1,d);
        ordinary(e);
        if mp { e.bstore0(NONE - 1); }
        e.reverse(run);
        if mp { e.bstore0(NONE - 1); }
        // Candidate G1 can fall below zero only when both T's
        // excess and the leading product row are below 512.
        // Test that boundary with just the last nine product rows.
        let small=[&t_new[k.saturating_sub(39)..k],&r_reg[m-38..m]].concat();
        let low=[&r_reg[..10],&extra_v[..3]].concat();
        let close=|s:&mut Emit|s.zero_test_hybrid(&[h_cand],&small,gate,&extra_v[..40],d);
        close(e);
        let edge=|s:&mut Emit| {
            growing_mac(s,gate,&r_reg[..m-38],&t_small,&low,sh,false,tmp,&extra_v[3..40],d,10);
            emit_add_shifted_hi_clean(s,&[],&t_new[..k],&low,m as isize-sh as isize,false,tmp,&[],d);
        };
        edge(e);
        shifted_sign(e,gate,&low,((1u64<<48)-ph+((k+1).min(48)/4) as u64).wrapping_sub(512),h_f1,d);
        e.reverse(edge);
        e.reverse(close);
        e.cx(h_cand,h_f1);
        e.cx(h_tck,h_f1);
        e.cx(h_tck,h_f2);
        toggle_cand_f2(e);
    } else if p.n==256 && (84..=103).contains(&k) && (21..=40).contains(&ex) && OPT_MAC_CAND.load(Ordering::Relaxed) {
        // Share one product across the two observation precisions.
        let h_cand = h[3];
        let toggle_cand_f2 = |e: &mut Emit| {
            let dpool_cf = make_dirty(&p.p_lanes, extra_v, &[&[h_cand, p.sig_lane], t_new, &tc_full]);
            e.x(tc_full[k]);
            e.clt(&[t_new[k], tc_full[k], tc_full[k - 1]], &t_new[1..k], &tc_full[..k - 1], h_cand, &dpool_cf);
            e.x(tc_full[k]);
        };
        toggle_cand_f2(e);
        let tmp=h[4];
        let d=&p.p_lanes;
        // The tight cutoffs use one extra product column on
        // candidates. Double their factor before the shared MAC,
        // including the row just below the ordinary cutoff.
        let wb=38usize.min(ex-2);
        let gap=usize::from(wb<38);
        let bits=wb+10;
        let gate=h[4];
        let acc=[&r_reg[..10],&extra_v[..wb+2],&[h_f1]].concat();
        let sh=p.n-bits;
        let ph=p.p_shr_u128(sh) as u64;
        let run=|s:&mut Emit| {
            s.difference(h_cand,t_new,&tc_full,d);
            if gap!=0 {s.crot_left(&[h_cand],&tc_full[k-bits-1..],1,d);}
            for &q in &acc[..10] { s.cx(h_cand,q); }
            growing_mac(s,h_cand,r_reg,&tc_full,&acc,sh,false,tmp,&extra_v[wb+2..],d,10);
            for &q in &acc { s.cx(h_cand,q); }
            emit_add_shifted_hi_clean(s,&[],t_new,&acc,m as isize-sh as isize,false,tmp,&[],d);
            if gap!=0 {
                s.cadd_asym(&[h_cand],&t_new[k-bits..k],&acc,tmp,d);
                s.cinc_dirty(&[h_cand,t_new[k-bits-1]],&acc,d);
            }
        };
        let mp = p.width == 623 && p.p_lanes.len() == 235;
        if mp { e.bstore0(NONE - 1); }
        run(e);
        if mp { e.bstore0(NONE - 1); }
        e.cx(h_cand,h_f2);
        shifted_sign(e,h_cand,&acc,(ph+((k+1).min(bits+gap)/4) as u64-512).wrapping_neg(),h_f2,d);
        let ordinary=|s:&mut Emit| {
            s.cx(t_new[k],gate); s.cx(t_new[k-1],gate);
            s.ccx(t_new[k],t_new[k-1],gate);
            s.cx(h_cand,gate);
            // The high-bit bypass also fires unconditionally.
            s.x(h_cand); s.ccx(h_cand,h_tck,gate); s.x(h_cand);
        };
        ordinary(e);
        e.cx(gate,h_f2);
        shifted_sign(e,gate,&acc,(ph-((k+1).min(bits)/4) as u64+512).wrapping_neg(),h_f2,d);
        ordinary(e);
        if mp { e.bstore0(NONE - 1); }
        e.reverse(run);
        if mp { e.bstore0(NONE - 1); }
        e.x(h_cand);
        e.cswap(&[h_cand],h_f1,h_f2,d);
        e.x(h_cand);
        let gate=extra_v[ex-1];
        // Candidate G1 can fall below zero only when both T's
        // excess and the leading product row are below 512.
        // Test that boundary with just the last nine product rows.
        let small=[&t_new[k.saturating_sub(wb+1)..k],&r_reg[m-wb..m]].concat();
        let low=[&r_reg[..10],&extra_v[..3]].concat();
        let close=|s:&mut Emit|{
            s.x(h_f2);
            s.zero_test_hybrid(&[h_cand,h_f2],&small,gate,&extra_v[..ex-1],d);
            s.x(h_f2);
        };
        close(e);
        let edge=|s:&mut Emit| {
            growing_mac(s,gate,&r_reg[..m-wb],&t_small,&low,sh,false,tmp,&extra_v[3..ex-1],d,10);
            emit_add_shifted_hi_clean(s,&[],&t_new[..k],&low,m as isize-sh as isize,false,tmp,&[],d);
        };
        edge(e);
        shifted_sign(e,gate,&low,((1u64<<bits)-ph+((k+1).min(bits)/4) as u64).wrapping_sub(512),h_f1,d);
        e.reverse(edge);
        e.reverse(close);
        e.cx(h_cand,h_f1);
        e.cx(h_tck,h_f1);
        e.cx(h_tck,h_f2);
        toggle_cand_f2(e);
    } else {
    e.cx(tc_full[k], h_f2);
    let h_cand = h[3];
    let toggle_cand_f2 = |e: &mut Emit| {
        let dpool_cf = make_dirty(&p.p_lanes, extra_v, &[&[h_cand, p.sig_lane], t_new, &tc_full]);
        e.x(tc_full[k]);
        e.clt(&[t_new[k], tc_full[k], tc_full[k - 1]], &t_new[1..k], &tc_full[..k - 1], h_cand, &dpool_cf);
        e.x(tc_full[k]);
    };
    toggle_cand_f2(e);
    {
        let wb_g2 = 38usize.min(ex - 1);
        let tmp_c = h[4];
        let mut acc_g2: Vec<u16> = Vec::with_capacity(wb_g2 + 2);
        acc_g2.push(h[1]);
        acc_g2.extend_from_slice(&extra_v[..wb_g2 + 1]);
        let dpool_g2_all = make_dirty(&p.p_lanes, &extra_v[wb_g2 + 1..], &[&h, &[p.sig_lane], r_reg, t_new, &tc_full, &acc_g2]);
        let g_mac = if p.n >= 64 && r_reg.len() >= wb_g2 + 20 { 10usize } else { 0usize };
        assert!(g_mac == 0 || m >= wb_g2 + 2 * g_mac, "fast G2 guard alias: m={} wb={} g={}", m, wb_g2, g_mac);
        debug_assert!(r_reg[..g_mac].iter().all(|q| !dpool_g2_all.contains(q)));
        let mut acc_full: Vec<u16> = Vec::with_capacity(g_mac + acc_g2.len());
        acc_full.extend_from_slice(&r_reg[..g_mac]);
        acc_full.extend_from_slice(&acc_g2);
        let dpool_mac = &dpool_g2_all[..];
        let sh_bit = p.n - wb_g2 - g_mac;
        let p_hi = p.p_shr_u128(sh_bit) as u64;
        let d_center = if g_mac > 0 { 1u64 << (g_mac - 1) } else { 0 };
        let tc_net_left = m as isize - sh_bit as isize;
        let bias_mac = if sh_bit == 0 { 0 } else { ((wb_g2 + g_mac).min(k + 1) / 4) as u64 };
        let clean_g2 = if OPT_MAC_CAND.load(Ordering::Relaxed) { &extra_v[wb_g2 + 1..] } else { &[] };
        let dpool_g2_use: Vec<u16> = if clean_g2.is_empty() {
            dpool_mac.to_vec()
        } else {
            dpool_mac.iter().copied().filter(|q| !clean_g2.contains(q)).collect()
        };
        let g2_fwd = |e: &mut Emit| {
            e.difference(h_cand,t_new,&tc_full,&dpool_g2_use);
            growing_mac(e, h_cand, r_reg, &tc_full, &acc_full, sh_bit, true, tmp_c, clean_g2, &dpool_g2_use, g_mac);
            emit_add_shifted_hi_clean(e, &[h_cand], t_new, &acc_full, tc_net_left, false, tmp_c, clean_g2, &dpool_g2_use);
        };
        let mp = p.width == 623 && p.p_lanes.len() == 235;
        if mp { e.bstore0(NONE - 1); }
        g2_fwd(e);
        if mp { e.bstore0(NONE - 1); }
        e.x(acc_g2[wb_g2 + 1]);
        shifted_sign(e,h_cand,&acc_full,(p_hi + bias_mac + d_center).wrapping_neg(),h_f2,&dpool_g2_use);
        e.x(acc_g2[wb_g2 + 1]);
        if mp { e.bstore0(NONE - 1); }
        e.reverse(g2_fwd);
        if mp { e.bstore0(NONE - 1); }
    }
    toggle_cand_f2(e);

    // ---------------------------------------------------------------------------------------------
    // STEP 1b: Detect `fire1` into `h_f1 = h[1]` (`h_f2` implies `h_f1`; else test `G_1 = (Tc << m) + rc*tc - P > 0`!)
    //   Compute `en_try1 = h[3] = !h_f2 & (Tc[k] | Tc[k-1])` directly, freeing `h[4]` as `tmp_c` ->
    //   widens `G_1` to `wb_g1 = 38.min(ex - 2)` (+1 bit -> 2x fewer misses, 0 extra ops!).
    // ---------------------------------------------------------------------------------------------
    e.cx(h_f2, h_f1);
    let en_try1 = h[3];
    let toggle_en_try1 = |e: &mut Emit| {
        let dp = make_dirty(&p.p_lanes, extra_v, &[&[h_f2, t_new[k], t_new[k - 1], en_try1]]);
        e.x(h_f2);
        e.cx(h_f2, en_try1);
        e.x(t_new[k]);
        e.x(t_new[k - 1]);
        e.mcx_dirty(&[h_f2, t_new[k], t_new[k - 1]], en_try1, &dp);
        e.x(t_new[k - 1]);
        e.x(t_new[k]);
        e.x(h_f2);
    };
    toggle_en_try1(e);
    {
        let wb_g1 = 38usize.min(ex - 2);
        let tmp_c = h[4];
        let acc_g1 = &extra_v[..wb_g1 + 2];
        let dpool_g1_all = make_dirty(&p.p_lanes, &extra_v[wb_g1 + 2..], &[&h, &[p.sig_lane], r_reg, t_new, &t_small, acc_g1]);
        let g_mac = if p.n >= 64 && r_reg.len() >= wb_g1 + 20 { 10usize } else { 0usize };
        assert!(g_mac == 0 || m >= wb_g1 + 2 * g_mac, "fast G1 guard alias: m={} wb={} g={}", m, wb_g1, g_mac);
        debug_assert!(r_reg[..g_mac].iter().all(|q| !dpool_g1_all.contains(q)));
        let mut acc_full: Vec<u16> = Vec::with_capacity(g_mac + acc_g1.len());
        acc_full.extend_from_slice(&r_reg[..g_mac]);
        acc_full.extend_from_slice(acc_g1);
        let dpool_mac = &dpool_g1_all[..];
        let sh_bit = p.n - wb_g1 - g_mac;
        let p_hi = p.p_shr_u128(sh_bit) as u64;
        let d_center = if g_mac > 0 { 1u64 << (g_mac - 1) } else { 0 };
        let tc_net_left = m as isize - sh_bit as isize;
        let bias_mac = if sh_bit == 0 { 0 } else { ((wb_g1 + g_mac).min(k + 1) / 4) as u64 };
        let clean_g1 = if OPT_MAC_CAND.load(Ordering::Relaxed) { &extra_v[wb_g1 + 2..] } else { &[] };
        let dpool_g1_use: Vec<u16> = if clean_g1.is_empty() {
            dpool_mac.to_vec()
        } else {
            dpool_mac.iter().copied().filter(|q| !clean_g1.contains(q)).collect()
        };
        let g1_fwd = |e: &mut Emit| {
            growing_mac(e, en_try1, r_reg, &t_small, &acc_full, sh_bit, false, tmp_c, clean_g1, &dpool_g1_use, g_mac);
            emit_add_shifted_hi_clean(e, &[en_try1], t_new, &acc_full, tc_net_left, false, tmp_c, clean_g1, &dpool_g1_use);
        };
        let mp = p.width == 623 && p.p_lanes.len() == 235;
        if mp { e.bstore0(NONE - 1); }
        g1_fwd(e);
        if mp { e.bstore0(NONE - 1); }
        e.x(acc_g1[wb_g1 + 1]);
        shifted_sign(e,en_try1,&acc_full,(p_hi - bias_mac + d_center).wrapping_neg(),h_f1,&dpool_g1_use);
        e.x(acc_g1[wb_g1 + 1]);
        if mp { e.bstore0(NONE - 1); }
        e.reverse(g1_fwd);
        if mp { e.bstore0(NONE - 1); }
    }
    toggle_en_try1(e);

    }

    // Repay & clear `b_fire2(k)` and `b_fire1(k)`!
    e.z_c(h_f2, p.b_fire2(k));
    e.bstore0(p.b_fire2(k));
    e.z_c(h_f1, p.b_fire1(k));
    e.bstore0(p.b_fire1(k));
    mark!("S1_G2G1");

    // ---------------------------------------------------------------------------------------------
    // STEP 2: Under `h_f2`: `tc_full <- Tc - tc_full = T_old < 2^k` (clearing `h_tck = h[0]` -> `0` ALWAYS!)
    // ---------------------------------------------------------------------------------------------
    let dpool_s2 = make_dirty(&p.p_lanes, extra_v, &[&[h_f1, h_f2, p.sig_lane], t_new, &tc_full]);
    e.difference(h_f2,t_new,&tc_full,&dpool_s2);

    // ---------------------------------------------------------------------------------------------
    // STEP 3: ONE SINGLE `case123` CALL (`en = h_f1`, `add_b = Some(h_f2)`) restoring `r_old` into `r_reg`!
    // ---------------------------------------------------------------------------------------------
    if p.n==256 && p.c_p==0x1000003d1 && (2..=99).contains(&k) && ctz_k==24
        && cfg.d_cap<=24 && (p.v_lim>=125 || (p.v_lim>=124 && k<99)) {
        let fc=[&[h[0],h[3],h[4]][..],extra_v].concat();
        offset_replace(e,h_f1,r_reg,t_new,&t_small,&fc,&p.p_lanes,Some(h_f2));
    } else if p.n==256 && p.c_p==0x1000003d1 && (58..=60).contains(&k) && ctz_k==24 {
        let fc=[&[h[0],h[3],h[4]][..],extra_v].concat();
        compact_product(e,h_f1,r_reg,t_new,&t_small,&fc,&p.p_lanes,false,Some(h_f2));
    } else {
    // ---------------------------------------------------------------------------------------------
    let mut fc_c1: Vec<u16> = vec![h[0], h[3], h[4]];
    fc_c1.extend_from_slice(extra_v);
    let dpool_c1 = make_dirty(&p.p_lanes, &[], &[&[h_f1, h_f2, p.sig_lane], r_reg, t_new, &t_small, &fc_c1]);
    case123_replace_ex_cap(e, p, &[h_f1], r_reg, t_new, &t_small, &fc_c1, &dpool_c1, false, Some(h_f2), ctz_k);

    // Clear `h_f1 = h[1]` in 1 `CX`, restore `sig`, swap `(T_old, t_small)` under `f1 = r_reg[m - 1]`!
    }
    let f1 = r_reg[m - 1];
    e.cx(f1, h_f1);
    e.cx(f1, p.sig_lane);
    e.cx(h_f2, p.sig_lane);
    let dpool_sw = make_dirty(&p.p_lanes, extra_v, &[&[f1, h_f2, p.sig_lane], t_big, &t_small]);
    for j in 0..k {
        e.cswap(&[f1], t_big[j], t_small[j], &dpool_sw);
    }

    // ---------------------------------------------------------------------------------------------
    mark!("S2_Replace");
    // STEP 4: Clear `h_f2 = h[2]` via `H = P - r_old * T_want < 0` (`0` `case123` calls!)
    //   `h[1], h[3], h[4]` are ALL clean `0` -> widen `H` to `wb_h = 38.min(ex)` (+3 bits -> 8x fewer misses!)!
    // ---------------------------------------------------------------------------------------------
    let mut t_ext = t_small.clone();
    t_ext.push(p.v_lanes[k]);
    let en_h = h[0]; // disjoint from `r_reg`!
    e.cx(f1, en_h);
    {
        let wb_h = 38usize.min(ex);
        let tmp_c = h[4];
        let mut acc_h_hi: Vec<u16> = Vec::with_capacity(wb_h + 2);
        acc_h_hi.push(h[1]);
        acc_h_hi.push(h[3]);
        acc_h_hi.extend_from_slice(&extra_v[..wb_h]);
        let dpool_h_all = make_dirty(&p.p_lanes, &extra_v[wb_h..], &[&h, &[p.sig_lane], r_reg, &t_ext, &acc_h_hi]);
        let g_mac = if p.n >= 64 && r_reg.len() >= wb_h + 20 { 10usize } else { 0usize };
        assert!(g_mac == 0 || m >= wb_h + 2 * g_mac, "fast H guard alias: m={} wb={} g={}", m, wb_h, g_mac);
        debug_assert!(r_reg[..g_mac].iter().all(|q| !dpool_h_all.contains(q)));
        let mut acc_h: Vec<u16> = Vec::with_capacity(g_mac + acc_h_hi.len());
        acc_h.extend_from_slice(&r_reg[..g_mac]);
        acc_h.extend_from_slice(&acc_h_hi);
        let dpool_h = &dpool_h_all[..];
        let sh_bit = p.n - wb_h - g_mac;
        let p_hi = p.p_shr_u128(sh_bit) as u64;
        let d_center = if g_mac > 0 { 1u64 << (g_mac - 1) } else { 0 };
        let bias_mac = if sh_bit == 0 { 0 } else { ((wb_h + g_mac).min(k + 1) / 4) as u64 };
        let clean_h = if OPT_MAC_CAND.load(Ordering::Relaxed) { &extra_v[wb_h..] } else { &[] };
        let dpool_h_use: Vec<u16> = if clean_h.is_empty() {
            dpool_h.to_vec()
        } else {
            dpool_h.iter().copied().filter(|q| !clean_h.contains(q)).collect()
        };
        let h_fwd = |e: &mut Emit| {
            if p.n==256 && k>=48 && g_mac==10 && wb_h>=18 && OPT_MAC_CAND.load(Ordering::Relaxed) {
                e.x(en_h);
                let padding=[&[en_h][..],clean_h].concat();
                growing_mac(e,en_h,r_reg,&t_ext,&acc_h,sh_bit,true,tmp_c,&padding,&dpool_h_use,g_mac);
                e.x(en_h);
            } else {
                growing_mac(e,en_h,r_reg,&t_ext,&acc_h,sh_bit,true,tmp_c,clean_h,&dpool_h_use,g_mac);
            }
        };
        let mp = p.width == 623 && p.p_lanes.len() == 235;
        if mp { e.bstore0(NONE - 1); }
        h_fwd(e);
        if mp { e.bstore0(NONE - 1); }
        shifted_sign(e,en_h,&acc_h,p_hi - bias_mac - d_center,h_f2,&dpool_h_use);
        if mp { e.bstore0(NONE - 1); }
        e.reverse(h_fwd);
        if mp { e.bstore0(NONE - 1); }
    }
    e.cx(f1, en_h);
    // ALL 5 `h_lanes[0..5]` are now `0` CLEAN!
    mark!("S234_C123H");

    if is_direct_qwant(p, k, cfg) {
        // Direct `q_want` (`k = 25..=58`): Step 5 + Step 6 collapse into ONE `e.reverse(emit_compute_t_want_bucketed)`!
        mark!("S5_Bkt");
        e.reverse(|sub| {
            emit_compute_t_want_bucketed(sub, p, k, cfg.d_cap, extra_v);
        });
        mark!("S6_RevThat");
    } else {
        // ---------------------------------------------------------------------------------------------
        // STEP 5: Single-pass `T_want -> ([T_hat, h_ov = h[3]], h_ehi = h[1], h_elo = h[2])` via fused bucketed engine!
        // ---------------------------------------------------------------------------------------------
        let h_ehi = h[1];
        let h_elo = h[2];
        let h_ov = h[3];
        emit_w2_step5_bucketed(e, p, k, cfg.d_cap, r_reg, t_big, &t_small, &t_ext, extra_v);
        mark!("S5_Bkt");

        // ---------------------------------------------------------------------------------------------
        // STEP 6: `[t_ext, h_ov]` ALREADY holds `T_hat`! Repay `b_ov(k), b_sbit(k)`, clear `(h_ehi, h_elo)`
        //         via `emit_w1_mac_ehi_elo` (`wb_f = 38.min(ex - 2)`, `tmp_c = h[0]` — exact match to W1 Step 2!),
        //         then ONE SINGLE `e.reverse(emit_compute_t_hat_bucketed)` (`[T_hat, h_ov] -> t_old`)!
        // ---------------------------------------------------------------------------------------------
        e.z_c(h_ehi, p.b_ov(k));
        e.bstore0(p.b_ov(k));
        e.z_c(h_elo, p.b_sbit(k));
        e.bstore0(p.b_sbit(k));

        let en_mac = h[4];
        e.x(h_ov);
        e.ccx(f1, h_ov, en_mac);
        e.x(h_ov);
        let wb_f = 38usize.min(ex - 2);
        let acc_f = &extra_v[..wb_f + 2];
        let tmp_c_f = h[0];
        let dpool_s6 = make_dirty(
            &p.p_lanes,
            &extra_v[wb_f + 2..],
            &[&h, &[p.sig_lane], r_reg, t_big, &t_ext, acc_f],
        );
        emit_w1_mac_ehi_elo(e, p, k, wb_f, en_mac, h_ov, r_reg, t_big, &t_ext, acc_f, tmp_c_f, h_ehi, h_elo, &dpool_s6);
        e.x(h_ov);
        e.ccx(f1, h_ov, en_mac);
        e.x(h_ov);
        // Now `h[0] = h[1] = h[2] = h[4] = 0`, `extra_v = 0`, and `[t_ext, h[3]] = T_hat`!
        mark!("S6_Mac");
        e.reverse(|sub| {
            emit_compute_t_hat_bucketed(sub, p, k, cfg.d_cap, extra_v);
        });
        mark!("S6_RevThat");
    }
}

// =================================================================================================
// DIRECT `Q = 626, e = 19, Sym-(128, 128)` LEVEL `k = 127` ROUND (`W1 + W2` ON STRICTLY 4 HELPERS!)
//   Layout (`max_q = 625`):
//     - `r_lanes[0..256]` = `0..256` (`r_reg = 0..129`, `t_small = (129..256).rev()`)
//     - `p_lanes[0..237]` = `256..493` (`237` dirty passenger lanes, `e = 19`)
//     - `h4 = [499, 500, 501, 502]` (STRICTLY 4 clean helpers!)
//     - `sig_lane = 503`
//     - `v_lanes[0..128]` = `(493..626) \ {499..=503}` (`t_big = v_lanes[0..127]`, `v127 = v_lanes[127]`)
// =================================================================================================

/// Private classical bits for standalone `Sym-(128, 128) k = 127` round (strictly inside Census-free `62552..=63999`).
pub const SYM128_K127_BITS: [u16; 4] = [63184, 63185, 63186, 63187]; // [b_fire1, b_ov, b_sbit, b_fire2]
/// 128th `t_final` bit (`j = 127`) for `Sym-(128, 128)` (`b_t_final(0..127)` uses `bit_base..bit_base+127`).
pub const SYM128_T_FINAL_BIT127_OFF: u16 = 631; // `62552 + 631 = 63183`, disjoint from `62552..=63182` and `63184..=63187`!

/// `Q = 626, e = 19, Sym-(128, 128)` body parameters for levels `k = 0..=126` (`max_q = 625`):
/// uses `v_lanes[127] = 625` (guaranteed clean `|0>` on `k <= 126`) as the 5th helper `h_lanes[4]`.
pub fn sym128_body_params() -> WalkParams {
    let p127 = sym128_k127_params();
    let v127 = p127.v_lanes[127];
    let p = WalkParams {
        n: 256,
        r_lim: 129,
        v_lim: 127,
        c_p: p127.c_p,
        c_naf: p127.c_naf,
        cm1_naf: p127.cm1_naf,
        p_naf: p127.p_naf,
        r_lanes: p127.r_lanes,
        p_lanes: p127.p_lanes,
        v_lanes: p127.v_lanes[..127].to_vec(),
        sig_lane: p127.sig_lane,
        h_lanes: [p127.h_lanes[0], p127.h_lanes[1], p127.h_lanes[2], p127.h_lanes[3], v127],
        bit_base: p127.bit_base,
        bit_limit: p127.bit_limit,
        scratch_bit: p127.scratch_bit,
        width: 626,
    };
    p.assert_disjoint();
    p
}

/// Complete `Q = 626 Sym-(128, 128)` `W1` walk (`k = 0..=127` + 128-bit `t_final` Hmr erasure, `max_q <= 625`).
/// Entry: `r_lanes[0..256] = u`, `v_lanes[0] = 1`, `v_lanes[1..128] = 0`, `sig = 0`, `h4 = 0`.
/// Exit:  `r_lanes[0..128] = r_final`, `r_lanes[128..256] = 0`, `v_lanes[0..128] = T_final`, `sig = sig_final`, `h4 = 0`.
pub fn emit_w1_sym128_walk(e: &mut Emit, cfg: WalkConfig) {
    let p_body = sym128_body_params();
    let p_k127 = sym128_k127_params();
    emit_w1_level_0(e, &p_body);
    for k in 1..p_body.v_lim {
        if k >= 2 && k <= cfg.k_fast_w1 {
            emit_w1_level_fast(e, &p_body, k, cfg);
        } else {
            emit_w1_level_exact(e, &p_body, k, cfg);
        }
    }
    let d_cap_127 = cfg.d_cap_c_for(&p_body, 127);
    let ctz_127 = cfg.ctz_for(&p_body, 127);
    emit_w1_k127_sym128(e, &p_k127, d_cap_127, ctz_127);
    let t_fin = p_k127.t_reg(128);
    for j in 0..127usize {
        e.hmr(t_fin[j], p_body.b_t_final(j));
    }
    e.hmr(t_fin[127], p_body.bit_base + SYM128_T_FINAL_BIT127_OFF);
}

/// Complete `Q = 626 Sym-(128, 128)` `W2` walk body AFTER `t_final` is reconstructed into `t_reg(128)` (`max_q <= 625`):
/// repays & clears all 128 `b_t_final` bits, runs `k = 127` down to `k = 0`, clearing all private bits.
pub fn emit_w2_sym128_walk_body(e: &mut Emit, cfg: WalkConfig) {
    let p_body = sym128_body_params();
    let p_k127 = sym128_k127_params();
    let t_fin = p_k127.t_reg(128);
    for j in 0..127usize {
        e.z_c(t_fin[j], p_body.b_t_final(j));
        e.bstore0(p_body.b_t_final(j));
    }
    let b127 = p_body.bit_base + SYM128_T_FINAL_BIT127_OFF;
    e.z_c(t_fin[127], b127);
    e.bstore0(b127);
    let d_cap_127 = cfg.d_cap_c_for(&p_body, 127);
    let ctz_127 = cfg.ctz_for(&p_body, 127);
    emit_w2_k127_sym128(e, &p_k127, d_cap_127, ctz_127);
    for k in (1..p_body.v_lim).rev() {
        if k >= 2 && k <= cfg.k_fast_w2 {
            emit_w2_level_fast(e, &p_body, k, cfg);
        } else {
            emit_w2_level_exact(e, &p_body, k, cfg);
        }
    }
    emit_w2_level_0(e, &p_body);
}


pub fn sym128_k127_params() -> WalkParams {
    let h4 = [499u16, 500, 501, 502];
    let v_lanes: Vec<u16> = (493..626u16).filter(|&q| q != 503 && !h4.contains(&q)).collect();
    assert_eq!(v_lanes.len(), 128);
    assert_eq!(*v_lanes.last().unwrap(), 625);
    WalkParams {
        n: 256,
        r_lim: 128,
        v_lim: 128,
        c_p: (1u64 << 32) + 977,
        c_naf: vec![(32, false), (10, false), (6, true), (4, false), (0, false)],
        cm1_naf: vec![(32, false), (10, false), (6, true), (4, false)],
        p_naf: vec![
            (256, false),
            (32, true),
            (10, true),
            (6, false),
            (4, true),
            (0, true),
        ],
        r_lanes: (0..256u16).collect(),
        p_lanes: (256..493u16).collect(),
        v_lanes,
        sig_lane: 503,
        h_lanes: [499, 500, 501, 502, NONE],
        bit_base: 62552,
        bit_limit: 63998,
        scratch_bit: 63999,
        width: 626,
    }
}

/// Exact `q_hat` lower `d + 1` bits (`q_lo`) given constant `q_msb_val = q_hat[d + 1]` (`w = d + 4`, `k = 127`).
#[allow(clippy::too_many_arguments)]
fn compute_q_hat_d_exact_const_msb(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_sub: u16,
    q_msb_val: bool,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_lo: &[u16], // `d + 1` bits
    rem: &[u16],  // `w = d + 4` bits
    c_bit: u16,   // leased `t_big[j - 1]`
    dirty: &[u16],
) {
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    assert_eq!(q_lo.len(), d + 1);
    assert_eq!(rem.len(), w);
    let sr = m.saturating_sub(w);
    let st = j.saturating_sub(w);
    let lt = j - st;
    assert_eq!(lt, w, "compute_q_hat_d_exact_const_msb expects lt == w at k=127");
    let sh_q = lt - 3; // `d + 1`
    let p_hi = p.p_shr_u128(sr + st + sh_q);

    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1];
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..lt];
    let dpool = make_dirty(dirty, &[], &[&[en_sub, c_bit], r_lo, t_lo, t_hi, q_lo, rem]);

    emit_q_hi_into_rem(e, p, en_sub, r_lo, rem, p_hi, c_bit, true, &[], &dpool, false);
    let sub_t_top = |e: &mut Emit| {
        if !t_top.is_empty() {
            if t_top.len() == w {
                e.csub_mod(&[en_sub], t_top, rem, &dpool);
            } else {
                e.csub_asym_guarded(en_sub, &[en_sub], t_top, rem, c_bit, &dpool);
            }
        }
    };
    sub_t_top(e);
    if q_msb_val {
        e.csub_norm_div(&[en_sub], t_lo, rem, &dpool);
    }

    // Forward restoring division for `s = d` down to `0` (`s < sh_q` always!)
    let mut win = Vec::with_capacity(w + 1);
    win.extend_from_slice(rem);
    win.push(c_bit);
    for s in (0..d + 1).rev() {
        e.cswap(&[en_sub], rem[w - 1], c_bit, &dpool);
        e.crot_left(&[en_sub], rem, 1, &dpool);
        e.x(t_hi[s]);
        e.ccx(en_sub, t_hi[s], rem[0]);
        e.x(t_hi[s]);
        e.cge_norm_div(&[en_sub], &win, t_lo, q_lo[s], &dpool);
        e.csub_norm_div(&[en_sub, q_lo[s]], t_lo, &win, &dpool);
    }

    // Reverse restoring division without modifying `q_lo`!
    for s in 0..d + 1 {
        e.cadd_norm_div(&[en_sub, q_lo[s]], t_lo, &win, &dpool);
        e.x(t_hi[s]);
        e.ccx(en_sub, t_hi[s], rem[0]);
        e.x(t_hi[s]);
        e.crot_right(&[en_sub], rem, 1, &dpool);
        e.cswap(&[en_sub], rem[w - 1], c_bit, &dpool);
    }
    if q_msb_val {
        e.cadd_norm_div(&[en_sub], t_lo, rem, &dpool);
    }
    e.reverse(sub_t_top);
    emit_q_hi_into_rem(e, p, en_sub, r_lo, rem, p_hi, c_bit, true, &[], &dpool, true);
}

/// Zero-`c_bit` 1-pass exact `q_hat` (`d + 2` bits into `q_final`, `w = d + 4` bits in `rem`, ZERO `q_msb` split!).
/// Uses `step_s_fwd_clean` (subtract before rotate -> ZERO `b_top` uncompute) and no-rotate `q_lo[s]` comparator.
#[allow(clippy::too_many_arguments)]
fn compute_q_hat_d_exact_1pass_no_cbit(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_final: &[u16], // `d + 2` bits (`q_hat[0..d+2]`)
    rem: &[u16],     // `w = d + 4` bits (`0` when `en == 1`)
    dirty: &[u16],
) {
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    assert_eq!(q_final.len(), d + 2);
    assert_eq!(rem.len(), w);
    let sr = m.saturating_sub(w);
    let st = j.saturating_sub(w);
    let lt = j - st;
    assert_eq!(lt, w, "compute_q_hat_d_exact_1pass_no_cbit expects lt == w");
    let sh_q = lt - 3; // `d + 1`
    let p_hi = p.p_shr_u128(sr + st + sh_q);

    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1]; // `w - 1` bits
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..lt];
    let dpool = make_dirty(dirty, &[], &[&[en], r_lo, t_lo, t_hi, q_final, rem]);

    emit_q_hi_into_rem_no_cbit(e, p, en, r_lo, rem, p_hi, dirty, false);
    let sub_t_top = |e: &mut Emit| {
        for (idx, &tb) in t_top.iter().enumerate() {
            e.cdec_dirty(&[en, tb], &rem[idx..w], &dpool);
        }
    };
    sub_t_top(e);

    // Step `s = d + 1` (`q_msb = q_final[d + 1]`):
    e.cge_norm_div(&[en], rem, t_lo, q_final[d + 1], &dpool);
    e.csub_norm_div(&[en, q_final[d + 1]], t_lo, rem, &dpool);

    // The first incoming digit itself supplies the extra ring slot.
    e.x(t_hi[d]);
    signed_digits(e,en,&[&t_hi[d..=d],rem].concat(),&[t_lo,&[en]].concat(),
                  &q_final[..=d],None,Some(&t_hi[0..]),None,&dpool);
    e.x(t_hi[d]);
    e.cadd_norm_div(&[en, q_final[d + 1]], t_lo, rem, &dpool);
    e.reverse(sub_t_top);
    emit_q_hi_into_rem_no_cbit(e, p, en, r_lo, rem, p_hi, dirty, true);
}

/// Exact `W1` `compute_T_hat` at level `k` (`k = 126` or `127`) on strictly 4 clean helpers `h4 = [h0, h1, h2, h3]` (`w = d + 4`).
/// Uses 1-pass zero-`c_bit` `compute_q_hat_d_exact_1pass_no_cbit` (eliminates `q_msb` 2-way split completely!).
/// Maps `(t_old, v_k=0, h3=0) -> (T_hat[0..k+1], ov_t in h3)` (and subtracts `T_old` if `correct_ov && h3 == 1`).
fn emit_compute_t_hat_level_4h(e: &mut Emit, p: &WalkParams, k: usize, d_cap: usize, correct_ov: bool) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let h2 = p.h_lanes[2];
    let h3 = p.h_lanes[3]; // `ov_q`
    let mut t_ext_ov = t_ext.clone();
    t_ext_ov.push(h3);

    let bundle=p.n==256 && k==125 && d_cap==19;
    for d in 0..d_cap.min(k - 1) {
        let j = k - d;
        let w = d + 4;

        // 1. Toggle `en_d = h0 = r_reg[m - 1] & (t_big[j..k] == 0) & t_big[j - 1]`
        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, r_reg[m - 1]], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(r_reg[m - 1]);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        toggle_en_d(e);

        // 2. Single-pass zero-`c_bit` exact `q_final = [t_big[j..k], h1, h2]` (`d + 2` bits)!
        let mut q_final: Vec<u16> = Vec::with_capacity(d + 2);
        q_final.extend_from_slice(&t_big[j..k]);
        q_final.push(h1);
        q_final.push(h2);
        {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);
            let mut rem = Vec::with_capacity(w);
            rem.extend_from_slice(&t_small[j..k]);
            rem.push(v_k);
            rem.push(h3);
            rem.push(r_reg[m - 1]);
            rem.push(t_big[j - 1]);
            compute_q_hat_d_exact_1pass_no_cbit(
                e, p, k, d, h0, r_reg, t_big, &t_small, &q_final, &rem, &p.p_lanes,
            );
            e.cx(h0, t_big[j - 1]);
            e.cx(h0, r_reg[m - 1]);
        }

        if bundle {
            park_quotient(e,h0,&t_ext_ov,&t_big[..j],&q_final,&p.p_lanes);
            toggle_en_d(e);
            continue;
        }
        // 3. Consume `q_final = [t_big[j..k], h1, h2]` into `t_ext_ov = [t_small, v_k, h3]`!
        let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &t_ext_ov, t_big, &q_final]);
        e.reverse(|sub| {
            sub.divmod_with_leading_one(h0, &t_ext_ov, &t_big[..j], &q_final, None, &dpool_dm);
        });

        // 4. Optional `correct_ov`: now `h1, h2` are clean `0` again!
        if correct_ov {
            let dpool_ov = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, h3], &t_ext, &t_big[..j]]);
            e.ccx(h0, h3, h1);
            e.csub_asym(&[h1], &t_big[..j], &t_ext, h2, &dpool_ov);
            e.ccx(h0, h3, h1);
        }

        toggle_en_d(e);
    }
    if bundle {
        e.reverse(|s|window_division(s,r_reg[m-1],h0,&t_ext_ov,t_big,d_cap,&[h1,h2],&p.p_lanes));
        if correct_ov { e.csub_asym(&[h3],t_big,&t_ext,h2,&p.p_lanes); }
    }
}

fn emit_compute_t_hat_k127_4h(e: &mut Emit, p: &WalkParams, d_cap: usize, correct_ov: bool) {
    emit_compute_t_hat_level_4h(e, p, 127, d_cap, correct_ov);
}

/// Zero-`c_bit` exact `W2` `k = 126`/`127` (`4h`) quotient-difference check with ONLY 2-way `q_msb` split (`q_lo` = `[t_big[j..k], h1]`, len `d + 1`)!
/// Replaces the 4-way `(q_d, q_msb)` `check_q_hat_gt_q1_const_top2` loop in `emit_w2_level_4h` with half the calls and zero `b_top` uncompute!
#[allow(clippy::too_many_arguments)]
fn check_q_hat_gt_q1_const_msb_no_cbit(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_sub: u16,
    q_msb_val: bool,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_lo: &[u16], // `d + 1` bits (`q_1[0..d+1]`)
    rem: &[u16],  // `w = d + 4` bits (`0` when `en_sub == 1`)
    out_diff: u16,
    dirty: &[u16],
) {
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    assert_eq!(q_lo.len(), d + 1);
    assert_eq!(rem.len(), w);
    let sr = m - w;
    let st = j - w;
    let sh_q = w - 3; // `d + 1`
    let p_hi = p.p_shr_u128(sr + st + sh_q);
    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1]; // `w - 1` bits
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..w];
    let t_hi_part = &t_lo[1..w - 1]; // `w - 2` bits
    let dpool = make_dirty(dirty, &[], &[&[en_sub, out_diff], r_lo, t_lo, t_hi, q_lo, rem]);

    let test_ge_2rem_bit = |e: &mut Emit, ctrl: &[u16], bit_wire: u16| {
        let mut cc = Vec::with_capacity(ctrl.len() + 2);
        cc.extend_from_slice(ctrl);
        cc.push(rem[w - 1]);
        e.mcx_dirty(&cc, out_diff, &dpool);
        e.x(rem[w - 1]);
        e.x(bit_wire);
        cc.push(rem[w - 2]);
        let mut lhs = Vec::with_capacity(w - 1);
        lhs.push(bit_wire);
        lhs.extend_from_slice(&rem[..w - 2]);
        let dpool_c = make_dirty(&dpool, &[], &[&cc, &[bit_wire, out_diff], &lhs, t_lo]);
        e.mcx_dirty(&cc, out_diff, &dpool_c);
        e.clt(&cc, &lhs, t_lo, out_diff, &dpool_c);
        e.x(bit_wire);
        e.x(rem[w - 1]);
    };

    let step_s_fwd_clean = |e: &mut Emit, q_eff_ctrl: &[u16], bit_wire: u16| {
        e.csub_norm_div(q_eff_ctrl, t_hi_part, rem, &dpool);
        let mut cc_c0 = Vec::with_capacity(q_eff_ctrl.len() + 2);
        cc_c0.extend_from_slice(q_eff_ctrl);
        cc_c0.push(bit_wire);
        cc_c0.push(t_lo[0]);
        e.cdec_dirty(&cc_c0, rem, &dpool);
        e.crot_left(&[en_sub], rem, 1, &dpool);
        let mut cc_t0 = Vec::with_capacity(q_eff_ctrl.len() + 1);
        cc_t0.extend_from_slice(q_eff_ctrl);
        cc_t0.push(t_lo[0]);
        e.mcx_dirty(&cc_t0, rem[0], &dpool);
        e.x(bit_wire);
        e.ccx(en_sub, bit_wire, rem[0]);
        e.x(bit_wire);
    };

    // 1. Load `Q_hi - t_top` into `rem[0..w]` (`0` external `c_bit`!).
    emit_q_hi_into_rem_no_cbit(e, p, en_sub, r_lo, rem, p_hi, dirty, false);
    let sub_t_top = |e: &mut Emit| {
        for (idx, &tb) in t_top.iter().enumerate() {
            e.cdec_dirty(&[en_sub, tb], &rem[idx..w], &dpool);
        }
    };
    sub_t_top(e);

    // 2. Forward `s = d + 1` (constant `q_msb_val`):
    if !q_msb_val {
        let mut cc = Vec::with_capacity(2 + d);
        cc.push(en_sub);
        cc.extend_from_slice(q_lo);
        e.cge_norm_div(&cc, rem, t_lo, out_diff, &dpool);
        e.csub_norm_div(&[en_sub, out_diff], t_lo, rem, &dpool);
    } else {
        e.csub_norm_div(&[en_sub], t_lo, rem, &dpool);
    }

    // 3. Forward `s = d` down to `0` (`q_eff[s] === q_lo[s] ^ out_diff`; skip `rem` update on `s == 0`!):
    for s in (0..=d).rev() {
        e.x(q_lo[s]);
        let mut cc = Vec::with_capacity(2 + s);
        cc.push(en_sub);
        cc.extend_from_slice(&q_lo[..=s]);
        test_ge_2rem_bit(e, &cc, t_hi[s]);
        e.x(q_lo[s]);

        if s > 0 {
            e.cx(out_diff, q_lo[s]);
            step_s_fwd_clean(e, &[en_sub, q_lo[s]], t_hi[s]);
            e.cx(out_diff, q_lo[s]);
        }
    }

    // 4. Reverse `s = 1..=d` (increment `q_lo` by `en_sub & out_diff` so `q_lo[s] == q_eff[s]`):
    if d >= 1 {
        e.cinc_dirty(&[en_sub, out_diff], q_lo, &dpool);
        for s in 1..=d {
            e.reverse(|sub| step_s_fwd_clean(sub, &[en_sub, q_lo[s]], t_hi[s]));
        }
        e.cdec_dirty(&[en_sub, out_diff], q_lo, &dpool);
    }

    // 5. Reverse `s = d + 1`:
    if !q_msb_val {
        let mut cc = Vec::with_capacity(3 + d);
        cc.push(en_sub);
        cc.push(out_diff);
        cc.extend_from_slice(q_lo);
        e.cadd_norm_div(&cc, t_lo, rem, &dpool);
    } else {
        e.cadd_norm_div(&[en_sub], t_lo, rem, &dpool);
    }

    // 6. Reverse `sub_t_top` + `emit_q_hi_into_rem_no_cbit`:
    e.reverse(sub_t_top);
    emit_q_hi_into_rem_no_cbit(e, p, en_sub, r_lo, rem, p_hi, dirty, true);
}

/// Exact `W2` `k = 127` quotient-difference check with 2-bit top split `(q_1[d], q_1[d + 1]) = (q_d_val, q_msb_val)`!
/// Uses ONLY `q_lo = t_big[j..127]` (`d` bits), `rem` (`d + 4` bits), `c_bit = t_big[j - 1]`, and `out_diff = h3`!
#[allow(clippy::too_many_arguments)]
fn check_q_hat_gt_q1_const_top2(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_sub: u16,
    q_d_val: bool,
    q_msb_val: bool,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_lo: &[u16], // `d` bits (`t_big[j..k]`)
    rem: &[u16],  // `w = d + 4` bits
    out_diff: u16,
    c_bit: u16,   // leased `t_big[j - 1]`
    dirty: &[u16],
) {
    if d == 0 && q_d_val && q_msb_val {
        // `q_1 == 3 == 2^2 - 1` -> `q_1 + 1 == 4` overflows 2 bits -> `diff == 0` always!
        return;
    }
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    let sr = m - w;
    let st = j - w;
    let lt = w;
    let sh_q = lt - 3; // `d + 1`
    let p_hi = p.p_shr_u128(sr + st + sh_q);
    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1];
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..lt];
    let dpool = make_dirty(dirty, &[], &[&[en_sub, c_bit, out_diff], r_lo, t_lo, t_hi, q_lo, rem]);

    let mut win_full = Vec::with_capacity(w + 1);
    win_full.extend_from_slice(rem);
    win_full.push(c_bit);
    let s_win = &win_full[..lt + 1];

    let step_fwd = |e: &mut Emit| {
        if d > 0 {
            e.cinc_dirty(&[en_sub], q_lo, &dpool);
        }
        emit_q_hi_into_rem(e, p, en_sub, r_lo, rem, p_hi, c_bit, true, &[], &dpool, false);
        if !t_top.is_empty() {
            if t_top.len() == w {
                e.csub_mod(&[en_sub], t_top, rem, &dpool);
            } else {
                e.csub_asym_guarded(en_sub, &[en_sub], t_top, rem, c_bit, &dpool);
            }
        }
        // Step `s = d + 1 == sh_q` (`off = 0`): subtract `q_p1[d + 1] * T_hi`
        {
            if q_msb_val {
                e.csub_norm_div(&[en_sub], t_lo, s_win, &dpool);
            } else if q_d_val {
                // `q_p1[d + 1] == wrapped` (`[q_lo == 0]`, always 1 when `d == 0`)
                if d == 0 {
                    e.csub_norm_div(&[en_sub], t_lo, s_win, &dpool);
                } else {
                    e.xs(q_lo);
                    let mut cc = Vec::with_capacity(1 + d);
                    cc.push(en_sub);
                    cc.extend_from_slice(q_lo);
                    e.csub_norm_div(&cc, t_lo, s_win, &dpool);
                    e.xs(q_lo);
                }
            }
        }
        // Step `s = d < sh_q`: `q_p1[d] = (q_d_val ^ wrapped)`!
        {
            if d == 0 {
                // `wrapped == true` => `q_p1[0] = !q_d_val`
                let q0_val = !q_d_val;
                if !q0_val {
                    e.ccx(en_sub, s_win[lt - 1], s_win[lt]);
                }
                e.crot_left(&[en_sub], s_win, 1, &dpool);
                e.x(t_hi[0]);
                e.ccx(en_sub, t_hi[0], s_win[0]);
                e.x(t_hi[0]);
                if q0_val {
                    e.csub_norm_div(&[en_sub], t_lo, s_win, &dpool);
                }
            } else if !q_d_val {
                // `q_p1[d] == wrapped == [q_lo == 0]`!
                // Sign-extend when `q_p1[d] == 0` (`q_lo != 0`): `en_sub & s_win[lt-1]` XOR `en_sub & (q_lo==0) & s_win[lt-1]`
                e.ccx(en_sub, s_win[lt - 1], s_win[lt]);
                e.xs(q_lo);
                let mut cc_se = Vec::with_capacity(2 + d);
                cc_se.push(en_sub);
                cc_se.push(s_win[lt - 1]);
                cc_se.extend_from_slice(q_lo);
                e.mcx_dirty(&cc_se, s_win[lt], &dpool);
                e.xs(q_lo);
                e.crot_left(&[en_sub], s_win, 1, &dpool);
                e.x(t_hi[d]);
                e.ccx(en_sub, t_hi[d], s_win[0]);
                e.x(t_hi[d]);
                e.xs(q_lo);
                let mut cc_sub = Vec::with_capacity(1 + d);
                cc_sub.push(en_sub);
                cc_sub.extend_from_slice(q_lo);
                e.csub_norm_div(&cc_sub, t_lo, s_win, &dpool);
                e.xs(q_lo);
            } else {
                // `q_p1[d] == !wrapped == [q_lo != 0]`!
                // Sign-extend when `q_p1[d] == 0` (`q_lo == 0`):
                e.xs(q_lo);
                let mut cc_se = Vec::with_capacity(2 + d);
                cc_se.push(en_sub);
                cc_se.push(s_win[lt - 1]);
                cc_se.extend_from_slice(q_lo);
                e.mcx_dirty(&cc_se, s_win[lt], &dpool);
                e.xs(q_lo);
                e.crot_left(&[en_sub], s_win, 1, &dpool);
                e.x(t_hi[d]);
                e.ccx(en_sub, t_hi[d], s_win[0]);
                e.x(t_hi[d]);
                // Subtract `T_hi` under `en_sub`, then add back under `en_sub & [q_lo == 0]`!
                e.csub_norm_div(&[en_sub], t_lo, s_win, &dpool);
                e.xs(q_lo);
                let mut cc_add = Vec::with_capacity(1 + d);
                cc_add.push(en_sub);
                cc_add.extend_from_slice(q_lo);
                e.cadd_norm_div(&cc_add, t_lo, s_win, &dpool);
                e.xs(q_lo);
            }
        }
        // Steps `s = d - 1` down to `0` (`s < sh_q` always!)
        for s in (0..d).rev() {
            e.x(q_lo[s]);
            e.mcx_dirty(&[en_sub, q_lo[s], s_win[lt - 1]], s_win[lt], &dpool);
            e.x(q_lo[s]);
            e.crot_left(&[en_sub], s_win, 1, &dpool);
            e.x(t_hi[s]);
            e.ccx(en_sub, t_hi[s], s_win[0]);
            e.x(t_hi[s]);
            e.csub_norm_div(&[en_sub, q_lo[s]], t_lo, s_win, &dpool);
        }
    };

    step_fwd(e);
    let sign_q = win_full[lt];
    e.x(sign_q);
    if q_msb_val && q_d_val {
        e.nonzero_test(&[en_sub, sign_q], q_lo, out_diff, &dpool);
    } else {
        e.ccx(en_sub, sign_q, out_diff);
    }
    e.x(sign_q);
    e.reverse(step_fwd);
}

/// Guarded `case123` helper for `W2 k = 127` Step E forward (`en_guard = h0 = f1 & !h2`, `en_tmp = h2 = h_ov`,
/// `en_tmp == 0` whenever `en_guard == 1`, may be `1` when `en_guard == 0` -> 100% identity when `en_guard == 0`!).
#[allow(clippy::too_many_arguments)]
fn case123_guarded_en_1h(
    e: &mut Emit,
    p: &WalkParams,
    en_guard: u16,
    en_tmp: u16,
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    ctz_cap: usize,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let lb = b_reg.len();
    let eff_la = la.min(ctz_cap);
    let eff_lb = lb.min(ctz_cap);
    let en_c = [en_guard, en_tmp];

    // Branch 1 (`B` odd, `a_val in 0..eff_la`):
    for a_val in 0..eff_la {
        e.xs(&a_reg[..a_val]);
        let mut cc = Vec::with_capacity(a_val + 3);
        cc.push(en_guard);
        cc.push(b_reg[0]);
        cc.extend_from_slice(&a_reg[..a_val]);
        cc.push(a_reg[a_val]);
        e.mcx_dirty(&cc, en_tmp, dirty);
        e.xs(&a_reg[..a_val]);

        // Lease `b_reg[0]` (`= 1` when `en_guard & en_tmp == 1`) as `tc`!
        let tc = b_reg[0];
        e.ccx(en_guard, en_tmp, tc);
        if a_val > 0 {
            e.crot_right(&en_c, a_reg, a_val, dirty);
        }
        let e_slice = &a_reg[la - a_val..la];
        let a_odd = &a_reg[..la - a_val];
        let mut xe: Vec<u16> = Vec::with_capacity(m_x + a_val);
        xe.extend_from_slice(x_reg);
        xe.extend_from_slice(e_slice);
        let w_tot = m_x + a_val;
        let dpool = make_dirty(dirty, &[], &[&[en_guard, en_tmp, tc], &xe, a_odd, b_reg]);

        if lb > 1 {
            for i in (0..m_x).rev() {
                let dst = &xe[i + 1..w_tot];
                if dst.is_empty() { continue; }
                let use_b = (lb - 1).min(dst.len());
                let src = &b_reg[1..1 + use_b];
                if use_b == dst.len() {
                    e.cadd_mod(&[en_guard, en_tmp, x_reg[i]], src, dst, &dpool);
                } else {
                    e.cadd_cout_with_mid(&[en_guard, en_tmp, x_reg[i]], src, &dst[..use_b], tc, &dpool, |e| {
                        e.cinc_dirty(&[en_guard, en_tmp, tc], &dst[use_b..], &dpool);
                    });
                }
            }
        }
        for &q in &xe { e.ccx(en_guard, en_tmp, q); }
        e.csub_const_naf(&en_c, &xe, &p.cm1_naf, &dpool);
        if w_tot > p.n { e.ccx(en_guard, en_tmp, xe[p.n]); }
        if a_val > 0 {
            for j in 0..a_val { e.cswap(&en_c, x_reg[j], e_slice[j], &dpool); }
            e.crot_right(&en_c, x_reg, a_val, &dpool);
        }
        if a_odd.len() > 1 {
            for i in 0..m_x - 1 {
                let dst = &x_reg[i + 1..m_x];
                let use_a = (a_odd.len() - 1).min(dst.len());
                if use_a == 0 { continue; }
                let src = &a_odd[1..1 + use_a];
                if use_a == dst.len() {
                    e.csub_mod(&[en_guard, en_tmp, x_reg[i]], src, dst, &dpool);
                } else {
                    e.csub_cout_with_mid(&[en_guard, en_tmp, x_reg[i]], src, &dst[..use_a], tc, &dpool, |e| {
                        e.cdec_dirty(&[en_guard, en_tmp, tc], &dst[use_a..], &dpool);
                    });
                }
            }
        }
        if a_val > 0 {
            e.crot_left(&en_c, a_reg, a_val, dirty);
        }
        e.ccx(en_guard, en_tmp, tc);

        e.xs(&a_reg[..a_val]);
        e.mcx_dirty(&cc, en_tmp, dirty);
        e.xs(&a_reg[..a_val]);
    }

    // Branch 2 (`B` even, `b_val in 1..eff_lb`):
    e.x(b_reg[0]);
    for b_val in 1..eff_lb {
        e.xs(&b_reg[1..b_val]);
        let mut cc = Vec::with_capacity(b_val + 2);
        cc.push(en_guard);
        cc.push(b_reg[0]);
        cc.extend_from_slice(&b_reg[1..b_val]);
        cc.push(b_reg[b_val]);
        e.mcx_dirty(&cc, en_tmp, dirty);
        e.xs(&b_reg[1..b_val]);

        let tc = a_reg[0];
        e.ccx(en_guard, en_tmp, tc);
        e.ccx(en_guard, en_tmp, b_reg[0]);
        e.crot_right(&en_c, b_reg, b_val, dirty);
        let b_odd = &b_reg[..lb - b_val];
        let e_slice = &b_reg[lb - b_val..lb];
        let mut xe: Vec<u16> = Vec::with_capacity(m_x + b_val);
        xe.extend_from_slice(x_reg);
        xe.extend_from_slice(e_slice);
        let w_tot = m_x + b_val;
        let dpool = make_dirty(dirty, &[], &[&[en_guard, en_tmp, tc], &xe, a_reg, b_odd]);

        if b_odd.len() > 1 {
            for i in (0..m_x).rev() {
                let dst = &x_reg[i + 1..m_x];
                if dst.is_empty() { continue; }
                let use_b = (b_odd.len() - 1).min(dst.len());
                let src = &b_odd[1..1 + use_b];
                if use_b == dst.len() {
                    e.cadd_mod(&[en_guard, en_tmp, x_reg[i]], src, dst, &dpool);
                } else {
                    e.cadd_cout_with_mid(&[en_guard, en_tmp, x_reg[i]], src, &dst[..use_b], tc, &dpool, |e| {
                        e.cinc_dirty(&[en_guard, en_tmp, tc], &dst[use_b..], &dpool);
                    });
                }
            }
        }
        e.crot_left(&en_c, x_reg, b_val, &dpool);
        for j in 0..b_val { e.cswap(&en_c, x_reg[j], e_slice[j], &dpool); }
        for &q in &xe { e.ccx(en_guard, en_tmp, q); }
        e.csub_const_naf(&en_c, &xe, &p.cm1_naf, &dpool);
        if w_tot > p.n { e.ccx(en_guard, en_tmp, xe[p.n]); }
        if la > 1 {
            for i in 0..w_tot - 1 {
                let dst = &xe[i + 1..w_tot];
                let use_a = (la - 1).min(dst.len());
                if use_a == 0 { continue; }
                let src = &a_reg[1..1 + use_a];
                if use_a == dst.len() {
                    e.csub_mod(&[en_guard, en_tmp, xe[i]], src, dst, &dpool);
                } else {
                    e.csub_cout_with_mid(&[en_guard, en_tmp, xe[i]], src, &dst[..use_a], tc, &dpool, |e| {
                        e.cdec_dirty(&[en_guard, en_tmp, tc], &dst[use_a..], &dpool);
                    });
                }
            }
        }
        if sign_cleanup {
            for &eq in e_slice {
                e.mcx_dirty(&[en_guard, en_tmp, x_reg[m_x - 1]], eq, &dpool);
            }
        }
        e.crot_left(&en_c, b_reg, b_val, dirty);
        e.ccx(en_guard, en_tmp, b_reg[0]);
        e.ccx(en_guard, en_tmp, tc);

        e.xs(&b_reg[1..b_val]);
        e.mcx_dirty(&cc, en_tmp, dirty);
        e.xs(&b_reg[1..b_val]);
    }
    e.x(b_reg[0]);
}

/// Standalone `W1` level `k` (`k = 126` or `127`) on STRICTLY 4 clean helpers (`h_lanes[0..4]`)!
pub fn emit_w1_level_4h(e: &mut Emit, p: &WalkParams, k: usize, d_cap: usize, ctz_cap: usize, bits4: [u16; 4]) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let [h0, h1, h2, h3, _] = p.h_lanes;
    let [b_f1, b_ov, b_sb, b_f2] = bits4;

    // 1. Exact `T_hat` (`w = d + 4`) on 4 helpers -> `t_ext = T_hat (ov-corrected)`, `h3 = ov_t` -> `Hmr(h3, b_ov)`
    emit_compute_t_hat_level_4h(e, p, k, d_cap, true);
    e.hmr(h3, b_ov);

    // 2. `h_f1 = h0 = r_reg[m - 1]`, `h_sb = h1`, `case123 #1` on `fc_c1 = [h2, h3]` (`2` clean helpers!)
    let fc_c1 = [h2, h3];
    if p.n==256 && p.c_p==0x1000003d1 && ctz_cap==20 && d_cap<=20 && (125..=127).contains(&k) {
        early_sign(e,p,k,d_cap,b_sb);
        tail_field(e,h0,r_reg,t_big,&t_ext,&p.p_lanes,false,false,Some(h1));
    } else {
    e.cx(r_reg[m - 1], h0);
    let mut x_ext = r_reg.to_vec();
    x_ext.push(h1);
    let dpool_c1 = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_ext, t_big, &t_ext, &fc_c1]);
    case123_replace_ex_cap(e, p, &[h0], &x_ext, t_big, &t_ext, &fc_c1, &dpool_c1, true, None, ctz_cap);

    // 3. `s_bit` correction under `h1`: `h_tn_msb = h2`, `fc_sb = [h3, !h0]` (`2` helpers via `can_lend_vlast`!)
    {
        let fc_sb = [h3, h0];
        let mut t_big_ext = t_big.to_vec();
        t_big_ext.push(h2);
        let dpool_sb = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], r_reg, &t_big_ext, &t_ext, &fc_sb]);
        e.cneg_mod(&[h1], r_reg, &dpool_sb);
        e.difference(h1,&t_ext,&t_big_ext,&dpool_sb);
        e.x(h0);
        case123_replace_ex_cap_ex(e, p, &[h1], r_reg, &t_ext, &t_big_ext, &fc_sb, &dpool_sb, false, None, ctz_cap, true);
        e.x(h0);
        for j in 0..k + 1 {
            e.cswap(&[h1], t_big_ext[j], t_ext[j], &dpool_sb);
        }
        e.csub_mod(&[h1], &t_ext, &t_big_ext, &dpool_sb);
    }
    e.hmr(h1, b_sb);
    }

    // 4. Swap `(T_old, t_small)` under `h0`, flip `sig`
    let dpool_sw = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, h3, p.sig_lane], t_big, &t_small]);
    for j in 0..k {
        e.cswap(&[h0], t_big[j], t_small[j], &dpool_sw);
    }
    e.cx(h0, p.sig_lane);

    // 5. `fire2 = h0 & r_reg[m - 1]` into `h1`, `Hmr(h0, b_f1)` FIRST (frees `h0` for `t2_ext[k]`!)
    e.ccx(h0, r_reg[m - 1], h1);
    e.hmr(h0, b_f1);

    let t_new = &p.v_lanes[..k + 1];
    let mut t2_ext = t_small.clone();
    t2_ext.push(h0);
    let dpool_f2 = make_dirty(&p.p_lanes, &[], &[&[h1, p.sig_lane], r_reg, t_new, &t2_ext, &fc_c1]);
    e.cadd_mod(&[h1], t_new, &t2_ext, &dpool_f2);
    case123_replace_ex_cap(e, p, &[h1], r_reg, t_new, &t2_ext, &fc_c1, &dpool_f2, false, None, ctz_cap);
    for j in 0..k + 1 {
        e.cswap(&[h1], t_new[j], t2_ext[j], &dpool_f2);
    }
    e.cswap(&[h1], h0, r_reg[m - 1], &dpool_f2);
    e.cx(h1, p.sig_lane);
    e.hmr(h1, b_f2);
}

/// Standalone `Q = 626, e = 19, Sym-(128, 128)` `W1` level `k = 127` on STRICTLY 4 helpers (`max_q <= 625`)!
pub fn emit_w1_k127_sym128(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize) {
    emit_w1_level_4h(e, p, 127, d_cap, ctz_cap, SYM128_K127_BITS);
}

/// Standalone `W2` level `k` (`k = 126` or `127`) on STRICTLY 4 clean helpers (`h_lanes[0..4]`)!
// Shared trial with one combined history bit. Phase taps use
// the very same physical labels as the separate tail trials.
fn tail_trial(s:&mut Emit,p:&WalkParams,k:usize,phase:u16,cand:u16,top:u16,
              spare:Option<u16>,record:u16) {
    let m=p.n-k;
    let r=&p.r_lanes[..m];
    let x=[r,&[top]].concat();
    let high=r[m-1];
    let t=&p.v_lanes[..=k];
    let b=p.t_reg(k);
    let d=&p.p_lanes;
    let choose=|s:&mut Emit,q| {
        s.x(high);
        s.clt(&[t[k],high,b[k-1]],&t[1..k],&b[..k-1],q,d);
        s.x(high);
    };
    let arm=|s:&mut Emit,q|{
        s.cx(t[k],q);
        s.cx(t[k-1],q);
        s.ccx(t[k],t[k-1],q);
    };
    s.cx(high,cand);
    choose(s,cand);
    s.hmr(high,p.scratch_bit);
    s.difference(cand,&t[..k],&b,d);
    arm(s,phase);
    tail_field_mode(s,phase,&x,t,&b,d,false,true,spare,cand);
    arm(s,phase);
    s.x(top);s.ccx(cand,top,phase);s.x(top);
    s.cx(phase,cand);s.ccx(top,t[k],cand);
    s.csub_asym(&[phase],&b,t,cand,d);
    s.ccx(phase,t[k],cand);
    s.z_c(cand,p.scratch_bit);
    s.bstore0(p.scratch_bit);
    s.ccx(phase,t[k],cand);
    s.z_c(phase,record);
    s.bstore0(record);
    s.cx(phase,p.sig_lane);
    s.cx(top,phase);s.ccx(top,t[k],phase);
    arm(s,cand);
    tail_field(s,cand,&x,&b,t,d,true,false,spare);
    s.cx(high,phase);s.cx(top,phase);
    s.cneg_mod(&[top],r,d);
    s.difference(top,&t[..k],&b,d);
    choose(s,top);
    s.cx(phase,cand);
    s.cx(cand,phase);
    arm(s,phase);
    tail_field(s,cand,&x,t,&b,d,false,false,Some(phase));
    s.cx(high,cand);
}

pub fn emit_w2_level_4h(e: &mut Emit, p: &WalkParams, k: usize, d_cap: usize, ctz_cap: usize, bits4: [u16; 4]) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_new = &p.v_lanes[..k + 1];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let [h0, h1, h2, h3, _] = p.h_lanes;
    let [b_f1, b_ov, b_sb, b_f2] = bits4;

    if p.n==256 && ctz_cap==20 && OPT_STEP_AB_HMR.load(Ordering::Relaxed) {
        tail_trial(e,p,k,h1,h2,h3,Some(h0),b_f2);
    } else {
        // STEP A + STEP B:
        let h_f2 = h1;
        let h_cand = h2;
        let h_rm = h3;
        if OPT_STEP_AB_HMR.load(Ordering::Relaxed) {
            // Recover the erased high digit from fire2 and T_new[k] before the shared division.
            let dpool_cf = make_dirty(&p.p_lanes, &[], &[&[h_cand, r_reg[m - 1], p.sig_lane], t_new, &t_small]);
            e.cx(r_reg[m - 1], h_cand);
            e.x(r_reg[m - 1]);
            e.clt(&[t_new[k], r_reg[m - 1], t_small[k - 1]], &t_new[1..k], &t_small[..k - 1], h_cand, &dpool_cf);
            e.x(r_reg[m - 1]);
            e.hmr(r_reg[m - 1], p.scratch_bit);

            let run_step_a = |e: &mut Emit, fc_use: &[u16], vlast_g: bool| {
                let mut x_ext = r_reg.to_vec();
                x_ext.push(h_rm);
                let dpool_a = make_dirty(&p.p_lanes, &[], &[&[h_f2, h_cand, p.sig_lane], &x_ext, t_new, &t_small, fc_use]);
                e.difference(h_cand,&t_new[..k],&t_small,&dpool_a);
                case123_replace_ex_cap_ex(e, p, &[h_cand], &x_ext, t_new, &t_small, fc_use, &dpool_a, false, Some(NONE), ctz_cap, vlast_g);
            };
            run_step_a(e, &[h0, h1], false);
            e.x(h_rm);
            e.ccx(h_cand, h_rm, h_f2);
            e.x(h_rm);
            e.cx(h_f2, h_cand);
            e.cx(h_rm, h_cand);
            let dpool_sub = make_dirty(&p.p_lanes, &[], &[&[h_f2, h_cand, p.sig_lane], t_new, &t_small]);
            e.csub_asym(&[h_f2], &t_small, t_new, h_cand, &dpool_sub);
            e.ccx(h_f2, t_new[k], h_cand);
            e.z_c(h_cand, p.scratch_bit);
            e.bstore0(p.scratch_bit);
            e.ccx(h_f2, t_new[k], h_cand);
            e.z_c(h_f2, b_f2);
            e.bstore0(b_f2);

            e.cx(h_f2, p.sig_lane);
            e.cx(h_f2,h_cand);
            e.cx(h_rm,h_cand);
            e.cx(h_cand,h_f2);
            e.cx(h_rm,h_f2);
            finish_candidate(e,p,h_cand,h_rm,r_reg,t_new,&t_small,&[h0,h1],ctz_cap);
        } else {
            // Baseline Step A + Step B (collaborating-lab exact `tc[127] == 1 => fire2 == 1` bypass):
            let toggle_cand_f2 = |e: &mut Emit| {
                let dpool_cf = make_dirty(&p.p_lanes, &[], &[&[h_cand, r_reg[m - 1], p.sig_lane], t_new, &t_small]);
                e.x(r_reg[m - 1]);
                e.clt(&[t_new[k], r_reg[m - 1], t_small[k - 1]], &t_new[1..k], &t_small[..k - 1], h_cand, &dpool_cf);
                e.x(r_reg[m - 1]);
            };
            toggle_cand_f2(e);
            let run_step_a = |e: &mut Emit, fc_use: &[u16]| {
                let mut x_ext = r_reg.to_vec();
                x_ext.push(h_rm);
                let dpool_a = make_dirty(&p.p_lanes, &[], &[&[h_f2, h_cand, p.sig_lane], &x_ext, t_new, &t_small, fc_use]);
                e.difference(h_cand,&t_new[..k],&t_small,&dpool_a);
                case123_replace_ex_cap(e, p, &[h_cand], &x_ext, t_new, &t_small, fc_use, &dpool_a, false, Some(NONE), ctz_cap);
            };
            run_step_a(e, &[h0, h1]);
            e.x(h_rm);
            e.ccx(h_cand, h_rm, h_f2);
            e.x(h_rm);
            e.reverse(|sub| run_step_a(sub, &[h0]));
            toggle_cand_f2(e);
            e.cx(r_reg[m - 1], h_f2);
            e.z_c(h_f2, b_f2);
            e.bstore0(b_f2);

            let dpool_top = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, h3, p.sig_lane], r_reg, t_new, &t_small]);
            e.cswap(&[], r_reg[m - 1], h0, &dpool_top);
            let mut tc_full = t_small.clone();
            tc_full.push(h0);
            let fc_b = [h2, h3];
            let dpool_b = make_dirty(&p.p_lanes, &[], &[&[h_f2, p.sig_lane], r_reg, t_new, &tc_full, &fc_b]);
            e.cx(h_f2, p.sig_lane);
            case123_replace_ex_cap(e, p, &[h_f2], r_reg, t_new, &tc_full, &fc_b, &dpool_b, false, None, ctz_cap);
            for j in 0..k + 1 {
                e.cswap(&[h_f2], t_new[j], tc_full[j], &dpool_b);
            }
            e.csub_mod(&[h_f2], t_new, &tc_full, &dpool_b);
            e.cx(r_reg[m - 1], h_f2);
        }
        // Now ALL 4 helpers `h0, h1, h2, h3` are `0` CLEAN!

        // STEP C: Exact Call 4 (`fc_c4 = [h2, h3]`) + Call 5 (`fc_c5 = [h3, !h0]` via `can_lend_vlast`!)
        let toggle_try1 = |e: &mut Emit| {
            e.x(t_new[k]);
            e.x(t_new[k - 1]);
            e.ccx(t_new[k], t_new[k - 1], h0);
            e.x(t_new[k - 1]);
            e.x(t_new[k]);
            e.x(h0);
        };
        toggle_try1(e);
        let mut x_c4 = r_reg.to_vec();
        x_c4.push(h1);
        let fc_c4 = [h2, h3];
        let dpool_c4 = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_c4, t_new, &t_small, &fc_c4]);
        case123_replace_ex_cap(e, p, &[h0], &x_c4, t_new, &t_small, &fc_c4, &dpool_c4, false, None, ctz_cap);

        e.cx(h1, h2);
        let mut x_c5 = r_reg.to_vec();
        x_c5.push(h2);
        let fc_c5 = [h3, h0];
        let dpool_c5 = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], &x_c5, t_new, &t_small, &fc_c5]);
        e.x(h0);
        case123_replace_ex_cap_ex(e, p, &[h1], &x_c5, &t_small, t_new, &fc_c5, &dpool_c5, false, None, ctz_cap, true);
        e.x(h0);
        e.cx(h0, h1);
        e.cx(r_reg[m - 1], h1);
        toggle_try1(e);

    }
    let f1 = r_reg[m - 1];
    e.z_c(f1, b_f1);
    e.bstore0(b_f1);
    e.cx(f1, p.sig_lane);
    let dpool_sw = make_dirty(&p.p_lanes, &[], &[&[f1, h0, h1, h2, h3, p.sig_lane], t_big, &t_small]);
    for j in 0..k {
        e.cswap(&[f1], t_big[j], t_small[j], &dpool_sw);
    }

    // STEP D: Compute `h_diff = h3 = [q_hat == q_1 + 1]` via 2-bit `(q_d, q_{d+1})` split (EXACT `w = d + 4`),
    //         leaving `t_ext = T_new` intact (`h0 = h1 = h2 = 0`, `h3 = h_diff`)!
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let end=d_cap.min(k-1);
    let bundle=p.n==256 && end>7 && end<=20;
    if bundle { tail_difference(e,h0,h3,r_reg,t_big,&t_ext,end,&p.p_lanes); }
    for d in 0..if bundle {7} else {end} {
        let j = k - d;
        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, f1, h3], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(f1);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        toggle_en_d(e);

        let mut q_final: Vec<u16> = Vec::with_capacity(d + 2);
        q_final.extend_from_slice(&t_big[j..k]);
        q_final.push(h1);
        q_final.push(h2);
        let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h3, p.sig_lane], &t_ext, t_big, &q_final]);
        e.divmod_with_leading_one(h0, &t_ext, &t_big[..j], &q_final, None, &dpool_dm);

        if d>0 && d<=19 {
            let w=d+4;
            let q=q_final.clone();
            e.cx(h0,t_big[j-1]);
            residue_test(e,h0,h3,&r_reg[m-w..m-1],&t_big[j-w..j-1],
                         &t_small[j-w..j],t_big[j-1],&q,0,&t_small[j..k],&p.p_lanes,
                         p.p_shr_u128(p.n-2*w+1));
            e.cx(h0,t_big[j-1]);
        } else {
            // 2-way `q_msb` split on `(h0, h2)` via zero-`c_bit` `check_q_hat_gt_q1_const_msb_no_cbit` (2 passes instead of 4!)!
            let mut q_lo: Vec<u16> = Vec::with_capacity(d + 1);
            q_lo.extend_from_slice(&t_big[j..k]);
            q_lo.push(h1);
            e.cx(h2, h0);
            for &(q_msb_val, en_sub, rem_free) in &[(false, h0, h2), (true, h2, h0)] {
                e.cx(en_sub, r_reg[m - 1]);
                e.cx(en_sub, t_big[j - 1]);
                let mut rem: Vec<u16> = Vec::with_capacity(d + 4);
                rem.extend_from_slice(&t_small[j..k]);
                rem.push(v_k);
                rem.push(rem_free);
                rem.push(r_reg[m - 1]);
                rem.push(t_big[j - 1]);
                check_q_hat_gt_q1_const_msb_no_cbit(
                    e, p, k, d, en_sub, q_msb_val, r_reg, t_big, &t_small,
                    &q_lo, &rem, h3, &p.p_lanes,
                );
                e.cx(en_sub, t_big[j - 1]);
                e.cx(en_sub, r_reg[m - 1]);
            }
            e.cx(h2, h0);
        }
        e.reverse(|sub| {
            sub.divmod_with_leading_one(h0, &t_ext, &t_big[..j], &q_final, None, &dpool_dm);
        });
        toggle_en_d(e);
    }

    // STEP E: Convert `T_new -> [T_hat, h2 = ov_t]` by adding `h3 * T_old` into `[t_ext, h2]`,
    //         repay `b_ov`, `CX(h2, h3)` (`h3 = s_bit`), repay `b_sbit`, clear `h3` via `case123`,
    //         and run `reverse(emit_compute_t_hat_k127_4h(correct_ov = false))`!
    {
        let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, h3, p.sig_lane], t_big, &t_ext]);
        e.cadd_cout_with_mid(&[h3], t_big, &t_ext[..k], h0, &dpool_add, |e| {
            e.ccx(h0, t_ext[k], h2);
            e.cx(h0, t_ext[k]);
        });
    }
    e.z_c(h2, b_ov);
    e.bstore0(b_ov);
    e.cx(h2, h3);
    e.z_c(h3, b_sb);
    e.bstore0(b_sb);

    // Clear `h3 = s_bit`:
    e.x(h2);
    e.ccx(f1, h2, h0);
    e.x(h2);
    let mut x_e = r_reg.to_vec();
    x_e.push(h1);
    if OPT_STEP_E_HMR.load(Ordering::Relaxed) {
        // Exact Cut 1 (`k = 127`): erase `h3 = s_bit` into `p.scratch_bit` before Step E fwd,
        // eliminating 39-pass 3-ctrl `case123_guarded_en_1h` and repaying from `h1` before reverse!
        e.hmr(h3, p.scratch_bit);
        if p.n==256 && p.c_p==0x1000003d1 && d_cap<=20 {
            exact_product_sign(e,&[h0],r_reg,t_big,&t_ext,d_cap,h3,h1,&p.p_lanes,Some(p.scratch_bit));
        } else {
            let fc_e = [h3, h2];
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_e, t_big, &t_ext, &fc_e]);
            case123_replace_ex_cap_ex(e, p, &[h0], &x_e, t_big, &t_ext, &fc_e, &dpool_e, true, None, ctz_cap, true);
            e.z_c(h1, p.scratch_bit);
            e.bstore0(p.scratch_bit);
            e.reverse(|sub| {
                case123_replace_ex_cap_ex(sub, p, &[h0], &x_e, t_big, &t_ext, &fc_e, &dpool_e, true, None, ctz_cap, true);
            });
        }
    } else {
        {
            let dpool_ef = make_dirty(&p.p_lanes, &[], &[&[h0, h2, h3, p.sig_lane], &x_e, t_big, &t_ext]);
            case123_guarded_en_1h(e, p, h0, h2, &x_e, t_big, &t_ext, &dpool_ef, true, ctz_cap);
        }
        e.cx(h1, h3); // `h3` IS NOW `0` CLEAN!
        {
            let fc_e_rev = [h3, h2];
            let dpool_er = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_e, t_big, &t_ext, &fc_e_rev]);
            e.reverse(|sub| {
                case123_replace_ex_cap_ex(sub, p, &[h0], &x_e, t_big, &t_ext, &fc_e_rev, &dpool_er, true, None, ctz_cap, true);
            });
        }
    }
    e.x(h2);
    e.ccx(f1, h2, h0);
    e.x(h2);

    // Move `ov_t` from `h2 -> h3` and reverse `emit_compute_t_hat_level_4h(correct_ov = false)` (`[T_hat, h3] -> [t_old, 0]`)!
    let dpool_mv = make_dirty(&p.p_lanes, &[], &[&[h2, h3]]);
    e.cswap(&[], h2, h3, &dpool_mv);
    e.reverse(|sub| {
        emit_compute_t_hat_level_4h(sub, p, k, d_cap, false);
    });
}

/// Standalone `Q = 626, e = 19, Sym-(128, 128)` `W2` level `k = 127` on STRICTLY 4 helpers (`max_q <= 625`)!
pub fn emit_w2_k127_sym128(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize) {
    emit_w2_level_4h(e, p, 127, d_cap, ctz_cap, SYM128_K127_BITS);
}

/// `Q = 625` (`max_q = 624`) `Sym-(128, 128)` `k = 127` parameters (`V[127] = 502`, `H = [499, 500, 501]`, `sigma = 503`).
pub fn sym128_k127_params_625() -> WalkParams {
    let p = WalkParams {
        n: 256,
        r_lim: 128,
        v_lim: 128,
        c_p: (1u64 << 32) + 977,
        c_naf: vec![(32, false), (10, false), (6, true), (4, false), (0, false)],
        cm1_naf: vec![(32, false), (10, false), (6, true), (4, false)],
        p_naf: vec![
            (256, false),
            (32, true),
            (10, true),
            (6, false),
            (4, true),
            (0, true),
        ],
        r_lanes: (0..256u16).collect(),
        p_lanes: (256..493u16).collect(),
        v_lanes: V_LANES_E19_625.to_vec(),
        sig_lane: SIG_LANE_625,
        h_lanes: [H3_LANES_625[0], H3_LANES_625[1], H3_LANES_625[2], NONE, NONE],
        bit_base: 62552,
        bit_limit: 63998,
        scratch_bit: 63999,
        width: 625,
    };
    p
}

/// `Q = 625` (`max_q = 624`) level `k = 126` parameters: strictly 4 clean helpers `[499, 500, 501, V[127]=502]`.
pub fn sym128_k126_params_625() -> WalkParams {
    let p127 = sym128_k127_params_625();
    let v127 = p127.v_lanes[127];
    WalkParams {
        n: 256,
        r_lim: 129,
        v_lim: 127,
        c_p: p127.c_p,
        c_naf: p127.c_naf,
        cm1_naf: p127.cm1_naf,
        p_naf: p127.p_naf,
        r_lanes: p127.r_lanes,
        p_lanes: p127.p_lanes,
        v_lanes: p127.v_lanes[..127].to_vec(),
        sig_lane: p127.sig_lane,
        h_lanes: [H3_LANES_625[0], H3_LANES_625[1], H3_LANES_625[2], v127, NONE],
        bit_base: p127.bit_base,
        bit_limit: p127.bit_limit,
        scratch_bit: p127.scratch_bit,
        width: 625,
    }
}

pub const SYM128_K126_BITS_625: [u16; 4] = [63186, NONE, 63187, 63225];
pub const SYM128_K127_OV_BIT_BASE_625: u16 = 63189; // `63189..=63208` (`20` per-`d` `b_ov_d` bits)

// =================================================================================================
// `Q = 625` (`max_q <= 624`) LEVEL `k = 127` ROUND ON STRICTLY 3 CLEAN HELPERS (`H = [499, 500, 501]`)!
//   - Uses case123_pair_1h for the forward sign correction.
//   - Zero `Hmr(t_small[0])`, zero `AddMod_1h`, exact `w = d + 4` (`0` extra lambda!):
//     * `W1` `emit_compute_t_hat_k127_3h`: `d=0` 10-bit LUT + `d>=1` 2-stage (`q_msb -> h2`, `q_d -> h1`,
//       4-case `q_lo -> t_big[j..127]`) + split `divmod` (`q_lo1` then `cadd_cout` into `h1=ov_t` -> `Hmr(b_ov_d)`).
//     * W2 Step D uses the signed residue for d=1..19 and keeps the split fallback.
//     * `W2` Step E: 2-gate zero-`Hmr` `ov_t` clearing (`CX(f1, h1); CX(h0, h1)`) -> both Step E calls at `f_eff = 2`.
//     * `W2` `rev(T_hat)`: 6-gate 7-state `enter_case_7s` on `(h0, h1, h2, v_127)` immune to inactive `h1 = ov_t = 1`!
// =================================================================================================

/// Guarded 2-bit paired CTZ `case123` with 1 conditionally-clean helper `t` (`t == 0` when `g == 1`;
/// arbitrary `t` when `g == 0` -> 100% identity when `g == 0`).
#[allow(clippy::too_many_arguments)]
pub fn case123_pair_1h(
    e: &mut Emit,
    p: &WalkParams,
    g: u16,
    t: u16,
    x: &[u16],
    a: &[u16],
    b: &[u16],
    d: &[u16],
    sign: bool,
    cap: usize,
    add_plus: bool,
) {
    let m = x.len();
    assert!(m > cap && a.len() > cap && b.len() > cap && m + cap < p.n);
    if cap==20 && (128..=134).contains(&m) && (123..=128).contains(&a.len())
        && (123..=128).contains(&b.len()) && d.len()>=204 && p.n==256 && p.c_p==0x1000003d1 {
        if d.len()>=216 && (129..=133).contains(&m) && a.len().abs_diff(b.len())<=1 {
            tail_field(e,g,x,a,b,d,sign,add_plus,None);
            return;
        }
        short_pair(e,p,g,t,true,x,a,b,d,sign,add_plus);
        return;
    }
    let en = [g, t];
    let hoist = cap==20 && 2*(a.len().min(b.len())+1-cap)>=m && d.len()>=m+cap+10;
    if hoist { marker_mul(e,&[g],x,b,1,cap,d,Some((t,true))); }
    for even in [false, true] {
        let r = if even { b } else { a };
        let v = if even { a[0] } else { b[0] };
        let stride = if d.len() >= m+cap+16 && OPT_DIRECT_B5.load(Ordering::Relaxed) { 4 } else { 2 };
        for base in (usize::from(even)..cap).step_by(stride) {
            let end = (base + stride).min(cap);
            let gate = |e: &mut Emit| {
                let pred = if even { vec![g] } else { vec![g, b[0]] };
                e.zero_test(&pred, &r[..base], t, d);
                e.zero_test(&pred, &r[..end], t, d);
            };
            gate(e);
            let rem = &r[base..];
            if end > base+2 {
                let v_reg = [rem[0], v];
                let max_v = end-base-1;
                let hi: Vec<_> = rem.iter().rev().take(max_v).copied().collect();
                let eng = MaskEngine::Direct { v_reg: &v_reg, max_v };
                let xe = [x, &r[..base]].concat();
                let normalize = |s: &mut Emit| {
                    s.ccx(g, t, v);
                    norm_implicit(s, &en, rem, &v_reg, d);
                };
                let shift = |s: &mut Emit| {
                    for j in 0..max_v {
                        emit_direct_gt_cswap(s,&v_reg,max_v,j,&en,xe[j],hi[j],d);
                    }
                    s.barrel_rot_right(&en,&xe,&v_reg,d);
                    s.crot_right(&en,&xe,base,d);
                };
                normalize(e);
                if even {
                    if !hoist { implicit_rows(e, &en, &rem[1..], x, m-1, &[], eng, d); }
                    e.reverse(shift);
                } else {
                    implicit_rows(e, &en, &b[1..], &xe, m, &hi, eng, d);
                }
                if !add_plus {
                    for &q in &xe { e.ccx(g,t,q); }
                    for j in 0..max_v { emit_direct_gt_mcx(e,&v_reg,max_v,j,&en,hi[j],d); }
                }
                let naf = if add_plus { &p.c_naf } else { &p.cm1_naf };
                for &(j, neg) in naf {
                    if j >= xe.len() { continue; }
                    let dec = |s: &mut Emit| dec_through_mask(s, g, &en, &xe[j..], &hi, eng, d);
                    if neg { e.reverse(dec); } else { dec(e); }
                }
                if even {
                    e.reverse(|s| implicit_rows(s, &en, &a[1..], &xe, xe.len(), &hi, eng, d));
                    if sign {
                        let cc = [g,t,x[m-1]];
                        for &q in &r[..base] { e.mcx_dirty(&cc,q,d); }
                        for j in 0..max_v { emit_direct_gt_mcx(e,&v_reg,max_v,j,&cc,hi[j],d); }
                    }
                } else {
                    shift(e);
                    if !hoist { e.reverse(|s| implicit_rows(s, &en, &rem[1..], x, m-1, &[], eng, d)); }
                }
                e.reverse(normalize);
                gate(e);
                continue;
            }
            let c = rem[0];
            let ext = *rem.last().unwrap();
            let dyn_en = [g, t, v];
            let norm = |e: &mut Emit| {
                e.ccx(g, t, v);
                if end > base + 1 {
                    e.zero_test(&en, &[c], v, d);
                    e.crot_right(&dyn_en, rem, 1, d);
                }
                e.ccx(g, t, c);
            };
            norm(e);
            let xe = [x, &r[..base]].concat();
            let shift = |e: &mut Emit| {
                e.cswap(&dyn_en, xe[0], ext, d);
                e.crot_right(&dyn_en, &xe, 1, d);
                if base > 0 {
                    for j in 0..base {
                        e.cswap(&en, x[j], r[j], d);
                    }
                    e.crot_right(&en, x, base, d);
                }
            };
            let mul = |e: &mut Emit, src: &[u16], dst: &[u16], extra: bool| {
                if hoist {
                    let eng=MaskEngine::Direct { v_reg:&[v],max_v:1 };
                    let high=if extra { std::slice::from_ref(&ext) } else { &[] };
                    implicit_rows(e,&en,src,dst,dst.len(),high,eng,d);
                    return;
                }
                for i in (0..dst.len()).rev() {
                    let z = &dst[i + 1..];
                    let ctrl = [g, t, dst[i]];
                    let n = src.len().min(z.len());
                    if extra && src.len() > z.len() {
                        e.mcx_dirty(&[g, t, v, dst[i], src[z.len()]], ext, d);
                    }
                    if n == 0 {
                        continue;
                    }
                    if !extra && n == z.len() {
                        e.cadd_mod(&ctrl, &src[..n], z, d);
                        continue;
                    }
                    e.cadd_cout_with_mid(&ctrl, &src[..n], &z[..n], c, d, |sub| {
                        if n < z.len() {
                            sub.cinc_dirty(&[g, t, c], &z[n..], d);
                        }
                        if extra {
                            if n == z.len() {
                                sub.mcx_dirty(&[g, t, c, v], ext, d);
                            } else {
                                sub.zero_test(&[g, t, c, v], &z[n..], ext, d);
                            }
                        }
                    });
                }
            };
            if even {
                if !hoist { mul(e, &rem[1..], x, false); }
                e.reverse(shift);
            } else {
                mul(e, &b[1..], &xe, true);
            }
            if !add_plus {
                for &q in &xe {
                    e.ccx(g, t, q);
                }
                e.mcx_dirty(&dyn_en, ext, d);
            }
            let naf = if add_plus { &p.c_naf } else { &p.cm1_naf };
            for &(j, neg) in naf {
                let s = &xe[j..];
                if neg {
                    e.cinc_dirty(&en, s, d);
                    e.zero_test(&dyn_en, s, ext, d);
                } else {
                    e.zero_test(&dyn_en, s, ext, d);
                    e.cdec_dirty(&en, s, d);
                }
            }
            if even {
                e.reverse(|sub| mul(sub, &a[1..], &xe, true));
                if sign {
                    for &q in &r[..base] {
                        e.mcx_dirty(&[g, t, x[m - 1]], q, d);
                    }
                    e.mcx_dirty(&[g, t, v, x[m - 1]], ext, d);
                }
            } else {
                shift(e);
                if !hoist { e.reverse(|sub| mul(sub, &rem[1..], x, false)); }
            }
            e.reverse(norm);
            gate(e);
        }
    }
    if hoist { e.reverse(|s| marker_mul(s,&[g,b[0]],x,a,0,cap,d,Some((t,true)))); }
}

/// Exact 2-bit `q_hat(d = 0)` LUT for `k = 127` (`w = 4`, `10` input bits `[r_lo(3), t_lo(3), t_hi(4)]`).
fn qhat_k127_d0_table(p: &WalkParams) -> Vec<u64> {
    let p_hi = p.p_shr_u128(125 + 123 + 1);
    let mut table = vec![0u64; 1024];
    for idx in 0..1024usize {
        let r_lo_v = idx & 7;
        let t_lo_v = (idx >> 3) & 7;
        let t_hi_v = (idx >> 6) & 15;
        let q_hi = (p_hi / (8 + r_lo_v as u128)) as u64;
        debug_assert!(q_hi >= 8 && q_hi < 16);
        let t_top = (t_hi_v >> 1) as u64;
        let rem0 = q_hi.wrapping_sub(t_top) & 15;
        let t_div = 8 + t_lo_v as u64;
        let q1 = u64::from(rem0 >= t_div);
        let rem1 = rem0 - q1 * t_div;
        let win = (rem1 << 1) | (((t_hi_v & 1) ^ 1) as u64);
        let q0 = u64::from(win >= t_div);
        table[idx] = q0 | (q1 << 1);
    }
    table
}

/// Exact `q_hat[0..d]` calculator with top 2 bits `(q_hat[d], q_hat[d + 1]) = (q_d_val, q_msb_val)` fixed (`d >= 1`).
#[allow(clippy::too_many_arguments)]
fn compute_q_hat_d_exact_const_top2(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_sub: u16,
    q_d_val: bool,
    q_msb_val: bool,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_lo: &[u16], // `d` bits (`t_big[j..k]`)
    rem: &[u16],  // `w = d + 4` bits
    c_bit: u16,   // leased `t_big[j - 1]`
    dirty: &[u16],
) {
    assert!(d >= 1);
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    assert_eq!(q_lo.len(), d);
    assert_eq!(rem.len(), w);
    let sr = m - w;
    let st = j - w;
    let sh_q = w - 3; // `d + 1`
    let p_hi = p.p_shr_u128(sr + st + sh_q);
    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1];
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..w];
    let dpool = make_dirty(dirty, &[], &[&[en_sub, c_bit], r_lo, t_lo, t_hi, q_lo, rem]);

    emit_q_hi_into_rem(e, p, en_sub, r_lo, rem, p_hi, c_bit, true, &[], &dpool, false);
    let sub_t_top = |e: &mut Emit| {
        if !t_top.is_empty() {
            if t_top.len() == w {
                e.csub_mod(&[en_sub], t_top, rem, &dpool);
            } else {
                e.csub_asym_guarded(en_sub, &[en_sub], t_top, rem, c_bit, &dpool);
            }
        }
    };
    sub_t_top(e);
    if q_msb_val {
        e.csub_norm_div(&[en_sub], t_lo, rem, &dpool);
    }

    let mut win = Vec::with_capacity(w + 1);
    win.extend_from_slice(rem);
    win.push(c_bit);
    // Step `s = d` (constant `q_d_val`):
    e.cswap(&[en_sub], rem[w - 1], c_bit, &dpool);
    e.crot_left(&[en_sub], rem, 1, &dpool);
    e.x(t_hi[d]);
    e.ccx(en_sub, t_hi[d], rem[0]);
    e.x(t_hi[d]);
    if q_d_val {
        e.csub_norm_div(&[en_sub], t_lo, &win, &dpool);
    }

    // Forward restoring division for `s = d - 1` down to `0`:
    for s in (0..d).rev() {
        e.cswap(&[en_sub], rem[w - 1], c_bit, &dpool);
        e.crot_left(&[en_sub], rem, 1, &dpool);
        e.x(t_hi[s]);
        e.ccx(en_sub, t_hi[s], rem[0]);
        e.x(t_hi[s]);
        e.cge_norm_div(&[en_sub], &win, t_lo, q_lo[s], &dpool);
        e.csub_norm_div(&[en_sub, q_lo[s]], t_lo, &win, &dpool);
    }

    // Reverse restoring division without modifying `q_lo`:
    for s in 0..d {
        e.cadd_norm_div(&[en_sub, q_lo[s]], t_lo, &win, &dpool);
        e.x(t_hi[s]);
        e.ccx(en_sub, t_hi[s], rem[0]);
        e.x(t_hi[s]);
        e.crot_right(&[en_sub], rem, 1, &dpool);
        e.cswap(&[en_sub], rem[w - 1], c_bit, &dpool);
    }

    if q_d_val {
        e.cadd_norm_div(&[en_sub], t_lo, &win, &dpool);
    }
    e.x(t_hi[d]);
    e.ccx(en_sub, t_hi[d], rem[0]);
    e.x(t_hi[d]);
    e.crot_right(&[en_sub], rem, 1, &dpool);
    e.cswap(&[en_sub], rem[w - 1], c_bit, &dpool);

    if q_msb_val {
        e.cadd_norm_div(&[en_sub], t_lo, rem, &dpool);
    }
    e.reverse(sub_t_top);
    emit_q_hi_into_rem(e, p, en_sub, r_lo, rem, p_hi, c_bit, true, &[], &dpool, true);
}

/// 1-bit Gray-code QROM XOR directly into `tgt_bit` using ZERO external clean `c_bit` (`mcx_dirty` only on `1` entries).
fn qrom_1bit_no_cbit(e: &mut Emit, en: u16, addr: &[u16], tgt_bit: u16, tbl: &[u64], dpool: &[u16]) {
    let k = addr.len();
    let n_ent = 1usize << k;
    debug_assert_eq!(tbl.len(), n_ent);
    if k == 0 {
        if (tbl[0] & 1) == 1 {
            e.cx(en, tgt_bit);
        }
        return;
    }
    let mut cc = Vec::with_capacity(1 + k);
    cc.push(en);
    cc.extend_from_slice(addr);
    let mut cur_mask = 0usize; // bits of `addr` currently X-flipped
    for step in 0..n_ent {
        let g = step ^ (step >> 1);
        if (tbl[g] & 1) == 1 {
            let want_mask = (!g) & (n_ent - 1);
            let diff = cur_mask ^ want_mask;
            for b in 0..k {
                if (diff >> b) & 1 == 1 {
                    e.x(addr[b]);
                }
            }
            cur_mask = want_mask;
            e.mcx_dirty(&cc, tgt_bit, dpool);
        }
    }
    for b in 0..k {
        if (cur_mask >> b) & 1 == 1 {
            e.x(addr[b]);
        }
    }
}

// XOR a word table using its positive-polarity algebraic normal form.
// With no clean scratch, seed each first variable only on traversal 1.
// Differences of corresponding dirty nodes then equal prefix monomials.
fn xor_anf_dirty(e: &mut Emit, en: Option<u16>, a: &[u16], t: &[u16], table: &[u64], dirty: &[u16]) {
    xor_anf_bank(e,en,a,t,table,dirty,&[]);
}

fn xor_anf_bank(e: &mut Emit, en: Option<u16>, a: &[u16], t: &[u16], table: &[u64], dirty: &[u16], clean: &[u16]) {
    let n = a.len();
    // Split on the last r address lines. For each lower address
    // form the ANF in the r remaining variables. Two evaluations
    // cancel the bank's initial contents. The constant coefficient
    // goes straight into the output and is omitted from cleanup.
    if !t.is_empty() && n>=5 && n<=12 && t.len()<=24 {
        let b=t.len();
        let factor=if clean.is_empty(){6usize}else if clean.len()<3{4}else{3};
        let best=(1..n-1).filter(|&r| b*(1<<r)<=64 && b*((1<<r)-1)+n<=dirty.len())
            .min_by_key(|&r| (factor<<(n-r))+4*b*((1<<r)-1));
        if let Some(r)=best.filter(|&r| (factor<<(n-r))+4*b*((1<<r)-1)<(2<<n)) {
            let h=n-r;
            let l=(1<<r)-1;
            let (bank,d)=dirty.split_at(b*l);
            let mut tab=vec![0u64;1<<h];
            let mask=(1u64<<b)-1;
            for i in 0..1<<h {
                let v=table[i]&mask;
                let mut word=v<<(b*l);
                for j in 1..=l {
                    let mut v=0;
                    let mut idx=j;
                    loop {
                        v^=table[i+(idx<<h)]&mask;
                        if idx==0 { break; }
                        idx=(idx-1)&j;
                    }
                    word|=v<<(b*(j-1));
                }
                tab[i]=word;
            }
            let read=|s: &mut Emit| {
                let fold=|z: &mut Emit| {
                    for i in (0..r).rev() {
                        for j in 1..1<<i {
                            for k in 0..b {
                                let u=bank[(j-1)*b+k];
                                let v=bank[(j+(1<<i)-1)*b+k];
                                z.ccx(a[h+i],v,u);
                            }
                        }
                    }
                };
                fold(s);
                for i in 0..r {
                    for k in 0..b { s.ccx(a[h+i],bank[((1<<i)-1)*b+k],t[k]); }
                }
                s.reverse(fold);
            };
            let word=[bank,t].concat();
            let deposit=|s: &mut Emit, dst: &[u16], values: &[u64]| {
                if clean.is_empty() { xor_anf_raw(s,en,&a[..h],dst,values,d); }
                else { xor_anf_clean(s,en.unwrap(),&a[..h],dst,values,clean,clean.len(),d); }
            };
            read(e);
            deposit(e,&word,&tab);
            read(e);
            let un:Vec<_>=tab.iter().map(|x|x&((1u64<<(l*b))-1)).collect();
            deposit(e,bank,&un);
            return;
        }
    }

    if clean.is_empty() { xor_anf_raw(e,en,a,t,table,dirty); }
    else { xor_anf_clean(e,en.unwrap(),a,t,table,clean,clean.len(),dirty); }
}

fn xor_anf_raw(e: &mut Emit, en: Option<u16>, a: &[u16], t: &[u16], table: &[u64], dirty: &[u16]) {
    let n = a.len();
    assert_eq!(table.len(), 1 << n);
    assert!(dirty.len() >= n);
    let mut coef = table.to_vec();
    for i in 0..n {
        for m in 0..coef.len() {
            if m & (1 << i) != 0 { coef[m] ^= coef[m ^ (1 << i)]; }
        }
    }
    let mut live: Vec<bool> = coef.iter().map(|&v| v != 0).collect();
    for m in (1..coef.len()).rev() {
        if live[m] { live[m ^ (1 << m.ilog2())] = true; }
    }
    fn visit(e: &mut Emit, a: &[u16], t: &[u16], coef: &[u64], live: &[bool],
             d: &[u16], m: usize, start: usize) {
        let last = a.len()-1;
        let pair = start <= last && paired_word(e, d[0], a[last], t, coef[m], coef[m | (1 << last)]);
        if !pair {
            for (j, &q) in t.iter().enumerate() {
                if coef[m] >> j & 1 != 0 { e.cx(d[0], q); }
            }
        }
        let mut prev = None;
        for i in start..a.len()-usize::from(pair) {
            let child = m | (1 << i);
            if !live[child] { continue; }
            if coef[child].count_ones() <= 5 &&
                (i+1..a.len()).all(|j| !live[child | (1 << j)]) {
                xor_product_word(e, d[0], a[i], t, coef[child]);
            } else {
                next_product(e, d[0], d[1], &mut prev, a[i]);
                visit(e, a, t, coef, live, &d[1..], child, i + 1);
            }
        }
        if let Some(x) = prev { e.ccx(d[0], x, d[1]); }
    }
    for (j, &q) in t.iter().enumerate() {
        if coef[0] >> j & 1 != 0 {
            if let Some(c) = en { e.cx(c, q); } else { e.x(q); }
        }
    }
    // Collect the unseeded visits first. They only XOR targets and
    // restore their loans, so they commute with every seeded visit.
    let mut prev = None;
    for seeded in [false,true] {
        for i in 0..n {
            if !live[1 << i] { continue; }
            if seeded {
                if let Some(c) = en { next_product(e, c, dirty[0], &mut prev, a[i]); }
                else { e.cx(a[i], dirty[0]); }
            }
            visit(e, a, t, &coef, &live, dirty, 1 << i, i + 1);
            if seeded && en.is_none() { e.cx(a[i], dirty[0]); }
        }
    }
    if let (Some(c), Some(x)) = (en, prev) { e.ccx(c, x, dirty[0]); }
}

/// Exact `Q_hi` loader into `rem[0..w]` using ZERO external clean `c_bit` (`d >= 1`, `var_bits = w - 1 >= 4`).
/// Exploits `Q_hi[w - 1] === 1` (Path 1: `rem[w - 1]` is clean `c_bit`) and slice-internal clean `c_bit` + `qrom_1bit_no_cbit` (Path 3).
#[allow(clippy::too_many_arguments)]
/// Uncontrolled or 1-control `Q_hi = floor(p_hi / (2^{w-1} + r_lo))` loader into `rem[0..w]` with ZERO external `c_bit`.
fn emit_q_hi_into_rem_no_cbit(
    e: &mut Emit,
    p: &WalkParams,
    en: u16,
    r_lo: &[u16],
    rem: &[u16],
    p_hi: u128,
    dirty: &[u16],
    inv: bool,
) {
    emit_q_hi_into_rem_no_cbit_opt(e, p, Some(en), r_lo, rem, p_hi, dirty, inv);
}

#[allow(clippy::too_many_arguments)]
fn emit_q_hi_into_rem_no_cbit_opt(
    e: &mut Emit,
    p: &WalkParams,
    en_opt: Option<u16>,
    r_lo: &[u16],
    rem: &[u16],
    p_hi: u128,
    dirty: &[u16],
    inv: bool,
) {
    let var_bits = r_lo.len();
    let w = rem.len();
    assert_eq!(var_bits + 1, w);
    let base_r = 1u128 << var_bits;
    let msb = 1u128 << (w - 1);
    let en_excl: Vec<u16> = en_opt.into_iter().collect();
    let dpool = make_dirty(dirty, &[], &[&en_excl, r_lo, rem]);

    let gray_qrom_opt = |e: &mut Emit,
                         addr: &[u16],
                         tgt: &[u16],
                         tbl: &[u64],
                         c_bit: u16,
                         extra_clean: &[u16]| {
        if let Some(en) = en_opt {
            gray_qrom_xor_ex(e, en, addr, tgt, tbl, c_bit, true, extra_clean, true, &dpool);
        } else {
            let b = addr.len();
            if b == 0 {
                let v = tbl[0];
                for (j, &q) in tgt.iter().enumerate() {
                    if ((v >> j) & 1) == 1 {
                        e.x(q);
                    }
                }
            } else {
                let half = 1usize << (b - 1);
                let top = addr[b - 1];
                e.x(top);
                gray_qrom_xor_ex(e, top, &addr[..b - 1], tgt, &tbl[..half], c_bit, false, extra_clean, false, &dpool);
                e.x(top);
                gray_qrom_xor_ex(e, top, &addr[..b - 1], tgt, &tbl[half..], c_bit, false, extra_clean, false, &dpool);
            }
        }
    };
    let qrom_1bit_opt = |e: &mut Emit, addr: &[u16], tgt_bit: u16, tbl: &[u64]| {
        if let Some(en) = en_opt {
            qrom_1bit_no_cbit(e, en, addr, tgt_bit, tbl, &dpool);
        } else {
            let b = addr.len();
            if b == 0 {
                if (tbl[0] & 1) == 1 {
                    e.x(tgt_bit);
                }
            } else {
                let half = 1usize << (b - 1);
                let top = addr[b - 1];
                e.x(top);
                qrom_1bit_no_cbit(e, top, &addr[..b - 1], tgt_bit, &tbl[..half], &dpool);
                e.x(top);
                qrom_1bit_no_cbit(e, top, &addr[..b - 1], tgt_bit, &tbl[half..], &dpool);
            }
        }
    };

    if var_bits <= 8 {
        let mut tbl_lo = vec![0u64; 1usize << var_bits];
        for x in 0..(1usize << var_bits) {
            let q = p_hi / (base_r + x as u128);
            debug_assert!(q >= msb && q < (msb << 1), "Q_hi {} out of [2^{}, 2^{})", q, w - 1, w);
            tbl_lo[x] = (q - msb) as u64;
        }
        if dpool.len() >= var_bits {
            if let Some(en)=en_opt {
                latent_table(e,en,r_lo,&rem[..w-1],&tbl_lo,&[],&dpool);
            }else{xor_anf_dirty(e,None,r_lo,&rem[..w-1],&tbl_lo,&dpool);}
            if let Some(en) = en_opt { e.cx(en, rem[w - 1]); } else { e.x(rem[w - 1]); }
            return;
        }
        let flip_msb = |e: &mut Emit| {
            if let Some(en) = en_opt {
                e.cx(en, rem[w - 1]);
            } else {
                e.x(rem[w - 1]);
            }
        };
        if !inv {
            gray_qrom_opt(e, r_lo, &rem[..w - 1], &tbl_lo, rem[w - 1], &[]);
            flip_msb(e);
        } else {
            flip_msb(e);
            gray_qrom_opt(e, r_lo, &rem[..w - 1], &tbl_lo, rem[w - 1], &[]);
        }
        return;
    }

    // Path 3 (`var_bits >= 9`, `w >= 10`): exact QROM-MAC with ZERO external `c_bit`!
    let is_quad = w >= 15;
    let lo = if is_quad { (2 * w - 5) / 3 } else { w / 2 };
    let seg_bits = var_bits - lo;
    let b_lo = lo + 1;
    let chunk = w - 1 - b_lo;
    let tail = b_lo - chunk;
    let h_len = w - b_lo;
    assert!(chunk >= tail && tail >= 1 && seg_bits >= 1 && h_len == chunk + 1);
    let r_top = &r_lo[lo..var_bits];
    let r_dx = &r_lo[..lo];
    let rem_lo = &rem[..b_lo];
    let rem_tmp = &rem[b_lo..w - 1];
    let rem_hi_lo = rem_tmp;
    let rem_top = rem[w - 1];
    let n_seg = 1usize << seg_bits;

    let c_w: usize = if is_quad {
        let denom = (1u128 << (w - 1)) as f64;
        let c_max_est = ((p_hi as f64) * ((1u64 << (2 * lo)) as f64) / (denom * denom * denom)).ceil() as u64 + 2;
        let bits = (64 - c_max_est.leading_zeros()) as usize;
        bits.clamp(1, chunk)
    } else {
        0
    };
    let mut quad_pairs: Vec<(usize, usize, usize)> = Vec::new();
    if is_quad {
        for i in 0..lo {
            for j in i..lo {
                let sh = 2 * lo - i - j - usize::from(i != j);
                if sh <= c_w {
                    quad_pairs.push((i, j, sh));
                }
            }
        }
    }

    let tail_mask = (1u64 << tail) - 1;
    let mut tbl_b_hi = vec![0u64; n_seg];
    let mut tbl_b_lo = vec![0u64; n_seg];
    let mut tbl_c = if is_quad { vec![0u64; n_seg] } else { Vec::new() };
    let mut tbl_alo = vec![0u64; n_seg];
    let mut tbl_ahi_lo = vec![0u64; n_seg];
    let mut tbl_ahi_lsb = vec![0u64; n_seg];
    let max_prod = (1u64 << b_lo) - 1;
    let hi_msb = 1u64 << (h_len - 1);
    for s in 0..n_seg {
        let (a_s, b_s, c_s) = qrom_mac_seg_coeffs(p_hi, w, lo, seg_bits, c_w, is_quad, s, &quad_pairs);
        let a_lo = a_s & max_prod;
        let a_hi = a_s >> b_lo;
        tbl_b_hi[s] = b_s >> tail;
        tbl_b_lo[s] = b_s & tail_mask;
        if is_quad {
            tbl_c[s] = c_s;
        }
        tbl_alo[s] = a_lo;
        tbl_ahi_lo[s] = a_hi - hi_msb;
        tbl_ahi_lsb[s] = a_hi & 1;
    }

    let load = |s: &mut Emit, tgt: &[u16], tbl: &[u64]| {
        if dpool.len() >= r_top.len() && r_top.len() <= 12 {
            if let Some(en)=en_opt {
                latent_table(s,en,r_top,tgt,tbl,&[],&dpool);
            }else{xor_anf_dirty(s,None,r_top,tgt,tbl,&dpool);}
        } else {
            // All target digits can be live on a transition.
            for (i,&bit) in tgt.iter().enumerate() {
                let col: Vec<_> = tbl.iter().map(|x| (x >> i) & 1).collect();
                qrom_1bit_opt(s, r_top, bit, &col);
            }
        }
    };
    let change = |s: &mut Emit, old: &[u64], next: &[u64]| {
        let delta: Vec<_> = old.iter().zip(next).map(|(a,b)| a ^ b).collect();
        load(s, rem_tmp, &delta);
    };
    let mut rem_lo_top = Vec::with_capacity(b_lo + 1);
    rem_lo_top.extend_from_slice(rem_lo);
    rem_lo_top.push(rem_top);

    // Only enabled quotient taps are read before the inverse.
    let with_en = |base:&[u16]| base.to_vec();
    let csub_asym_no_cbit = |e: &mut Emit, ctrls: &[u16], src: &[u16], dst: &[u16]| {
        // Each source bit used to trigger a full suffix decrement.
        // The terms commute and sum to one unsigned word subtraction.
        if src.len() >= 3 && dpool.len() >= dst.len() + ctrls.len() + 2 {
            csub_asym_dirty_mc(e, ctrls, src, dst, &dpool);
            return;
        }
        let mut cc = Vec::with_capacity(ctrls.len() + 1);
        cc.extend_from_slice(ctrls);
        for (bi, &sb) in src.iter().enumerate() {
            cc.push(sb);
            e.cdec_dirty(&cc, &dst[bi..], &dpool);
            cc.pop();
        }
    };
    let fwd_qrom_mac = |e: &mut Emit| {
        let joint: Vec<_> = tbl_alo.iter().zip(&tbl_b_hi)
            .map(|(a,b)| a | (b << b_lo)).collect();
        load(e, &rem[..w-1], &joint);
        choose_terms(e,en_opt,rem_tmp,tail,r_dx,&rem_lo_top,&dpool,|e|{
            for i in 0..lo {
                let sh = lo - i;
                let c_dx = with_en(&[r_dx[i]]);
                if sh > tail {
                    rounded_row(e, &c_dx, rem_tmp, sh-tail, &rem_lo_top, &dpool, true);
                } else {
                    let shift_l = tail - sh;
                    csub_asym_no_cbit(e, &c_dx, rem_tmp, &rem_lo_top[shift_l..b_lo + 1]);
                }
            }
        });
        change(e, &tbl_b_hi, &tbl_b_lo);
        let low=|e:&mut Emit| {
            for i in 0..lo {
                let sh = lo - i;
                let c_dx = with_en(&[r_dx[i]]);
                if sh <= tail {
                    rounded_row(e, &c_dx, &rem_tmp[..tail], sh, &rem_lo_top, &dpool, true);
                }
            }
        };
        if tail<rem_tmp.len() && tail<=lo {
            choose_terms(e,en_opt,&rem_tmp[..=tail],0,&r_dx[lo-tail..],&rem_lo_top,&dpool,low);
        } else {low(e);}
        if is_quad {
            change(e, &tbl_b_lo, &tbl_c);
            for &(i, j, sh) in &quad_pairs {
                let c_ij: Vec<u16> = if i == j { with_en(&[r_dx[i]]) } else { with_en(&[r_dx[i], r_dx[j]]) };
                rounded_row(e, &c_ij, &rem_tmp[..c_w], sh, &rem_lo_top, &dpool, false);
            }
        }
        change(e, if is_quad { &tbl_c } else { &tbl_b_lo }, &tbl_ahi_lo);
        e.cdec_dirty(&[rem_top],rem_hi_lo,&dpool);
        e.cx(rem_hi_lo[0],rem_top);
        load(e, &[rem_top], &tbl_ahi_lsb);
        if let Some(en) = en_opt {
            e.cx(en, rem_top);
        } else {
            e.x(rem_top);
        }
    };
    if !inv {
        fwd_qrom_mac(e);
    } else {
        e.reverse(fwd_qrom_mac);
    }
    let _ = p;
}

/// Exact `W2 k = 127` (`3h`) quotient-difference check (`out_diff ^= en_sub & [q_hat >= q_1 + 1]`) for `d >= 1`
/// using STRICTLY `rem[0..w]` (`w = d + 4` bits, ZERO external `c_bit` and ZERO `s_win` sign qubit)!
/// Exploits `q_hat in {q_1, q_1 + 1}` and `s* = ctz(q_1 + 1)` so `0 <= R_s < T_lo < 2^w` at EVERY step!
#[allow(clippy::too_many_arguments)]
fn check_q_hat_gt_q1_3h(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    en_sub: u16,
    q_d_val: bool,
    q_msb_val: bool,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    q_lo: &[u16], // `d` bits (`t_big[j..k]`)
    rem: &[u16],  // `w = d + 4` clean `0` wires when `en_sub == 1`
    out_diff: u16,
    dirty: &[u16],
) {
    assert!(d >= 1);
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    assert_eq!(q_lo.len(), d);
    assert_eq!(rem.len(), w);
    let sr = m - w;
    let st = j - w;
    let sh_q = w - 3; // `d + 1`
    let p_hi = p.p_shr_u128(sr + st + sh_q);
    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1]; // `w - 1` bits (`T_lo = [t_lo[0], t_lo[1..w-1], 1]`)
    let t_hi = &t_small[st..j];
    let t_top = &t_hi[sh_q..w];
    let t_hi_part = &t_lo[1..w - 1]; // `w - 2` bits (`T_lo >> 1 = 2^{w-2} + t_hi_part`)
    let dpool = make_dirty(dirty, &[], &[&[en_sub, out_diff], r_lo, t_lo, t_hi, q_lo, rem]);

    // Test `out_diff ^= all(ctrl) & [2 * rem + (!bit_wire) >= T_lo]` (where `bit_wire == t_hi[s]`).
    // Lightweight zero-`c_bit` form: `rem[w-1]` OR (`!rem[w-1] & rem[w-2] & [[!bit_wire, rem[..w-2]] >= t_lo]`).
    let test_ge_2rem_bit = |e: &mut Emit, ctrl: &[u16], bit_wire: u16| {
        let mut cc = Vec::with_capacity(ctrl.len() + 2);
        cc.extend_from_slice(ctrl);
        cc.push(rem[w - 1]);
        e.mcx_dirty(&cc, out_diff, &dpool);
        e.x(rem[w - 1]);
        e.x(bit_wire);
        cc.push(rem[w - 2]);
        let mut lhs = Vec::with_capacity(w - 1);
        lhs.push(bit_wire);
        lhs.extend_from_slice(&rem[..w - 2]);
        e.mcx_dirty(&cc, out_diff, &dpool);
        e.clt(&cc, &lhs, t_lo, out_diff, &dpool);
        e.x(bit_wire);
        e.x(rem[w - 1]);
    };

    // Zero-`b_top` step update: subtract `(T_lo >> 1) + c0` FIRST (leaving `rem[w - 1] == 0`), rotate left, XOR LSB!
    let step_sub_rem = |e: &mut Emit, q_eff_ctrl: &[u16], bit_wire: u16| {
        e.csub_norm_div(q_eff_ctrl, t_hi_part, rem, &dpool);
        let mut cc_c0 = Vec::with_capacity(q_eff_ctrl.len() + 2);
        cc_c0.extend_from_slice(q_eff_ctrl);
        cc_c0.push(bit_wire);
        cc_c0.push(t_lo[0]);
        e.cdec_dirty(&cc_c0, rem, &dpool);
    };
    let step_xor_t0 = |e: &mut Emit, q_eff_ctrl: &[u16]| {
        let mut cc_t0 = Vec::with_capacity(q_eff_ctrl.len() + 1);
        cc_t0.extend_from_slice(q_eff_ctrl);
        cc_t0.push(t_lo[0]);
        e.mcx_dirty(&cc_t0, rem[0], &dpool);
    };
    let step_s_fwd = |e: &mut Emit, q_eff_ctrl: &[u16], bit_wire: u16| {
        step_sub_rem(e, q_eff_ctrl, bit_wire);
        e.crot_left(&[en_sub], rem, 1, &dpool);
        step_xor_t0(e, q_eff_ctrl);
        e.x(bit_wire);
        e.ccx(en_sub, bit_wire, rem[0]);
        e.x(bit_wire);
    };

    // 1. Load `Q_hi - t_top` into `rem[0..w]` (`0` external `c_bit`!).
    emit_q_hi_into_rem_no_cbit(e, p, en_sub, r_lo, rem, p_hi, dirty, false);
    let sub_t_top = |e: &mut Emit| {
        for (idx, &tb) in t_top.iter().enumerate() {
            e.cdec_dirty(&[en_sub, tb], &rem[idx..w], &dpool);
        }
    };
    sub_t_top(e);

    // 2. Forward `s = d + 1`:
    if !q_msb_val && q_d_val {
        let mut cc = Vec::with_capacity(1 + d);
        cc.push(en_sub);
        cc.extend_from_slice(q_lo);
        e.cge_norm_div(&cc, rem, t_lo, out_diff, &dpool);
        e.csub_norm_div(&[en_sub, out_diff], t_lo, rem, &dpool);
    } else if q_msb_val {
        e.csub_norm_div(&[en_sub], t_lo, rem, &dpool);
    }

    // 3. Forward `s = d`:
    if !q_d_val {
        let mut cc = Vec::with_capacity(1 + d);
        cc.push(en_sub);
        cc.extend_from_slice(q_lo);
        test_ge_2rem_bit(e, &cc, t_hi[d]);
        step_s_fwd(e, &[en_sub, out_diff], t_hi[d]);
    } else {
        e.x(out_diff);
        step_s_fwd(e, &[en_sub, out_diff], t_hi[d]);
        e.x(out_diff);
    }

    // 4. Forward `s = d - 1` down to `0` (`q_eff[s] === q_lo[s] ^ out_diff`!; skip `rem` update on `s == 0`!):
    for s in (0..d).rev() {
        e.x(q_lo[s]);
        let mut cc = Vec::with_capacity(2 + s);
        cc.push(en_sub);
        cc.extend_from_slice(&q_lo[..=s]);
        test_ge_2rem_bit(e, &cc, t_hi[s]);
        e.x(q_lo[s]);

        if s > 0 {
            e.cx(out_diff, q_lo[s]);
            step_s_fwd(e, &[en_sub, q_lo[s]], t_hi[s]);
            e.cx(out_diff, q_lo[s]);
        }
    }

    // 5. Now `out_diff == h_diff`! Increment `q_lo` by `en_sub & out_diff` so `q_lo[s] == q_eff[s]` for `s = 1..d`:
    if d > 1 {
        e.cinc_dirty(&[en_sub, out_diff], q_lo, &dpool);
        for s in 1..d {
            e.reverse(|sub| step_s_fwd(sub, &[en_sub, q_lo[s]], t_hi[s]));
        }
        e.cdec_dirty(&[en_sub, out_diff], q_lo, &dpool);
    }

    // 6. Reverse `s = d` (disjoint `q_eff[d]` cases commute across `step_xor_t0` -> `crot_right` -> `reverse(step_sub_rem)`!):
    e.x(t_hi[d]);
    e.ccx(en_sub, t_hi[d], rem[0]);
    e.x(t_hi[d]);
    if !q_d_val {
        let mut cc = Vec::with_capacity(2 + d);
        cc.push(en_sub);
        cc.push(out_diff);
        cc.extend_from_slice(q_lo);
        step_xor_t0(e, &cc);
        e.crot_right(&[en_sub], rem, 1, &dpool);
        e.reverse(|sub| step_sub_rem(sub, &cc, t_hi[d]));
    } else if q_msb_val {
        step_xor_t0(e, &[en_sub]);
        e.crot_right(&[en_sub], rem, 1, &dpool);
        e.reverse(|sub| step_sub_rem(sub, &[en_sub], t_hi[d]));
    } else {
        // `q_eff[d] == 1 <=> !(out_diff && all_ones(q_lo))` -> `+X` on `&[en_sub]` and `-X` on `&[en_sub, out_diff, q_lo..]` (2 calls instead of `d + 1`!)
        let mut cc_all1 = Vec::with_capacity(2 + d);
        cc_all1.push(en_sub);
        cc_all1.push(out_diff);
        cc_all1.extend_from_slice(q_lo);
        step_xor_t0(e, &[en_sub]);
        step_xor_t0(e, &cc_all1);
        e.crot_right(&[en_sub], rem, 1, &dpool);
        e.reverse(|sub| step_sub_rem(sub, &[en_sub], t_hi[d]));
        step_sub_rem(e, &cc_all1, t_hi[d]);
    }

    // 7. Reverse `s = d + 1`:
    if !q_msb_val && q_d_val {
        let mut cc = Vec::with_capacity(2 + d);
        cc.push(en_sub);
        cc.push(out_diff);
        cc.extend_from_slice(q_lo);
        e.cadd_norm_div(&cc, t_lo, rem, &dpool);
    } else if q_msb_val {
        e.cadd_norm_div(&[en_sub], t_lo, rem, &dpool);
    }

    // 8. Reverse `sub_t_top` + `emit_q_hi_into_rem_no_cbit`:
    e.reverse(sub_t_top);
    emit_q_hi_into_rem_no_cbit(e, p, en_sub, r_lo, rem, p_hi, dirty, true);
}

/// Exact `W1` `compute_T_hat` at level `k` (`k = 126` or `127`) on STRICTLY 3 clean helpers `H = [h0, h1, h2]`!
/// Maps `(t_old, v_k=0, H=0) -> (T_hat_corr, H=0)` with per-`d` `b_ov_d` measured into `ov_bit_base + d`.
fn emit_compute_t_hat_level_3h(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    correct_ov: bool,
    ov_bit_base: u16,
) {
    let m = p.n - k; // 129 (k=127) or 130 (k=126)
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let h2 = p.h_lanes[2];
    let tbl_d0 = qhat_k127_d0_table(p);


    let end=d_cap.min(k-1);
    let bundle=p.n==256 && end>6 && end<=20 && correct_ov;
    let limit=if bundle {6} else {end};
    let bank=[&t_ext[..],&[h1]].concat();
    let pool=&p.p_lanes;
    let divide=|s:&mut Emit| {
        toggle_en_bucket(s,r_reg[m-1],t_big,6,end-1,h0,pool);
        tight_window(s,h0,&bank,t_big,6,end,pool);
        toggle_en_bucket(s,r_reg[m-1],t_big,6,end-1,h0,pool);
    };
    let place=|s:&mut Emit,d:usize| {
        let j=k-d;
        let q=[&t_big[j..k],&[h1,h2]].concat();
        // q[0] belongs in h1, which itself holds a quotient digit.
        s.cswap(&[h0],q[0],h1,pool);
        for i in 1..d+2 {
            s.cswap(&[h0],if i==d {q[0]} else {q[i]},bank[k+1-i],pool);
        }
    };
    for d in 0..limit {
        let j = k - d;
        let w = d + 4;
        let sr = m - w;
        let st = j - w;
        let sh_q = w - 3;
        let p_hi = p.p_shr_u128(sr + st + sh_q);
        let r_lo = &r_reg[sr..m - 1];
        let t_lo = &t_big[st..j - 1];
        let t_hi = &t_small[st..j];

        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, r_reg[m - 1]], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(r_reg[m - 1]);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        toggle_en_d(e);

        if d == 0 {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);
            let mut addr10 = Vec::with_capacity(10);
            addr10.extend_from_slice(r_lo);
            addr10.extend_from_slice(t_lo);
            addr10.extend_from_slice(t_hi);
            let dpool_0 = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, v_k, r_reg[m - 1], t_big[j - 1]], &addr10]);
            gray_qrom_xor_ex(e, h0, &addr10, &[h1, h2], &tbl_d0, v_k, true, &[r_reg[m - 1], t_big[j - 1]], true, &dpool_0);
            e.cx(h0, t_big[j - 1]);
            e.cx(h0, r_reg[m - 1]);
        } else {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);
            tail_quotient(e,p,h0,r_lo,t_lo,t_hi,&[&t_small[j..k],&[v_k,r_reg[m-1]]].concat(),
                          t_big[j-1],&[&t_big[j..k],&[h1,h2]].concat(),&p.p_lanes,p_hi);
            e.cx(h0, t_big[j - 1]);
            e.cx(h0, r_reg[m - 1]);
        }

        // 3. Split `divmod`: consume `q_lo1 = [t_big[j..k], h1]` into `t_ext` (`0` overflow -> frees `h1 -> 0`),
        //    then `cadd_cout(&[h2], &t_big[..j], &t_ext[d + 1..k + 1], h1)` -> `[t_ext, h1 = ov_t] = T_hat_raw`,
        //    then uncompute `h2` (`q_hat[d + 1] == h1 | (!h1 & [t_ext[d+1..k+1] >= T_old])`)!
        let mut q_lo1 = Vec::with_capacity(d + 1);
        q_lo1.extend_from_slice(&t_big[j..k]);
        q_lo1.push(h1);
        let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h2, p.sig_lane], &t_ext, t_big, &q_lo1]);
        e.reverse(|sub| {
            sub.divmod_with_leading_one(h0, &t_ext, &t_big[..j], &q_lo1, None, &dpool_dm);
        });
        let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, p.sig_lane], &t_ext, &t_big[..j]]);
        e.cadd_cout(&[h2], &t_big[..j], &t_ext[d + 1..k + 1], h1, &dpool_add);
        e.cx(h1, h2);
        e.x(h1);
        e.cge_norm_div(&[h0, h1], &t_ext[d + 1..k + 1], &t_big[..j - 1], h2, &dpool_add);
        e.x(h1);

        // 4. Optional `correct_ov` + per-`d` `Hmr(h1 -> b_ov_d)` (clears `h1 -> 0` before `d + 1`!):
        if correct_ov {
            e.csub_asym(&[h1], &t_big[..j], &t_ext, h2, &dpool_add);
        }
        e.hmr(h1, ov_bit_base + d as u16);

        toggle_en_d(e);
    }
    if bundle {
        for d in 6..end {
            let j = k - d;
            let w = d + 4;
            let sr = m - w;
            let st = j - w;
            let sh_q = w - 3;
            let p_hi = p.p_shr_u128(sr + st + sh_q);
            let r_lo = &r_reg[sr..m - 1];
            let t_lo = &t_big[st..j - 1];
            let t_hi = &t_small[st..j];

            let toggle_en_d = |e: &mut Emit| {
                let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, r_reg[m - 1]], t_big]);
                e.xs(&t_big[j..k]);
                let mut cc = Vec::with_capacity(d + 2);
                cc.push(r_reg[m - 1]);
                cc.push(t_big[j - 1]);
                cc.extend_from_slice(&t_big[j..k]);
                e.mcx_dirty(&cc, h0, &dpool_e);
                e.xs(&t_big[j..k]);
            };
            toggle_en_d(e);
            e.cx(h0,r_reg[m-1]);
            e.cx(h0,t_big[j-1]);
            tail_quotient(e,p,h0,r_lo,t_lo,t_hi,&[&t_small[j..k],&[v_k,r_reg[m-1]]].concat(),
                          t_big[j-1],&[&t_big[j..k],&[h1,h2]].concat(),pool,p_hi);
            e.cx(h0,t_big[j-1]);
            place(e,d);
            e.cx(h0,r_reg[m-1]);
            toggle_en_d(e);
        }
        e.reverse(divide);
        csub_asym_dirty_mc(e,&[h1],t_big,&t_ext,pool);
        if k==125 && p.width==623 { e.hmr(h1,ov_bit_base+6); return; }
        e.cswap(&[],h0,h1,pool);
        for d in 6..end {
            let j=k-d;
            e.xs(&t_big[j..]);
            e.mcx_dirty(&[&[h0][..],&t_big[j-1..]].concat(),h1,pool);
            e.xs(&t_big[j..]);
            e.cx(h1,h0);
            e.hmr(h1,ov_bit_base + d as u16);
        }
    }
}

fn emit_compute_t_hat_k127_3h(e: &mut Emit, p: &WalkParams, d_cap: usize, correct_ov: bool) {
    emit_compute_t_hat_level_3h(e, p, 127, d_cap, correct_ov, SYM128_K127_OV_BIT_BASE_625);
}

/// Exact `W2` reverse of `emit_compute_t_hat_level_3h` starting from `[t_ext, h1 = ov_t] = T_hat_raw`, `h0 = h2 = 0`!
fn emit_uncompute_t_hat_level_3h(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    ov_bit_base: u16,
    mutant_drop_ov_repay: bool,
) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let h2 = p.h_lanes[2];
    let tbl_d0 = qhat_k127_d0_table(p);


    let end=d_cap.min(k-1);
    let bundle=p.n==256 && end>6 && end<=20;
    let limit=if bundle {6} else {end};
    let bank=[&t_ext[..],&[h1]].concat();
    let pool=&p.p_lanes;
    let divide=|s:&mut Emit| {
        toggle_en_bucket(s,r_reg[m-1],t_big,6,end-1,h0,pool);
        tight_window(s,h0,&bank,t_big,6,end,pool);
        toggle_en_bucket(s,r_reg[m-1],t_big,6,end-1,h0,pool);
    };
    let place=|s:&mut Emit,d:usize| {
        let j=k-d;
        let q=[&t_big[j..k],&[h1,h2]].concat();
        // q[0] belongs in h1, which itself holds a quotient digit.
        s.cswap(&[h0],q[0],h1,pool);
        for i in 1..d+2 {
            s.cswap(&[h0],if i==d {q[0]} else {q[i]},bank[k+1-i],pool);
        }
    };
    if bundle {
        for d in (6..end).rev() {
            let j = k - d;
            let toggle_en_d = |e: &mut Emit| {
                let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1]], t_big]);
                e.xs(&t_big[j..k]);
                let mut cc = Vec::with_capacity(d + 2);
                cc.push(r_reg[m - 1]);
                cc.push(t_big[j - 1]);
                cc.extend_from_slice(&t_big[j..k]);
                e.mcx_dirty(&cc, h0, &dpool_e);
                e.xs(&t_big[j..k]);
            };
            toggle_en_d(e);
            // 1. Repay & clear `b_ov_d` (`h2 = h0 & h1 = en_d & ov_t`):
            let grouped=k==125 && p.width==623;
            let b_ov_d=ov_bit_base+if grouped {6} else {d as u16};
            if !mutant_drop_ov_repay {
                e.ccx(h0, h1, h2);
                e.z_c(h2, b_ov_d);
                if !grouped || d==6 { e.bstore0(b_ov_d); }
                e.ccx(h0, h1, h2);
            } else {
                if !grouped || d==6 { e.bstore0(b_ov_d); }
            }

            toggle_en_d(e);
        }
        divide(e);
        for d in (6..end).rev() {
            let j = k - d;
            let w = d + 4;
            let sr = m - w;
            let st = j - w;
            let sh_q = w - 3;
            let p_hi = p.p_shr_u128(sr + st + sh_q);
            let r_lo = &r_reg[sr..m - 1];
            let t_lo = &t_big[st..j - 1];
            let t_hi = &t_small[st..j];

            let toggle_en_d = |e: &mut Emit| {
                let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1]], t_big]);
                e.xs(&t_big[j..k]);
                let mut cc = Vec::with_capacity(d + 2);
                cc.push(r_reg[m - 1]);
                cc.push(t_big[j - 1]);
                cc.extend_from_slice(&t_big[j..k]);
                e.mcx_dirty(&cc, h0, &dpool_e);
                e.xs(&t_big[j..k]);
            };
            toggle_en_d(e);
            e.reverse(|e| {
            e.cx(h0,r_reg[m-1]);
            e.cx(h0,t_big[j-1]);
            tail_quotient(e,p,h0,r_lo,t_lo,t_hi,&[&t_small[j..k],&[v_k,r_reg[m-1]]].concat(),
                          t_big[j-1],&[&t_big[j..k],&[h1,h2]].concat(),pool,p_hi);
            e.cx(h0,t_big[j-1]);
            place(e,d);
            e.cx(h0,r_reg[m-1]);
            });
            toggle_en_d(e);
        }
    }
    for d in (0..limit).rev() {
        let j = k - d;
        let w = d + 4;
        let sr = m - w;
        let st = j - w;
        let sh_q = w - 3;
        let p_hi = p.p_shr_u128(sr + st + sh_q);
        let r_lo = &r_reg[sr..m - 1];
        let t_lo = &t_big[st..j - 1];
        let t_hi = &t_small[st..j];

        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1]], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(r_reg[m - 1]);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        toggle_en_d(e);

        // 1. Repay & clear `b_ov_d` (`h2 = h0 & h1 = en_d & ov_t`):
        let b_ov_d = ov_bit_base + d as u16;
        if !mutant_drop_ov_repay {
            e.ccx(h0, h1, h2);
            e.z_c(h2, b_ov_d);
            e.bstore0(b_ov_d);
            e.ccx(h0, h1, h2);
        } else {
            e.bstore0(b_ov_d);
        }

        // 2. Recompute `h2 = en_d & q_hat[d + 1]` and reverse `cadd_cout` -> clears `h1` (`ov_t -> 0`) when `h0 == 1`,
        //    leaving `h1` (`ov_t` for another `d*`) untouched when `h0 == 0`!
        let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, p.sig_lane], &t_ext, &t_big[..j]]);
        e.ccx(h0, h1, h2);
        e.x(h1);
        e.cge_norm_div(&[h0, h1], &t_ext[d + 1..k + 1], &t_big[..j - 1], h2, &dpool_add);
        e.x(h1);
        e.reverse(|sub| {
            sub.cadd_cout(&[h2], &t_big[..j], &t_ext[d + 1..k + 1], h1, &dpool_add);
        });

        // 3. Extract `q_lo1 = [t_big[j..k], h1]` from `t_ext` (`100%` identity when `h0 == 0`, even if `h1 == 1`!):
        let mut q_lo1 = Vec::with_capacity(d + 1);
        q_lo1.extend_from_slice(&t_big[j..k]);
        q_lo1.push(h1);
        let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h2, p.sig_lane], &t_ext, t_big, &q_lo1]);
        e.divmod_with_leading_one(h0, &t_ext, &t_big[..j], &q_lo1, None, &dpool_dm);

        // 4. Reverse `Step 2`:
        if d == 0 {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);
            let mut addr10 = Vec::with_capacity(10);
            addr10.extend_from_slice(r_lo);
            addr10.extend_from_slice(t_lo);
            addr10.extend_from_slice(t_hi);
            let dpool_0 = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, v_k, r_reg[m - 1], t_big[j - 1]], &addr10]);
            gray_qrom_xor_ex(e, h0, &addr10, &[h1, h2], &tbl_d0, v_k, true, &[r_reg[m - 1], t_big[j - 1]], true, &dpool_0);
            e.cx(h0, t_big[j - 1]);
            e.cx(h0, r_reg[m - 1]);
        } else {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);
            e.reverse(|e| {
                tail_quotient(e,p,h0,r_lo,t_lo,t_hi,&[&t_small[j..k],&[v_k,r_reg[m-1]]].concat(),
                          t_big[j-1],&[&t_big[j..k],&[h1,h2]].concat(),&p.p_lanes,p_hi);
            });
            e.cx(h0, t_big[j - 1]);
            e.cx(h0, r_reg[m - 1]);
        }

        toggle_en_d(e);
    }
}

fn emit_uncompute_t_hat_k127_3h(e: &mut Emit, p: &WalkParams, d_cap: usize, mutant_drop_ov_repay: bool) {
    emit_uncompute_t_hat_level_3h(e, p, 127, d_cap, SYM128_K127_OV_BIT_BASE_625, mutant_drop_ov_repay);
}

pub(crate) fn emit_compute_t_hat_k127_3h_pub(e: &mut Emit, p: &WalkParams, d_cap: usize, correct_ov: bool) {
    emit_compute_t_hat_k127_3h(e, p, d_cap, correct_ov);
}

pub(crate) fn emit_uncompute_t_hat_k127_3h_pub(e: &mut Emit, p: &WalkParams, d_cap: usize, mutant_drop_ov_repay: bool) {
    emit_uncompute_t_hat_k127_3h(e, p, d_cap, mutant_drop_ov_repay);
}

/// Generic `W1` level `k` (`k = 126` or `127`) on STRICTLY 3 clean helpers `H = [h0, h1, h2]`!
pub fn emit_w1_level_3h(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    ctz_cap: usize,
    bits4: [u16; 4],
    ov_bit_base: u16,
) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let h2 = p.h_lanes[2];
    let [b_f1, _b_ov_unused, b_sb, b_f2] = bits4;

    // 1. Exact `T_hat` (`w = d + 4`) on 3 helpers -> `t_ext = T_hat_corr`, `H = 0`, `b_ov_d` measured per-`d`!
    emit_compute_t_hat_level_3h(e, p, k, d_cap, true, ov_bit_base);

    // 2. Call 1 (`f1 = h0`): `x_ext = [r_reg, h1]`, `fc = [h2]` -> `OPT_OUTER_CTRL_LOAN` gives `f_eff = 2`!
    let fc_c1 = [h2];
    if p.n==256 && p.c_p==0x1000003d1 && ctz_cap==20 && d_cap<=20 && (125..=127).contains(&k) {
        early_sign(e,p,k,d_cap,b_sb);
        tail_field(e,h0,r_reg,t_big,&t_ext,&p.p_lanes,false,false,Some(h1));
    } else {
    e.cx(r_reg[m - 1], h0);
    let mut x_ext = r_reg.to_vec();
    x_ext.push(h1);
    let dpool_c1 = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_ext, t_big, &t_ext, &fc_c1]);
    case123_replace_ex_cap(e, p, &[h0], &x_ext, t_big, &t_ext, &fc_c1, &dpool_c1, true, None, ctz_cap);

    // 3. Call 2 (`s_bit = h1`): `t_big_ext = [t_big, h2]`, guarded helper `!h0` (`h1 == 1 ==> h0 == 1`) -> `case123_pair_1h`!
    {
        let mut t_big_ext = t_big.to_vec();
        t_big_ext.push(h2);
        let dpool_sb = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], r_reg, &t_big_ext, &t_ext]);
        e.cneg_mod(&[h1], r_reg, &dpool_sb);
        e.difference(h1,&t_ext,&t_big_ext,&dpool_sb);
        e.x(h0);
        case123_pair_1h(e, p, h1, h0, r_reg, &t_ext, &t_big_ext, &dpool_sb, false, ctz_cap, false);
        e.x(h0);
        for j in 0..k + 1 {
            e.cswap(&[h1], t_big_ext[j], t_ext[j], &dpool_sb);
        }
        e.csub_mod(&[h1], &t_ext, &t_big_ext, &dpool_sb);
    }
    e.hmr(h1, b_sb);
    }

    // 4. Swap `(T_old, t_small)` under `h0`, flip `sig`:
    let dpool_sw = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, p.sig_lane], t_big, &t_small]);
    for j in 0..k {
        e.cswap(&[h0], t_big[j], t_small[j], &dpool_sw);
    }
    e.cx(h0, p.sig_lane);

    // 5. `fire2 = h0 & r_reg[m - 1]` into `h1`, `Hmr(h0, b_f1)` FIRST (frees `h0` for `t2_ext[k]`, `fc = [h2]` -> `f_eff = 2`!):
    e.ccx(h0, r_reg[m - 1], h1);
    e.hmr(h0, b_f1);

    let t_new = &p.v_lanes[..k + 1];
    let mut t2_ext = t_small.clone();
    t2_ext.push(h0);
    let fc_f2 = [h2];
    let dpool_f2 = make_dirty(&p.p_lanes, &[], &[&[h1, p.sig_lane], r_reg, t_new, &t2_ext, &fc_f2]);
    e.cadd_mod(&[h1], t_new, &t2_ext, &dpool_f2);
    case123_replace_ex_cap(e, p, &[h1], r_reg, t_new, &t2_ext, &fc_f2, &dpool_f2, false, None, ctz_cap);
    for j in 0..k + 1 {
        e.cswap(&[h1], t_new[j], t2_ext[j], &dpool_f2);
    }
    e.cswap(&[h1], h0, r_reg[m - 1], &dpool_f2);
    e.cx(h1, p.sig_lane);
    e.hmr(h1, b_f2);
}

pub fn emit_w1_k127_3h(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize) {
    emit_w1_level_3h(e, p, 127, d_cap, ctz_cap, SYM128_K127_BITS, SYM128_K127_OV_BIT_BASE_625);
}

/// Generic `W2` level `k` (`k = 126` or `127`) on STRICTLY 3 clean helpers `H = [h0, h1, h2]`!
pub fn emit_w2_level_3h_ex(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d_cap: usize,
    ctz_cap: usize,
    bits4: [u16; 4],
    ov_bit_base: u16,
    mutant_drop_ov_repay: bool,
) {
    let m = p.n - k;
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_new = &p.v_lanes[..k + 1];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let h2 = p.h_lanes[2];
    let [b_f1, _b_ov_unused, b_sb, b_f2] = bits4;

    if p.n==256 && ctz_cap==20 && OPT_STEP_AB_HMR.load(Ordering::Relaxed) {
        tail_trial(e,p,k,h2,h0,h1,None,b_f2);
    } else {
        // STEP A + STEP B (`OPT_STEP_AB_HMR`, `h_cand = h0, h_rm = h1, h_f2 = h2`):
        {
            let h_cand = h0;
            let h_rm = h1;
            let h_f2 = h2;
            let dpool_cf = make_dirty(&p.p_lanes, &[], &[&[h_cand, r_reg[m - 1], p.sig_lane], t_new, &t_small]);
            e.cx(r_reg[m - 1], h_cand);
            e.x(r_reg[m - 1]);
            e.clt(&[t_new[k], r_reg[m - 1], t_small[k - 1]], &t_new[1..k], &t_small[..k - 1], h_cand, &dpool_cf);
            e.x(r_reg[m - 1]);
            e.hmr(r_reg[m - 1], p.scratch_bit);

            let mut x_ext = r_reg.to_vec();
            x_ext.push(h_rm);
            let dpool_a = make_dirty(&p.p_lanes, &[], &[&[h_f2, h_cand, p.sig_lane], &x_ext, t_new, &t_small]);
            // Step A fwd: `fc = [h_f2]` globally clean -> `OPT_OUTER_CTRL_LOAN` gives `f_eff = 2`!
            e.difference(h_cand,&t_new[..k],&t_small,&dpool_a);
            case123_replace_ex_cap_ex(e, p, &[h_cand], &x_ext, t_new, &t_small, &[h_f2], &dpool_a, false, Some(NONE), ctz_cap, false);

            e.x(h_rm);
            e.ccx(h_cand, h_rm, h_f2);
            e.x(h_rm);
            e.cx(h_f2, h_cand);
            e.cx(h_rm, h_cand);
            let dpool_sub = make_dirty(&p.p_lanes, &[], &[&[h_f2, h_cand, p.sig_lane], t_new, &t_small]);
            e.csub_asym(&[h_f2], &t_small, t_new, h_cand, &dpool_sub);
            e.ccx(h_f2, t_new[k], h_cand);
            e.z_c(h_cand, p.scratch_bit);
            e.bstore0(p.scratch_bit);
            e.ccx(h_f2, t_new[k], h_cand);
            e.z_c(h_f2, b_f2);
            e.bstore0(b_f2);

            e.cx(h_f2, p.sig_lane);
            e.cx(h_f2,h_cand);
            e.cx(h_rm,h_cand);
            e.cx(h_cand,h_f2);
            e.cx(h_rm,h_f2);
            finish_candidate(e,p,h_cand,h_rm,r_reg,t_new,&t_small,&[h_f2],ctz_cap);
        }
        // Now `h0 = h1 = h2 = 0` CLEAN!

        // STEP C: Call 4 (`fc = [h2]`, `f_eff = 2`) + `toggle_try1` trick -> Call 5 (`fc = [h0]`, `f_eff = 2`)!
        let toggle_try1 = |e: &mut Emit| {
            e.x(t_new[k]);
            e.x(t_new[k - 1]);
            e.ccx(t_new[k], t_new[k - 1], h0);
            e.x(t_new[k - 1]);
            e.x(t_new[k]);
            e.x(h0);
        };
        toggle_try1(e);
        let mut x_c4 = r_reg.to_vec();
        x_c4.push(h1);
        let fc_c4 = [h2];
        let dpool_c4 = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_c4, t_new, &t_small, &fc_c4]);
        case123_replace_ex_cap(e, p, &[h0], &x_c4, t_new, &t_small, &fc_c4, &dpool_c4, false, None, ctz_cap);

        // Temporarily uncompute `h0 = try1` (6 gates; `t_new` is untouched!) so `h0` is globally clean `0` for Call 5!
        toggle_try1(e);
        e.cx(h1, h2);
        let mut x_c5 = r_reg.to_vec();
        x_c5.push(h2);
        let fc_c5 = [h0];
        let dpool_c5 = make_dirty(&p.p_lanes, &[], &[&[h1, p.sig_lane], &x_c5, t_new, &t_small, &fc_c5]);
        case123_replace_ex_cap(e, p, &[h1], &x_c5, &t_small, t_new, &fc_c5, &dpool_c5, false, None, ctz_cap);
        toggle_try1(e);
        e.cx(h0, h1);
        e.cx(r_reg[m - 1], h1);
        toggle_try1(e);

    }
    let f1 = r_reg[m - 1];
    e.z_c(f1, b_f1);
    e.bstore0(b_f1);
    e.cx(f1, p.sig_lane);
    let dpool_sw = make_dirty(&p.p_lanes, &[], &[&[f1, h0, h1, h2, p.sig_lane], t_big, &t_small]);
    for j in 0..k {
        e.cswap(&[f1], t_big[j], t_small[j], &dpool_sw);
    }

    // STEP D: Compute `h_diff = h2 = [q_hat == q_1 + 1]` on 3 helpers (ZERO `Hmr`, ZERO `AddMod_1h`, exact `w = d + 4`)!
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let tbl_d0 = qhat_k127_d0_table(p);
    let end=d_cap.min(k-1);
    let bundle=p.n==256 && end>7 && end<=20;
    if bundle { tail_difference(e,h0,h2,r_reg,t_big,&t_ext,end,&p.p_lanes); }
    for d in 0..if bundle {7} else {end} {
        let j = k - d;
        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, f1, h2], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(f1);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        toggle_en_d(e);

        // Extract `q_1[d + 1]` into `h1`:
        let dpool_dm_top = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, p.sig_lane], &t_ext, t_big]);
        e.cge_norm_div(&[h0], &t_ext[d + 1..k + 1], &t_big[..j - 1], h1, &dpool_dm_top);
        e.csub_norm_div(&[h0, h1], &t_big[..j - 1], &t_ext[d + 1..k + 1], &dpool_dm_top);

        // Extract `q_1[d]` into `v_k` via brief 2-way `q_msb` split, THEN run `divmod_inplace_norm` ONCE on `&[h0]` (2x instead of 4x!)!
        let extract_qd = |e: &mut Emit| {
            e.cx(h1, h0);
            for &(en_m, h_m) in &[(h0, h1), (h1, h0)] {
                e.cge_norm_div(&[en_m], &t_ext[d..k + 1], &t_big[..j - 1], h_m, &dpool_dm_top);
                e.csub_norm_div(&[en_m, h_m], &t_big[..j - 1], &t_ext[d..k + 1], &dpool_dm_top);
                e.cswap(&[en_m], h_m, v_k, &dpool_dm_top);
            }
            e.cx(h1, h0);
        };
        extract_qd(e);
        if d > 0 {
            e.divmod_with_leading_one(h0, &t_ext[..k], &t_big[..j], &t_big[j..k], None, &dpool_dm_top);
        }

        if d>0 && d<=19 {
            let w=d+4;
            let q=[&t_big[j..k],&[v_k,h1]].concat();
            e.cx(h0,t_big[j-1]);
            residue_test(e,h0,h2,&r_reg[m-w..m-1],&t_big[j-w..j-1],
                         &t_small[j-w..j],t_big[j-1],&q,0,&t_small[j..k],&p.p_lanes,
                         p.p_shr_u128(p.n-2*w+1));
            e.cx(h0,t_big[j-1]);
        } else {
            // 2-way `q_msb` split on `(h0, h1)` -> 2-way `q_d` split on `v_k`!
            e.cx(h1, h0);
            for &(q_msb_val, en_m, h_m) in &[(false, h0, h1), (true, h1, h0)] {
                let dpool_eqd = make_dirty(&p.p_lanes, &[], &[&[en_m, h_m, v_k, f1, t_big[j - 1], h2]]);
                for q_d_val in [false, true] {
                    if d == 0 && q_d_val && q_msb_val {
                        continue;
                    }
                    let enter_qd = |e: &mut Emit| {
                        if q_d_val { e.cx(en_m, v_k); }
                        e.ccx(en_m, v_k, h_m);
                        e.ccx(en_m, h_m, f1);
                        e.x(f1);
                        e.mcx_dirty(&[h_m, v_k, f1], en_m, &dpool_eqd);
                        e.x(f1);
                        e.cx(en_m, f1);
                        e.cx(en_m, t_big[j - 1]);
                    };
                    enter_qd(e);
                    if d == 0 {
                        let q1_val = (u64::from(q_msb_val) << 1) | u64::from(q_d_val);
                        let tbl_diff: Vec<u64> = tbl_d0.iter().map(|&qh| u64::from(qh >= q1_val + 1)).collect();
                        let mut addr10 = Vec::with_capacity(10);
                        addr10.extend_from_slice(&r_reg[m - 4..m - 1]);
                        addr10.extend_from_slice(&t_big[k - 4..k - 1]);
                        addr10.extend_from_slice(&t_small[k - 4..k]);
                        let dpool_0 = make_dirty(&p.p_lanes, &[], &[&[en_m, h_m, v_k, f1, t_big[k - 1], h2], &addr10]);
                        gray_qrom_xor_ex(e, en_m, &addr10, &[h2], &tbl_diff, v_k, true, &[h_m, f1, t_big[k - 1]], true, &dpool_0);
                    } else {
                        let mut rem = Vec::with_capacity(d + 4);
                        rem.extend_from_slice(&t_small[j..k]);
                        rem.push(v_k);
                        rem.push(h_m);
                        rem.push(f1);
                        rem.push(t_big[j - 1]);
                        check_q_hat_gt_q1_3h(
                            e, p, k, d, en_m, q_d_val, q_msb_val, r_reg, t_big, &t_small,
                            &t_big[j..k], &rem, h2, &p.p_lanes,
                        );
                    }
                    e.reverse(enter_qd);
                }
            }
            e.cx(h1, h0);
        }
        if d > 0 {
            e.reverse(|sub| {
                sub.divmod_with_leading_one(h0, &t_ext[..k], &t_big[..j], &t_big[j..k], None, &dpool_dm_top);
            });
        }
        e.reverse(extract_qd);

        e.cadd_norm_div(&[h0, h1], &t_big[..j - 1], &t_ext[d + 1..k + 1], &dpool_dm_top);
        e.cge_norm_div(&[h0], &t_ext[d + 1..k + 1], &t_big[..j - 1], h1, &dpool_dm_top);
        toggle_en_d(e);
    }
    // Exit of Step D: `h0 = h1 = 0`, `h2 = h_diff`, `t_ext = T_new`!

    // STEP E: Convert `T_new -> [T_hat_raw, h1 = ov_t]`, compute `s_bit` in `h2`, repay `b_sb`, clear `h2` via `case123`!
    {
        let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, h2, p.sig_lane], t_big, &t_ext]);
        e.cadd_cout_with_mid(&[h2], t_big, &t_ext[..k], h0, &dpool_add, |e| {
            e.ccx(h0, t_ext[k], h1);
            e.cx(h0, t_ext[k]);
        });
    }
    e.cx(h1, h2); // `h2 = s_bit`
    e.z_c(h2, b_sb);
    e.bstore0(b_sb);
    e.hmr(h2, p.scratch_bit); // `h2 = 0` clean!

    // `h0 = f1 & !ov_t`, then 2-gate zero-`Hmr` `ov_t` clearing (`ov_t == 1 ==> f1 == 1` -> `h1 = 0` globally clean!!):
    e.x(h1);
    e.ccx(f1, h1, h0);
    e.x(h1);
    e.cx(f1, h1);
    e.cx(h0, h1);

    if p.n==256 && p.c_p==0x1000003d1 && d_cap<=20 {
        exact_product_sign(e,&[h0],r_reg,t_big,&t_ext,d_cap,h1,h2,&p.p_lanes,Some(p.scratch_bit));
    } else {
        let mut x_e = r_reg.to_vec();
        x_e.push(h2);
        let fc_e = [h1]; // 100% globally clean -> `OPT_OUTER_CTRL_LOAN` gives `f_eff = 2` on BOTH fwd & rev!
        let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_e, t_big, &t_ext, &fc_e]);
        case123_replace_ex_cap(e, p, &[h0], &x_e, t_big, &t_ext, &fc_e, &dpool_e, true, None, ctz_cap);
        e.z_c(h2, p.scratch_bit);
        e.bstore0(p.scratch_bit);
        e.reverse(|sub| {
            case123_replace_ex_cap(sub, p, &[h0], &x_e, t_big, &t_ext, &fc_e, &dpool_e, true, None, ctz_cap);
        });

    }

    // Restore `h1 = ov_t` and clear `h0 -> 0`:
    e.cx(h0, h1);
    e.cx(f1, h1);
    e.x(h1);
    e.ccx(f1, h1, h0);
    e.x(h1);

    // Exit of Step E: `[t_ext, h1 = ov_t] = T_hat_raw`, `h0 = h2 = 0`!
    // Uncompute `T_hat_raw` -> `[t_old, 0]` and repay all per-`d` `b_ov_d` bits:
    emit_uncompute_t_hat_level_3h(e, p, k, d_cap, ov_bit_base, mutant_drop_ov_repay);
}

pub fn emit_w2_k127_3h(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize) {
    emit_w2_k127_3h_ex(e, p, d_cap, ctz_cap, false);
}

pub fn emit_w2_k127_3h_ex(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize, mutant_drop_ov_repay: bool) {
    emit_w2_level_3h_ex(e, p, 127, d_cap, ctz_cap, SYM128_K127_BITS, SYM128_K127_OV_BIT_BASE_625, mutant_drop_ov_repay);
}

// =================================================================================================
// `Q = 625` (`max_q <= 624`) `emit_t_final_sym128_3h` ON STRICTLY 3 CLEAN HELPERS (`H = [499, 500, 501]`)!
//   - Builds on `almond-lab` (`9145f8e0`), 259-wire sectored graded-relay (`Relay2n2Cfg`),
//     and `walkgen::run_clean_spares` + `Step 5` deferred-5a clean spare.
//   - Step 1 (`divmod_loop`): parks `q_top` in `t_out[11]` -> `H = [h0, h1, h2]` all 3 clean for `walkgen`!
//   - Step 2: `walkgen::run_clean_spares` with `aux=t_out[8], clean_spare=t_out[9], clean_op_spare=t_out[10]`.
//   - Step 3: `t_big[0]` (`en_even`) + `r_reg[0]` (`ge`) + `t_out[127]` / `w_lsb[127]` -> 0 extra helpers!
//   - Step 4: 259-wire `Relay2n2Cfg(n=128, sign=Some(h0), fire=t_big[1], back=true)` on EXACT 259 wires!
//   - Step 5: Undo `sh==0` before Step 5b & park `q_top(sh>=1)` in `r_reg[127]` -> all 3 helpers free!
//     `h0 = c_wrap`, `h1 = (sh==0 ? d_reg[127] : c_red)` (127/128-bit single-pass `add_mod_full_3h`!), `h2 = scratch`!
// =================================================================================================

/// Single-`clt` unsigned comparator `tgt ^= all(ctrls) & [d_reg[0..len] >= m_reg[0..m_len]]` (requires `m_reg[0]` NOT in `ctrls`, works for even AND odd `m_reg`!).
#[allow(clippy::too_many_arguments)]
fn cge_any_m_prefix_n(
    e: &mut Emit,
    ctrls: &[u16],
    d_reg: &[u16],
    m_reg: &[u16],
    m_len: usize,
    m_top1: bool,
    tgt: u16,
    dirty: &[u16],
) {
    let len = d_reg.len();
    assert_eq!(len, m_reg.len());
    let lim = if m_top1 { m_len - 1 } else { m_len };
    assert!(lim >= 2);
    let hi_d = &d_reg[m_len..len];
    e.mcx_dirty(ctrls, tgt, dirty);
    e.xs(hi_d);
    let mut cc = Vec::with_capacity(ctrls.len() + hi_d.len() + 1);
    cc.extend_from_slice(ctrls);
    cc.extend_from_slice(hi_d);
    if m_top1 {
        let d_top = d_reg[m_len - 1];
        e.x(d_top);
        cc.push(d_top);
        e.mcx_dirty(&cc, tgt, dirty);
        e.x(d_top);
    }
    e.clt(&cc, &d_reg[..lim], &m_reg[..lim], tgt, dirty);
    e.xs(hi_d);
}

/// Length-generic alias-free unsigned comparator `tgt ^= all(ctrls) & [d_reg[0..len] < m_reg[0..m_len]]`.
#[allow(clippy::too_many_arguments)]
fn clt_odd_m_prefix_n(
    e: &mut Emit,
    ctrls: &[u16],
    d_reg: &[u16],
    m_reg: &[u16],
    m_len: usize,
    m_top1: bool,
    tgt: u16,
    dirty: &[u16],
) {
    let len = d_reg.len();
    assert_eq!(len, m_reg.len());
    let lim = if m_top1 { m_len - 1 } else { m_len };
    assert!(lim >= 2);
    let hi_d = &d_reg[m_len..len];
    e.xs(hi_d);
    let mut cc = Vec::with_capacity(ctrls.len() + hi_d.len() + 2);
    cc.extend_from_slice(ctrls);
    cc.extend_from_slice(hi_d);
    if m_top1 {
        let d_top = d_reg[m_len - 1];
        e.x(d_top);
        cc.push(d_top);
        e.mcx_dirty(&cc, tgt, dirty);
        e.x(d_top);
    }
    let d0 = d_reg[0];
    cc.push(d0);
    e.clt(&cc, &d_reg[1..lim], &m_reg[1..lim], tgt, dirty);
    e.x(d0);
    e.mcx_dirty(&cc, tgt, dirty);
    e.clt(&cc, &m_reg[1..lim], &d_reg[1..lim], tgt, dirty);
    e.x(d0);
    e.xs(hi_d);
}

#[allow(clippy::too_many_arguments)]
fn cge_odd_m_prefix_n(
    e: &mut Emit,
    ctrls: &[u16],
    d_reg: &[u16],
    m_reg: &[u16],
    m_len: usize,
    m_top1: bool,
    tgt: u16,
    dirty: &[u16],
) {
    e.mcx_dirty(ctrls, tgt, dirty);
    clt_odd_m_prefix_n(e, ctrls, d_reg, m_reg, m_len, m_top1, tgt, dirty);
}

/// Zero-`h3` CRT lift for `emit_t_final_sym128_3h`:
/// - `i < e_min`: uses `ge` (`r_reg[0]`, globally clean `0`) as `ov`.
/// - `i >= e_min`: uses `ge` (`r_reg[0]`) for `step_en` and `w_lsb[n - 1]` (`0` when `ge == 1`, guarded!) as `ov`.
#[allow(clippy::too_many_arguments)]
fn emit_crt_lift_2e_3h(
    e: &mut Emit,
    en: u16,
    t_out: &[u16],
    w_lsb: &[u16],
    u_lsb: &[u16],
    e_min: usize,
    e_max: usize,
    e_rem: &[u16],
    ge: u16,
    dpool: &[u16],
) {
    let n = w_lsb.len();
    let l_len = n - e_min;
    let t_odd = &w_lsb[e_min..n];
    emit_mul_neg977_mod2w(e, en, &u_lsb[..e_max], dpool);

    for i in 0..e_max {
        if i < e_min {
            let ov = ge; // globally clean `0` since `ge` is unused for `i < e_min`!
            e.ccx(en, t_out[i], ov);
            e.ccx(en, u_lsb[i], ov);
            e.cadd_cout(&[ov], t_odd, &t_out[i..i + l_len], t_out[i + l_len], dpool);
            e.cx(en, ov);
            e.x(t_out[i + l_len]);
            e.clt(&[en, t_out[i + l_len]], &t_out[i..i + l_len], t_odd, ov, dpool);
            e.x(t_out[i + l_len]);
        } else {
            let nb = e_rem.len();
            let compute_step_en = |e: &mut Emit| {
                let mut cc = Vec::with_capacity(1 + nb);
                for er in (i - e_min + 1)..=(e_max - e_min) {
                    for bit in 0..nb {
                        if (er >> bit) & 1 == 0 {
                            e.x(e_rem[bit]);
                        }
                    }
                    cc.clear();
                    cc.push(en);
                    cc.extend_from_slice(e_rem);
                    e.mcx_dirty(&cc, ge, dpool);
                    for bit in 0..nb {
                        if (er >> bit) & 1 == 0 {
                            e.x(e_rem[bit]);
                        }
                    }
                }
            };
            let ov = w_lsb[n - 1]; // `0` whenever `ge == 1` (`e_rem >= 1`), guarded via `&[ge, ov]`!
            let rem_len = n - i;
            compute_step_en(e);
            e.ccx(ge, t_out[i], ov);
            e.ccx(ge, u_lsb[i], ov);
            if i == e_min {
                // `t_odd[l_len - 1] == w_lsb[n - 1] === 0` when `ge == 1`!
                e.cadd_cout(&[ge, ov], &t_odd[..l_len - 1], &t_out[i..n - 1], t_out[n - 1], dpool);
                e.cx(ge, ov);
                e.x(t_out[n - 1]);
                e.clt(&[ge, t_out[n - 1]], &t_out[i..n - 1], &t_odd[..l_len - 1], ov, dpool);
                e.x(t_out[n - 1]);
            } else {
                e.cadd_mod(&[ge, ov], &t_odd[..rem_len], &t_out[i..n], dpool);
                e.cx(ge, ov);
                e.clt(&[ge], &t_out[i..n], &t_odd[..rem_len], ov, dpool);
            }
            compute_step_en(e);
        }
    }

    e.reverse(|e| emit_mul_neg977_mod2w(e, en, &u_lsb[..e_max], dpool));
}

/// 127/128-bit modular doubling for `emit_t_final_sym128_3h`:
/// - When `m_reg[127] == 0` (`sh >= 1`): doubles `d_lo[0..127]` mod `m_reg[0..127]` (`h1 = c_red` UNTOUCHED!).
/// - When `m_reg[127] == 1` (`sh == 0`): doubles `[d_lo[0..127], h1]` mod `m_reg[0..128]`.
#[allow(clippy::too_many_arguments)]
fn double_mod_1h_3h(
    e: &mut Emit,
    en: u16,
    d_lo: &[u16],
    h1: u16,
    m_reg: &[u16],
    h2: u16,
    sp_opt: Option<u16>,
    dirty: &[u16],
) {
    assert_eq!(d_lo.len(), 127);
    assert_eq!(m_reg.len(), 128);
    let m_top = m_reg[127];
    for &q in d_lo {
        e.cswap(&[en], q, h2, dirty);
    }
    e.cswap(&[en, m_top], h1, h2, dirty);

    e.ccx(en, h2, d_lo[0]);
    e.x(h2);
    if let Some(sp) = sp_opt {
        e.x(m_top);
        e.mcx_dirty(&[en, h2, m_top], sp, dirty);
        e.x(m_top);
        e.mcx_dirty(&[en, h2, m_top, h1], sp, dirty);
        e.clt(&[sp], &m_reg[1..127], &d_lo[1..127], d_lo[0], dirty);
        e.mcx_dirty(&[en, h2, m_top, h1], sp, dirty);
        e.x(m_top);
        e.mcx_dirty(&[en, h2, m_top], sp, dirty);
        e.x(m_top);
    } else {
        e.clt_sel_mtop(&[en, h2], m_top, h1, false, &m_reg[1..127], &d_lo[1..127], d_lo[0], dirty);
    }
    e.x(h2);

    e.ccx(en, d_lo[0], h2);
    e.xs(&m_reg[1..127]);
    if let Some(sp) = sp_opt {
        e.ccx(en, d_lo[0], sp);
        e.cadd_cout_sel2(&[sp], m_top, &m_reg[1..127], &d_lo[1..127], h1, h2, dirty);
        e.ccx(en, d_lo[0], sp);
    } else {
        e.cadd_cout_sel2(&[en, d_lo[0]], m_top, &m_reg[1..127], &d_lo[1..127], h1, h2, dirty);
    }
    e.xs(&m_reg[1..127]);
}

/// 127/128-bit modular increment `d_reg <- (d_reg + 1) mod m_reg` (`h1` untouched when `m_reg[127] == 0`).
fn add_1_mod_1h_3h(e: &mut Emit, ctrls: &[u16], d_lo: &[u16], h1: u16, m_reg: &[u16], h2: u16, dirty: &[u16]) {
    assert_eq!(d_lo.len(), 127);
    assert_eq!(m_reg.len(), 128);
    let m_top = m_reg[127];
    e.cinc_dirty(ctrls, d_lo, dirty);
    let mut cc_top = Vec::with_capacity(ctrls.len() + 2);
    cc_top.extend_from_slice(ctrls);
    cc_top.push(m_top);
    e.zero_test(&cc_top, d_lo, h1, dirty);

    for i in 0..127 {
        e.cx(m_reg[i], d_lo[i]);
    }
    e.x(m_top);
    e.zero_test(&cc_top, d_lo, h2, dirty);
    e.x(m_top);
    cc_top.push(h1);
    e.zero_test(&cc_top, d_lo, h2, dirty);
    cc_top.pop();
    for i in 0..127 {
        e.cx(m_reg[i], d_lo[i]);
    }

    for i in 0..127 {
        e.ccx(h2, m_reg[i], d_lo[i]);
    }
    e.ccx(h2, m_top, h1);

    e.x(m_top);
    e.zero_test(&cc_top, d_lo, h2, dirty);
    e.x(m_top);
    e.x(h1);
    cc_top.push(h1);
    e.zero_test(&cc_top, d_lo, h2, dirty);
    e.x(h1);
}

/// 127/128-bit modular slice addition `d_reg <- (d_reg + (a_slice << a_off)) mod m_reg` (`h1` untouched when `m_reg[127] == 0`).
#[allow(clippy::too_many_arguments)]
fn add_mod_1h_slice_3h(
    e: &mut Emit,
    ctrls: &[u16],
    a_slice: &[u16],
    a_off: usize,
    d_lo: &[u16],
    h1: u16,
    m_reg: &[u16],
    m_len: usize,
    m_top1: bool,
    h2: u16,
    sp_opt: Option<u16>,
    base_pool: &[u16],
) {
    assert_eq!(d_lo.len(), 127);
    assert_eq!(m_reg.len(), 128);
    let a_end = a_off + a_slice.len();
    assert!(a_end < 127);

    if let Some(sp) = sp_opt {
        if ctrls.len() >= 2 {
            let dp_sp = make_dirty(base_pool, &[], &[ctrls, &[h1, h2, sp]]);
            e.mcx_hybrid(ctrls, sp, &[h2], &dp_sp);
            if m_len < 128 {
                e.xs(&m_reg[m_len..128]);
            }
            add_mod_1h_slice_3h(e, &[sp], a_slice, a_off, d_lo, h1, m_reg, m_len, m_top1, h2, None, base_pool);
            if m_len < 128 {
                e.xs(&m_reg[m_len..128]);
            }
            e.mcx_hybrid(ctrls, sp, &[h2], &dp_sp);
            return;
        }
    }

    let dp_add = make_dirty(base_pool, &[], &[ctrls, a_slice, d_lo, &[h1, h2, m_reg[127]]]);
    let dp_m = make_dirty(base_pool, &[], &[ctrls, d_lo, m_reg, &[h1, h2]]);
    let dp_a = make_dirty(base_pool, &[], &[ctrls, a_slice, d_lo, &[h1, h2, m_reg[127]]]);

    if m_len < 128 {
        // `m_reg[127] == 0` guaranteed whenever `ctrls` active -> strictly 127-bit mod `m_reg[..127]`, `h1` NEVER touched!
        e.cadd_asym(ctrls, a_slice, &d_lo[a_off..127], h2, &dp_add);
        cge_any_m_prefix_n(e, ctrls, d_lo, &m_reg[..127], m_len, m_top1, h2, &dp_m);
        let toggle_d_lt_a = |e: &mut Emit| {
            let hi_d = &d_lo[a_end..127];
            e.xs(hi_d);
            let mut cc = Vec::with_capacity(ctrls.len() + hi_d.len());
            cc.extend_from_slice(ctrls);
            cc.extend_from_slice(hi_d);
            e.clt(&cc, &d_lo[a_off..a_end], a_slice, h2, &dp_a);
            e.xs(hi_d);
        };
        toggle_d_lt_a(e);
        if ctrls.len() >= 2 {
            e.xs(&m_reg[m_len..127]);
        }
        e.csub_mod(&[h2], &m_reg[..127], d_lo, &dp_m);
        if ctrls.len() >= 2 {
            e.xs(&m_reg[m_len..127]);
        }
        toggle_d_lt_a(e);
        return;
    }

    // `m_len == 128`: `m_reg[127]` is NOT inverted!
    let m_top = m_reg[127];
    // 1. Add `a_slice << a_off` into `d_lo`, carrying into `h1` ONLY when `m_top == 1`!
    e.cadd_cout_with_mid(ctrls, a_slice, &d_lo[a_off..a_end], h2, &dp_add, |sub| {
        let mut cc_inc = Vec::with_capacity(ctrls.len() + 2);
        cc_inc.extend_from_slice(ctrls);
        cc_inc.push(h2);
        sub.cinc_dirty(&cc_inc, &d_lo[a_end..127], &dp_add);
        cc_inc.push(m_top);
        sub.zero_test(&cc_inc, &d_lo[a_end..127], h1, &dp_add);
    });

    // 2. Wrap flag `h2 = en & ([d >= M] ^ [d < a])` via fused single-carry-chain `clt_sel_mtop`!
    e.mcx_dirty(ctrls, h2, &dp_m);
    e.x(h1);
    let mut cc_mh = Vec::with_capacity(ctrls.len() + 2);
    cc_mh.extend_from_slice(ctrls);
    cc_mh.push(m_top);
    cc_mh.push(h1);
    e.mcx_dirty(&cc_mh, h2, &dp_m);
    e.x(h1);
    e.clt_sel_mtop(ctrls, m_top, h1, false, d_lo, &m_reg[..127], h2, &dp_m);

    let toggle_d_lt_a = |e: &mut Emit| {
        let hi_d = &d_lo[a_end..127];
        e.xs(hi_d);
        let mut cc = Vec::with_capacity(ctrls.len() + hi_d.len());
        cc.extend_from_slice(ctrls);
        cc.extend_from_slice(hi_d);
        e.clt_sel_mtop(&cc, m_top, h1, true, &d_lo[a_off..a_end], a_slice, h2, &dp_a);
        e.xs(hi_d);
    };
    toggle_d_lt_a(e);

    // 3. Conditional wrap subtract of `M` under 1-ctrl `&[h2]` via fused `csub_cout_sel` (`h1` untouched when `m_top == 0`!):
    e.ccx(h2, m_top, h1);
    e.csub_cout_sel(&[h2], m_top, &m_reg[..127], d_lo, h1, &dp_m);

    // 4. Uncompute `h2`:
    toggle_d_lt_a(e);
}

/// 127/128-bit fused `r_hi = r_reg[99..j]` modular addition for `emit_t_final_sym128_3h` (unconditional on `en_odd`: 1-ctrl `&[t_s]` + 1-`clt` `cge_any_m_prefix_n`!).
#[allow(clippy::too_many_arguments)]
fn add_rhi_mod_1h_s_3h(
    e: &mut Emit,
    s: usize,
    t_s: u16,
    r_reg: &[u16],
    d_lo: &[u16],
    h1: u16,
    m_reg: &[u16],
    h2: u16,
    dp_rest: &[u16],
    base_pool: &[u16],
) {
    let n = 128usize;
    let pos_s = 99 + s;
    let m_top = m_reg[127];
    let c_ts: &[u16] = &[t_s];
    let dp_add = make_dirty(base_pool, &[], &[c_ts, &[h1, h2], &r_reg[99..n], d_lo, &m_reg[99..n]]);
    let dp_m = make_dirty(base_pool, &[], &[c_ts, &[h1, h2], d_lo, m_reg]);

    // 1. Plain mod-2^{127}/2^{128} add of `r_reg[99..j]` (`h1` touched ONLY on `m_top == 1`!):
    e.cadd_cout_with_mid(c_ts, &r_reg[99..n], &d_lo[0..29], h2, &dp_add, |sub| {
        let mut cc_inc = Vec::with_capacity(3);
        cc_inc.push(t_s);
        cc_inc.push(h2);
        sub.cinc_dirty(&cc_inc, &d_lo[29..127], &dp_add);
        cc_inc.push(m_top);
        sub.zero_test(&cc_inc, &d_lo[29..127], h1, &dp_add);
    });
    if pos_s >= 100 {
        e.xs(&m_reg[pos_s..n]);
        let mut c_hi = Vec::with_capacity(1 + (n - pos_s));
        c_hi.push(t_s);
        c_hi.extend_from_slice(&m_reg[pos_s..n]);
        e.csub_asym(&c_hi, &r_reg[99..n], d_lo, h2, &dp_add);
        e.xs(&m_reg[pos_s..n]);
    }
    for sh in 1..=(28 - s) {
        let j = n - sh;
        let off = j - 99;
        e.xs(&m_reg[j..n]);
        let mut c_sh = Vec::with_capacity(2 + sh);
        c_sh.push(t_s);
        c_sh.extend_from_slice(&m_reg[j - 1..n]);
        e.csub_asym(&c_sh, &r_reg[j..n], &d_lo[off..127], h2, &dp_add);
        e.xs(&m_reg[j..n]);
    }

    // 2. Exact disjoint wrap flag into `h2` via fused single-carry-chain `clt_sel_mtop`!
    e.cx(t_s, h2);
    e.x(h1);
    e.mcx_dirty(&[t_s, m_top, h1], h2, &dp_m);
    e.x(h1);
    e.clt_sel_mtop(&[t_s], m_top, h1, false, d_lo, &m_reg[..127], h2, &dp_m);

    if pos_s >= 100 {
        e.xs(&m_reg[pos_s..n]);
        let mut c_hi = Vec::with_capacity(1 + (n - pos_s));
        c_hi.push(t_s);
        c_hi.extend_from_slice(&m_reg[pos_s..n]);
        cge_any_m_prefix_n(e, &c_hi, d_lo, &m_reg[..127], pos_s, false, h2, &dp_m);
        e.xs(&m_reg[pos_s..n]);
    }

    let d_z = dp_rest[0];
    let dp_z = make_dirty(base_pool, &[], &[c_ts, &[d_z, h1, h2, m_top], d_lo]);
    let dp_leaf = make_dirty(base_pool, &[], &[c_ts, &[d_z, h1, h2], &d_lo[0..29], &r_reg[99..n], &m_reg[99..n]]);
    let toggle_d_lt_rhi = |e: &mut Emit| {
        let leaf = |e: &mut Emit| {
            for sh in 0..=(28 - s) {
                let j = n - sh;
                let off = j - 99;
                e.xs(&m_reg[j..n]);
                e.xs(&d_lo[off..29]);
                let mut cc = Vec::with_capacity(2 * sh + 2);
                cc.push(d_z);
                cc.extend_from_slice(&m_reg[j - 1..n]);
                cc.extend_from_slice(&d_lo[off..29]);
                e.clt(&cc, &d_lo[0..off], &r_reg[99..j], h2, &dp_leaf);
                e.xs(&d_lo[off..29]);
                e.xs(&m_reg[j..n]);
            }
        };
        let toggle_dz = |e: &mut Emit| {
            let mut cc_z = Vec::with_capacity(3);
            cc_z.push(t_s);
            cc_z.push(m_top);
            e.x(m_top);
            e.zero_test(&cc_z, &d_lo[29..127], d_z, &dp_z);
            e.x(m_top);
            e.x(h1);
            cc_z.push(h1);
            e.zero_test(&cc_z, &d_lo[29..127], d_z, &dp_z);
            e.x(h1);
        };
        leaf(e);
        toggle_dz(e);
        leaf(e);
        toggle_dz(e);
    };
    toggle_d_lt_rhi(e);

    // 3. Conditional wrap subtract of `M` under 1-ctrl `&[h2]` via fused `csub_cout_sel`:
    e.ccx(h2, m_top, h1);
    e.csub_cout_sel(&[h2], m_top, &m_reg[..127], d_lo, h1, &dp_m);

    // 4. Uncompute `h2`:
    toggle_d_lt_rhi(e);
}

/// Complete `Q = 625` (`max_q <= 624`) `emit_t_final_sym128_3h` on STRICTLY 3 clean helpers `H = [499, 500, 501]`!
#[allow(clippy::too_many_arguments)]
pub fn emit_t_final_sym128_3h(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    h3: [u16; 3],
    dpool: &[u16],
    b_t0: u16,
) {
    emit_t_final_sym128_3h_ex(e, r_reg, t_big, t_out, h3, dpool, b_t0, false);
}

#[allow(clippy::too_many_arguments)]
pub fn emit_t_final_sym128_3h_ex(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    h3: [u16; 3],
    dpool: &[u16],
    b_t0: u16,
    mutant_drop_repay: bool,
) {
    let n = 128usize;
    assert_eq!(r_reg.len(), n);
    assert_eq!(t_big.len(), n);
    assert_eq!(t_out.len(), n);
    assert!(dpool.len() >= 237);
    let [h0, h1, h2] = h3;

    // Step 1: `divmod_loop` (`sh = 0..=28`) with `q_top` parked in `t_out[11]` -> all 3 helpers `[h0, h1, h2]` clean at exit!
    let divmod_loop_range = |e: &mut Emit, sh_start: usize, q_top_wire: u16| {
        for sh in sh_start..=28usize {
            let j = n - sh;
            let toggle_en_sh = |e: &mut Emit| {
                e.xs(&t_big[j..n]);
                e.mcx_dirty(&t_big[j - 1..n], h2, dpool);
                e.xs(&t_big[j..n]);
            };
            toggle_en_sh(e);
            let win_top = &r_reg[sh..n];
            e.cx(h2, q_top_wire);
            e.clt(&[h2], win_top, &t_big[..j], q_top_wire, dpool);
            e.csub_mod(&[h2, q_top_wire], &t_big[..j], win_top, dpool);
            for s in (0..sh).rev() {
                let win = &r_reg[s..s + j + 1];
                e.cx(h2, h1);
                e.x(win[j]);
                e.clt(&[h2, win[j]], &win[..j], &t_big[..j], h1, dpool);
                e.x(win[j]);
                e.csub_cout(&[h1], &t_big[..j], &win[..j], win[j], dpool);
                e.cswap(&[h2], h1, t_out[s + j], dpool);
            }
            toggle_en_sh(e);
        }
    };
    divmod_loop_range(e, 0, t_out[11]);

    // Step 2: Prelude + `walkgen::run_clean_spares` (using `t_out[8..=10]`, `q_top` safe in `t_out[11]`!).
    let mut l_vec: Vec<i32> = t_big.iter().map(|&q| q as i32).collect();
    l_vec.push(h1 as i32);
    let mut r_vec: Vec<i32> = r_reg.iter().map(|&q| q as i32).collect();
    r_vec.push(h2 as i32);
    let loan_vec: Vec<i32> = dpool.iter().map(|&q| q as i32).collect();
    let sign_q = t_out[7];
    let fire_fwd = h0;

    {
        let high = r_reg[n - 1];
        e.cx(high, sign_q);
        e.x(high);
        e.clt(&[high], &t_big[1..n], &r_reg[..n - 1], sign_q, dpool);
        e.x(high);
        e.xs(t_big);
        e.cadd_mod(&[sign_q], t_big, r_reg, dpool);
        e.xs(t_big);
        for &q in r_reg {
            e.cx(sign_q, q);
        }
        e.x(h2);
    }
    let wg_cfg = walkgen::Cfg {
        n,
        kind: walkgen::Kind::Inner { real: 6 },
        tags: 7,
        l: l_vec.clone(),
        r: r_vec.clone(),
        loan: loan_vec.clone(),
        ws_tag: vec![
            t_out[0] as i32, t_out[1] as i32, t_out[2] as i32,
            t_out[3] as i32, t_out[4] as i32, t_out[5] as i32, -1,
        ],
        sign: sign_q as i32,
        fire: fire_fwd as i32,
        tst: t_out[6] as i32,
        aux: t_out[8] as i32,
    };
    walkgen::run_clean_spares(
        &wg_cfg,
        Some(t_out[9] as i32),
        Some(t_out[10] as i32),
        &mut |row| match row[0] {
            OP_X => e.x(row[1]),
            OP_CX => e.cx(row[1], row[2]),
            OP_CCX => e.ccx(row[1], row[2], row[3]),
            other => panic!("unexpected walkgen row {}", other),
        },
    )
    .expect("emit_t_final_sym128_3h: walkgen 128");
    e.x(sign_q);

    // Step 3: Exact `t_final = (P * u_signed) mod T_final` into `t_out[0..j]` with ZERO extra helpers!
    let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_vec[j] as u16).collect();
    let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_vec[j] as u16).collect();
    let apply_sign = |e: &mut Emit, sg: u16| {
        e.xs(&w_lsb);
        e.cadd_mod(&[sg], &w_lsb, &u_lsb, dpool);
        e.xs(&w_lsb);
        for &q in &u_lsb {
            e.cx(sg, q);
        }
    };
    let toggle_sign_from_usigned = |e: &mut Emit, sg: u16| {
        let high = u_lsb[n - 1];
        e.cx(high, sg);
        e.x(high);
        e.clt(&[high], &w_lsb[1..n], &u_lsb[..n - 1], sg, dpool);
        e.x(high);
    };
    // 3a: Apply `sign_out` and clear `t_out[7]`; unpark `q_top` from `t_out[11]` into `h0`.
    apply_sign(e, sign_q);
    toggle_sign_from_usigned(e, sign_q);
    e.cswap(&[], t_out[11], h0, dpool);

    // 3b: Flip `t_big[0]` (`1 -> 0` clean!) and park `q_0[0..sh]` into `u_lsb[j..128]`.
    let en_even = t_big[0];
    let ge = r_reg[0];
    e.x(en_even);
    let park_q_hi = |e: &mut Emit| {
        for sh in 1..=28usize {
            let j = n - sh;
            let toggle_en_sh = |e: &mut Emit| {
                e.xs(&w_lsb[j..n]);
                e.mcx_hybrid(&w_lsb[j - 1..n], en_even, &[ge], dpool);
                e.xs(&w_lsb[j..n]);
            };
            toggle_en_sh(e);
            for i in j..n {
                e.cswap(&[en_even], t_out[i], u_lsb[i], dpool);
            }
            toggle_en_sh(e);
        }
    };
    park_q_hi(e);

    // 3c: 4 disjoint `ctz(T_final)` branches (`6..=31` first w/ `t_out[122..127]` clean spares, `2..=5`, `1`, `0` last!):
    {
        e.zero_test_hybrid(&[], &w_lsb[..6], en_even, &t_out[122..128], dpool);
        e.zero_test_hybrid(&[], &w_lsb[..32], en_even, &t_out[122..128], dpool);
        e.ctz_and_norm_right(&[en_even], &w_lsb[6..n], &w_lsb[..5], dpool);
        emit_mul_p_mod_todd_sp(e, en_even, t_out, &w_lsb, &u_lsb, 6, 31, &w_lsb[..5], t_out[127], ge, &t_out[122..127], dpool);
        emit_crt_lift_2e_3h(e, en_even, t_out, &w_lsb, &u_lsb, 6, 31, &w_lsb[..5], ge, dpool);
        e.un_ctz_and_norm_right(&[en_even], &w_lsb[6..n], &w_lsb[..5], dpool);
        e.zero_test(&[], &w_lsb[..6], en_even, dpool);
        e.zero_test(&[], &w_lsb[..32], en_even, dpool);
    }
    {
        let toggle = |e: &mut Emit| {
            e.zero_test(&[], &w_lsb[..2], en_even, dpool);
            e.zero_test(&[], &w_lsb[..6], en_even, dpool);
        };
        toggle(e);
        e.ctz_and_norm_right(&[en_even], &w_lsb[2..n], &w_lsb[..2], dpool);
        emit_mul_p_mod_todd_sp(e, en_even, t_out, &w_lsb, &u_lsb, 2, 5, &w_lsb[..2], t_out[127], ge, &[], dpool);
        emit_crt_lift_2e_3h(e, en_even, t_out, &w_lsb, &u_lsb, 2, 5, &w_lsb[..2], ge, dpool);
        e.un_ctz_and_norm_right(&[en_even], &w_lsb[2..n], &w_lsb[..2], dpool);
        toggle(e);
    }
    {
        let toggle = |e: &mut Emit| {
            e.x(w_lsb[0]);
            e.ccx(w_lsb[0], w_lsb[1], en_even);
            e.x(w_lsb[0]);
        };
        toggle(e);
        emit_mul_p_mod_todd_sp(e, en_even, t_out, &w_lsb, &u_lsb, 1, 1, &[], t_out[127], ge, &[], dpool);
        emit_crt_lift_2e_3h(e, en_even, t_out, &w_lsb, &u_lsb, 1, 1, &[], ge, dpool);
        toggle(e);
    }
    // Branch `e == 0` (`en_even` is globally clean `|0>` -> serves as `ov`!):
    emit_mul_p_mod_todd_sp(e, w_lsb[0], t_out, &w_lsb, &u_lsb, 0, 0, &[], en_even, ge, &[], dpool);

    // 3d: Unpark `q_0[0..sh]` back into `t_out[j..128]`, restore `t_big[0] = 1`.
    park_q_hi(e);
    e.x(en_even);

    // 3e: `+1 Hmr` on `t_out[0]` (`b_t0`), park `q_top` (`h0`) into `t_out[0]` -> `h0 = 0` clean for `sign_out`!
    e.hmr(t_out[0], b_t0);
    e.cswap(&[], h0, t_out[0], dpool);
    toggle_sign_from_usigned(e, h0);
    e.reverse(|sub| apply_sign(sub, h0));
    // Now `u_lsb = u_pos < T_final / 2 < 2^{127}` => `t_big[1] == u_pos[127] === 0` CLEAN!

    // Step 4: 259-wire `Relay2n2Cfg(n = 128, sign = Some(h0), fire = t_big[1], back = true)`!
    let mut l_2n2: Vec<i32> = Vec::with_capacity(n);
    l_2n2.push(t_big[0] as i32);
    for i in 2..n {
        l_2n2.push(t_big[i] as i32);
    }
    l_2n2.push(h1 as i32);
    let rel_cfg = relay::Relay2n2Cfg {
        n,
        l: l_2n2,
        r: r_vec, // `[r_reg[0..128], h2]`, len = 129!
        loan: loan_vec,
        fire: t_big[1] as i32,
        sign: Some(h0 as i32),
        back: true,
        all_gcd: false,
        no_prelude: false,
    };
    relay::emit_2n2_stream(&rel_cfg, |kind, a, b, t| match kind {
        0 => e.x(t),
        1 => e.cx(b, t),
        _ => e.ccx(a, b, t),
    })
    .expect("emit_t_final_sym128_3h: relay_2n2 rev 128");
    // Un-shift `[t_big[1]=0, t_big[2..128]=T[1..127], h1=T[127]]` -> `t_big[0..128] = T_final`, `h1 = 0`!
    for i in 1..127usize {
        e.cx(t_big[i], t_big[i + 1]);
        e.cx(t_big[i + 1], t_big[i]);
        e.cx(t_big[i], t_big[i + 1]);
    }
    e.cx(t_big[127], h1);
    e.cx(h1, t_big[127]);
    e.cx(t_big[127], h1);
    e.cswap(&[], h0, t_out[0], dpool);
    // Now: `t_big = T_final`, `r_reg = r_0`, `t_out[0] = 0`, `h0 = q_top`, `h1 = h2 = 0`!

    // Step 5: Undo `sh == 0` (`t_big[127] == 1`) of `divmod_loop` & park `q_top(sh >= 1)` into `r_reg[127]`!
    // Copy `t_big[127]` into clean `h1` so `ctrls` is strictly disjoint from `t_big` in `cadd_mod` / `clt`!
    e.cx(t_big[127], h1);
    e.cadd_mod(&[h1, h0], t_big, r_reg, dpool);
    e.cx(h1, h0);
    e.clt(&[h1], r_reg, t_big, h0, dpool);
    e.x(h1);
    e.cswap(&[h1], h0, r_reg[127], dpool);
    e.x(h1);
    e.cx(t_big[127], h1);
    // ALL THREE HELPERS `h0 = h1 = h2 = 0` CLEAN FOR EVERY `sh = 0..=28`!

    let en_odd = t_big[0];
    // 5b: `T_final` odd (`en_odd == 1`): 127/128-bit single-pass `AddMod_1h` parity recovery (`h0=c_wrap`, `h1=sh==0?d[127]:c_red`, `h2=scratch`)!
    {
        let d_lo = &dpool[0..127];
        let dp_rest = &dpool[127..];
        let mut base_pool: Vec<u16> = Vec::with_capacity(dp_rest.len() + 99 + 98 + 98);
        base_pool.extend_from_slice(dp_rest);
        base_pool.extend_from_slice(&r_reg[0..99]);
        base_pool.extend_from_slice(&t_out[1..99]);
        base_pool.extend_from_slice(&t_big[1..99]);
        let m_top = t_big[127];

        let toggle_en_sh_odd = |e: &mut Emit, sh: usize, tgt: u16| {
            let j = n - sh;
            e.xs(&t_big[j..n]);
            let mut cc = Vec::with_capacity(sh + 2);
            cc.push(en_odd);
            cc.extend_from_slice(&t_big[j - 1..n]);
            e.mcx_dirty(&cc, tgt, dp_rest);
            e.xs(&t_big[j..n]);
        };

        // 5b.1: Park `d_lo[j..127]` <-> `r_reg[j..127]` for `sh = 2..=28` (both even & odd `M`, `r_reg[127]` holds `q_top` untouched!).
        let park_d_hi = |e: &mut Emit| {
            for sh in 2..=28usize {
                let j = n - sh;
                let toggle_hi = |e: &mut Emit| {
                    e.xs(&t_big[j..n]);
                    e.mcx_hybrid(&t_big[j - 1..n], h2, &[h0, h1], dp_rest);
                    e.xs(&t_big[j..n]);
                };
                toggle_hi(e);
                for i in j..127usize {
                    e.cswap(&[h2], d_lo[i], r_reg[i], dp_rest);
                }
                toggle_hi(e);
            }
        };
        park_d_hi(e);

        // 5b.2: Reduce `d_lo` into `[0, M)` for `sh >= 1` (`m_top == 0`, both even & odd `M`!) with `h1 = c_red` (`h1 === 0` for `sh == 0`!):
        e.x(m_top);
        cge_any_m_prefix_n(e, &[m_top], d_lo, &t_big[..127], 127, false, h1, dp_rest);
        e.csub_mod(&[h1], &t_big[..127], d_lo, dp_rest);
        e.x(m_top);

        // 5b.3: Compute `h0 = c_wrap = en_odd & [D + r_0 >= M]` (Part A: `sh == 0`, Part B: `sh >= 1`):
        let toggle_c_wrap = |e: &mut Emit| {
            // Part A (`sh == 0`, `m_top == 1`, `h1 === 0`): temporarily reduce `r_reg -> r_0` using `h2`!
            // When `en_odd == 1 && m_top == t_big[127] == 1`: `[x >= t_big] <=> x[127] == 1 && [x[..127] >= t_big[..127]]`
            // (strictly disjoint from `en_odd = t_big[0]` and `m_top = t_big[127]`).
            let mut d_reg128 = Vec::with_capacity(128);
            d_reg128.extend_from_slice(d_lo);
            d_reg128.push(h1);
            cge_odd_m_prefix_n(e, &[en_odd, m_top, r_reg[127]], &r_reg[..127], &t_big[..127], 127, false, h2, dp_rest);
            e.csub_mod(&[h2], t_big, r_reg, dp_rest);
            e.cadd_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_rest);
            cge_odd_m_prefix_n(e, &[en_odd, m_top, h1], d_lo, &t_big[..127], 127, false, h0, dp_rest);
            e.clt(&[en_odd, m_top], &d_reg128, r_reg, h0, dp_rest);
            e.csub_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_rest);
            e.cadd_mod(&[h2], t_big, r_reg, dp_rest);
            cge_odd_m_prefix_n(e, &[en_odd, m_top, r_reg[127]], &r_reg[..127], &t_big[..127], 127, false, h2, dp_rest);

            // Part B (`sh >= 1`, `m_top == 0`, `r_reg[0..127] = r_0`, `h1` & `r_reg[127]` untouched!):
            let add_r0_127 = |e: &mut Emit| {
                e.x(m_top);
                e.cadd_asym(&[en_odd, m_top], &r_reg[0..99], d_lo, h2, dp_rest);
                e.cadd_mod(&[en_odd, m_top], &r_reg[99..127], &d_lo[99..127], dp_rest);
                e.x(m_top);
                for sh in 2..=28usize {
                    let j = n - sh;
                    toggle_en_sh_odd(e, sh, h2);
                    e.csub_mod(&[h2], &r_reg[j..127], &d_lo[j..127], dp_rest);
                    toggle_en_sh_odd(e, sh, h2);
                }
            };
            add_r0_127(e);
            e.x(m_top);
            cge_odd_m_prefix_n(e, &[en_odd, m_top], d_lo, &t_big[..127], 127, false, h0, dp_rest);
            e.x(m_top);
            for sh in 1..=28usize {
                let j = n - sh;
                toggle_en_sh_odd(e, sh, h2);
                e.xs(&d_lo[j..127]);
                let mut cc = Vec::with_capacity(sh);
                cc.push(h2);
                cc.extend_from_slice(&d_lo[j..127]);
                e.clt(&cc, &d_lo[..j], &r_reg[..j], h0, dp_rest);
                e.xs(&d_lo[j..127]);
                toggle_en_sh_odd(e, sh, h2);
            }
            e.reverse(add_r0_127);
        };
        toggle_c_wrap(e);

        // 5b.4: Single-pass 127/128-bit `add_mod_full_3h` (`t_out[0]` clean spare on fwd!):
        let add_mod_full_3h = |e: &mut Emit, sp_opt: Option<u16>| {
            let dp_1 = make_dirty(&base_pool, &[], &[&[h1, h2, m_top], d_lo, t_big]);
            for _ in 0..256 {
                e.reverse(|sub| double_mod_1h_3h(sub, en_odd, d_lo, h1, t_big, h2, sp_opt, dp_rest));
            }
            add_1_mod_1h_3h(e, &[], d_lo, h1, t_big, h2, &dp_1);
            for p_idx in (0..256usize).rev() {
                double_mod_1h_3h(e, en_odd, d_lo, h1, t_big, h2, sp_opt, dp_rest);
                if p_idx == 32 || p_idx == 10 || p_idx == 4 || p_idx == 0 {
                    e.reverse(|sub| add_1_mod_1h_3h(sub, &[], d_lo, h1, t_big, h2, &dp_1));
                } else if p_idx == 6 {
                    add_1_mod_1h_3h(e, &[], d_lo, h1, t_big, h2, &dp_1);
                }

                if (198..=226).contains(&p_idx) {
                    let s = p_idx - 198;
                    let pos_s = 99 + s;
                    e.reverse(|sub| {
                        add_rhi_mod_1h_s_3h(sub, s, t_out[pos_s], r_reg, d_lo, h1, t_big, h2, dp_rest, &base_pool);
                    });
                }

                if (100..=128).contains(&p_idx) {
                    let s = p_idx - 100;
                    let pos_s = 99 + s;
                    let c_rs = [r_reg[pos_s]];
                    e.reverse(|sub| {
                        add_mod_1h_slice_3h(sub, &c_rs, &t_out[1..99], 0, d_lo, h1, t_big, n, false, h2, sp_opt, &base_pool);
                    });
                    if pos_s >= 100 {
                        e.xs(&t_big[pos_s..n]);
                        let mut c_hi = Vec::with_capacity(1 + (n - pos_s));
                        c_hi.push(r_reg[pos_s]);
                        c_hi.extend_from_slice(&t_big[pos_s..n]);
                        add_mod_1h_slice_3h(e, &c_hi, &t_out[1..99], 0, d_lo, h1, t_big, pos_s, false, h2, sp_opt, &base_pool);
                        e.xs(&t_big[pos_s..n]);
                    }
                }

                if (1..=127).contains(&p_idx) {
                    let c_tp = [t_out[p_idx]];
                    e.reverse(|sub| {
                        add_mod_1h_slice_3h(sub, &c_tp, &r_reg[0..99], 0, d_lo, h1, t_big, n, false, h2, sp_opt, &base_pool);
                    });
                    if p_idx >= 100 {
                        e.xs(&t_big[p_idx..n]);
                        let mut c_hi = Vec::with_capacity(1 + (n - p_idx));
                        c_hi.push(t_out[p_idx]);
                        c_hi.extend_from_slice(&t_big[p_idx..n]);
                        add_mod_1h_slice_3h(e, &c_hi, &r_reg[0..99], 0, d_lo, h1, t_big, p_idx, false, h2, sp_opt, &base_pool);
                        e.xs(&t_big[p_idx..n]);
                    }
                }
            }
        };

        // 5b.5: Exact `ctz(r_0)` / `ctz(M ^ r_0)` parity XOR into `t_out[0]`, temporarily reducing `r_reg -> r_0` on `sh == 0` via `h2`!
        let mut dp_ctz: Vec<u16> = Vec::with_capacity(dp_rest.len() + n - 1);
        dp_ctz.extend_from_slice(dp_rest);
        dp_ctz.extend_from_slice(&t_out[1..n]);
        let xor_ctz_parity_3h = |e: &mut Emit| {
            cge_odd_m_prefix_n(e, &[en_odd, m_top, r_reg[127]], &r_reg[..127], &t_big[..127], 127, false, h2, dp_rest);
            e.csub_mod(&[h2], t_big, r_reg, dp_rest);

            // Case `h0 == 0`: `k = ctz(r_0)`
            e.x(h0);
            for k in 0..127usize {
                e.xs(&r_reg[..k]);
                let mut cc = Vec::with_capacity(k + 4);
                cc.push(en_odd);
                cc.push(h0);
                cc.push(d_lo[k]);
                cc.extend_from_slice(&r_reg[..=k]);
                e.mcx_dirty(&cc, t_out[0], &dp_ctz);
                e.xs(&r_reg[..k]);
            }
            // `k = 127` only reachable when `m_top == 1` (`sh == 0`, `d[127] = h1`):
            {
                e.xs(&r_reg[..127]);
                let mut cc = Vec::with_capacity(132);
                cc.push(en_odd);
                cc.push(m_top);
                cc.push(h0);
                cc.push(h1);
                cc.extend_from_slice(&r_reg[..128]);
                e.mcx_dirty(&cc, t_out[0], &dp_ctz);
                e.xs(&r_reg[..127]);
            }
            e.x(h0);

            // Case `h0 == 1`: `k' = ctz(M ^ r_0)` (`t_big[127] == 0` when `sh >= 1`, so `r_reg[127]` untouched!)
            for m_i in 0..n {
                e.cx(t_big[m_i], r_reg[m_i]);
            }
            for k in 0..127usize {
                e.xs(&r_reg[..k]);
                let mut cc = Vec::with_capacity(k + 4);
                cc.push(en_odd);
                cc.push(h0);
                cc.push(d_lo[k]);
                cc.extend_from_slice(&r_reg[..=k]);
                e.mcx_dirty(&cc, t_out[0], &dp_ctz);
                e.xs(&r_reg[..k]);
            }
            {
                e.xs(&r_reg[..127]);
                let mut cc = Vec::with_capacity(132);
                cc.push(en_odd);
                cc.push(m_top);
                cc.push(h0);
                cc.push(h1);
                cc.extend_from_slice(&r_reg[..128]);
                e.mcx_dirty(&cc, t_out[0], &dp_ctz);
                e.xs(&r_reg[..127]);
            }
            for m_i in 0..n {
                e.cx(t_big[m_i], r_reg[m_i]);
            }

            e.cadd_mod(&[h2], t_big, r_reg, dp_rest);
            cge_odd_m_prefix_n(e, &[en_odd, m_top, r_reg[127]], &r_reg[..127], &t_big[..127], 127, false, h2, dp_rest);
        };

        add_mod_full_3h(e, Some(t_out[0]));
        xor_ctz_parity_3h(e);
        e.reverse(|sub| add_mod_full_3h(sub, None));
        xor_ctz_parity_3h(e);

        // 5b.7: Uncompute `h0` (`c_wrap`), restore `d_lo` (`h1`), and unpark `d_lo[j..127]` <-> `r_reg[j..127]`:
        toggle_c_wrap(e);
        e.x(m_top);
        e.cadd_mod(&[h1], &t_big[..127], d_lo, dp_rest);
        cge_any_m_prefix_n(e, &[m_top], d_lo, &t_big[..127], 127, false, h1, dp_rest);
        e.x(m_top);
        park_d_hi(e);
    }

    // 5a (deferred): `T_final` even (`t_big[0] == 0`) => `t_final[0] == 1`!
    e.x(en_odd);
    e.cx(en_odd, t_out[0]);
    e.x(en_odd);

    // 5c: Repay `b_t0` phase and clear `b_t0` via `BitStore0`!
    if !mutant_drop_repay {
        e.z_c(t_out[0], b_t0);
    }
    e.bstore0(b_t0);

    // Step 6: Unpark `q_top(sh >= 1)` from `r_reg[127]` -> `h0` and reverse `divmod_loop` for `sh = 1..=28`!
    e.x(t_big[127]);
    e.cswap(&[t_big[127]], h0, r_reg[127], dpool);
    e.x(t_big[127]);
    e.reverse(|sub| divmod_loop_range(sub, 1, h0));
}

/// Complete `Q = 625` (`max_q <= 624`) `Sym-(128, 128)` `W1` walk (`k = 0..=127` + 128-bit `t_final` Hmr erasure)!
pub fn emit_w1_sym128_walk_625(e: &mut Emit, cfg: WalkConfig) {
    let p_body = sym128_body_params_625();
    let p_k126 = sym128_k126_params_625();
    let p_k127 = sym128_k127_params_625();
    emit_w1_level_0(e, &p_body);
    for k in 1..p_body.v_lim {
        if k >= 2 && k <= cfg.k_fast_w1 {
            emit_w1_level_fast(e, &p_body, k, cfg);
        } else {
            emit_w1_level_exact(e, &p_body, k, cfg);
        }
    }
    emit_w1_level_4h(
        e,
        &p_k126,
        126,
        cfg.d_cap_c_for(&p_body, 126),
        cfg.ctz_for(&p_body, 126),
        SYM128_K126_BITS_625,
    );
    emit_w1_k127_3h(
        e,
        &p_k127,
        cfg.d_cap_c_for(&p_body, 127),
        cfg.ctz_for(&p_body, 127),
    );
    // Erase 128-bit `t_final` into `62552..=62679` (disjoint from `p_body.bit_base = 62554 -> b_fire1(1..=125) = 62680..=63179`!):
    let t_fin = p_k127.t_reg(128);
    for j in 0..128usize {
        e.hmr(t_fin[j], 62552 + j as u16);
    }
}

/// Complete `Q = 625` (`max_q <= 624`) `Sym-(128, 128)` `W2` body (`t_final` repayment + `k = 127..=0`)!
pub fn emit_w2_sym128_walk_body_625(e: &mut Emit, cfg: WalkConfig) {
    let p_body = sym128_body_params_625();
    let p_k126 = sym128_k126_params_625();
    let p_k127 = sym128_k127_params_625();
    let t_fin = p_k127.t_reg(128);
    for j in 0..128usize {
        e.z_c(t_fin[j], 62552 + j as u16);
        e.bstore0(62552 + j as u16);
    }
    emit_w2_k127_3h(
        e,
        &p_k127,
        cfg.d_cap_c_for(&p_body, 127),
        cfg.ctz_for(&p_body, 127),
    );
    emit_w2_level_4h(
        e,
        &p_k126,
        126,
        cfg.d_cap_c_for(&p_body, 126),
        cfg.ctz_for(&p_body, 126),
        SYM128_K126_BITS_625,
    );
    for k in (1..p_body.v_lim).rev() {
        if k >= 2 && k <= cfg.k_fast_w2 {
            emit_w2_level_fast(e, &p_body, k, cfg);
        } else {
            emit_w2_level_exact(e, &p_body, k, cfg);
        }
    }
    emit_w2_level_0(e, &p_body);
}


/// Complete `Q = 625` (`max_q <= 624`) `W2`/`W4` core (`emit_t_final_sym128_3h` + `emit_w2_sym128_walk_body_625`)!
pub fn emit_w2_sym128_full_core_625(e: &mut Emit, cfg: WalkConfig) {
    let p127 = sym128_k127_params_625();
    let t_fin = p127.t_reg(128);
    emit_t_final_sym128_3h(
        e,
        &p127.r_lanes[..128],
        &p127.v_lanes,
        &t_fin,
        H3_LANES_625,
        &p127.p_lanes,
        SYM128_TFINAL_T0_BIT,
    );
    emit_w2_sym128_walk_body_625(e, cfg);
}

/// `Q = 625` (`max_q = 624`) body parameters for `k = 0..=125`: 5 clean helpers `[499, 500, 501, V[126]=624, V[127]=502]`.
/// Uses `bit_base = 62554` so `b_fire1(1..=125)` occupies `62680..=63179`, strictly disjoint from `b_t_final(0..128) = 62552..=62679`
/// and `SYM128_K126_BITS_625 = 63180..=63183`.
pub fn sym128_body_params_625() -> WalkParams {
    let p127 = sym128_k127_params_625();
    let v126 = p127.v_lanes[126];
    let v127 = p127.v_lanes[127];
    let p = WalkParams {
        n: 256,
        r_lim: 130,
        v_lim: 126,
        c_p: p127.c_p,
        c_naf: p127.c_naf,
        cm1_naf: p127.cm1_naf,
        p_naf: p127.p_naf,
        r_lanes: p127.r_lanes,
        p_lanes: p127.p_lanes,
        v_lanes: p127.v_lanes[..126].to_vec(),
        sig_lane: p127.sig_lane,
        h_lanes: [H3_LANES_625[0], H3_LANES_625[1], H3_LANES_625[2], v126, v127],
        bit_base: 62554,
        bit_limit: p127.bit_limit,
        scratch_bit: p127.scratch_bit,
        width: 625,
    };
    p.assert_disjoint();
    p
}

/// Default `Q = 626` walk config (1,001.97M 4W POST626, selective tail `[24, 20, 20, 20, 16, 16]` with `k_tail_start = 123`).
pub fn q626_default_walk_cfg() -> WalkConfig {
    WalkConfig::n256_q626_tail([24, 20, 20, 20, 16, 16], 123)
}

/// Complete `Q = 626, e = 19, Sym-(128, 128)` `W2`/`W4` core (`emit_t_final_sym128` + `emit_w2_sym128_walk_body`).
/// Reuses & `BitStore0`-clears `62552..=63188`, so `W3/W4` safely reuses the exact same cleared block after `W2`.
pub fn emit_w2_sym128_full_core(e: &mut Emit, cfg: WalkConfig) {
    let p127 = sym128_k127_params();
    let t_fin = p127.t_reg(128);
    emit_t_final_sym128(
        e,
        &p127.r_lanes[..128],
        &p127.v_lanes,
        &t_fin,
        H4_LANES_626,
        &p127.p_lanes,
        SYM128_TFINAL_T0_BIT,
    );
    emit_w2_sym128_walk_body(e, cfg);
}

/// Complete `Q = 626, e = 19, Sym-(128, 128)` `W1` right after `Patch(0)` exit (`max_q <= 625`).
/// Uncomputes ALL 15 `Patch(0)` carries `q532..=q546 = carries16(w + 2^32 + 977)` via `uncompute_patch0_carries_977`,
/// erases `w[237..256]` via `W1_ENTRY_HMR_E19_626`, and runs `emit_w1_sym128_walk`.
pub fn emit_w1_k5_e19_626(e: &mut Emit, cfg: WalkConfig) {
    let w256: Vec<u16> = (256..512).collect();
    let carries15: Vec<u16> = (532..547).collect();
    let tmp15: Vec<u16> = (516..531).collect();
    uncompute_patch0_carries_977(e, &w256, &carries15, &tmp15);
    for &(q, b) in &W1_ENTRY_HMR_E19_626 {
        e.hmr(q, b);
    }
    e.x(V_LANES_E19_626[0]);
    emit_w1_sym128_walk(e, cfg);
}

/// Complete `Q = 626, e = 19, Sym-(128, 128)` `W2` from pre-erased `(r_1, |v_1|, sig_1, λ[0..237])`,
/// clearing `T = 1` and recomputing `q532 = carry16(u_1[0..16] + 977)` for `Scan I_626` -> `Patch(8)_626`.
pub fn emit_w2_k5_e19_626_from_erased(e: &mut Emit, cfg: WalkConfig) {
    let u16_lo: Vec<u16> = (0..16).collect();
    let anc16: Vec<u16> = (512..528).collect();
    let dp16: Vec<u16> = (533..565).collect();
    emit_w2_sym128_full_core(e, cfg);
    e.x(V_LANES_E19_626[0]);
    toggle_carry16_977(e, &u16_lo, 532, &anc16, &dp16);
}

/// Complete `Q = 626, e = 19, Sym-(128, 128)` `W3` from clean `(z_diff, λ[0..237])` (`493..626 == 0`).
pub fn emit_w3_k5_e19_626_from_erased(e: &mut Emit, cfg: WalkConfig) {
    e.x(V_LANES_E19_626[0]);
    emit_w1_sym128_walk(e, cfg);
}

/// Complete `Q = 626, e = 19, Sym-(128, 128)` `W4` from pre-erased `(r_3, |v_3|, sig_3, m[0..237])`.
pub fn emit_w4_k5_e19_626_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_sym128_full_core(e, cfg);
    e.x(V_LANES_E19_626[0]);
}

/// Complete `Q = 625` (`max_q <= 624`, `e = 19`, `Sym-(128, 128)`) `W1` right after `Patch(0)` exit.
pub fn emit_w1_k5_e19_625(e: &mut Emit, cfg: WalkConfig) {
    let w256: Vec<u16> = (256..512).collect();
    let carries15: Vec<u16> = (532..547).collect();
    let tmp15: Vec<u16> = (516..531).collect();
    uncompute_patch0_carries_977(e, &w256, &carries15, &tmp15);
    for &(q, b) in &W1_ENTRY_HMR_E19_626 {
        e.hmr(q, b);
    }
    e.x(V_LANES_E19_625[0]);
    emit_w1_sym128_walk_625(e, cfg);
}

/// Complete `Q = 625` (`max_q <= 624`) `W2` from pre-erased `(r_1, |v_1|, sig_1, lam[0..237])`.
/// Drops `toggle_carry16_977` on `q532` (paired with `Mid_625` drop) so `Scan I` reclaims `q532` cleanly!
pub fn emit_w2_k5_e19_625_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_sym128_full_core_625(e, cfg);
    e.x(V_LANES_E19_625[0]);
}

/// Complete `Q = 625` (`max_q <= 624`) `W3` from clean `(z_diff, lam[0..237])` (`493..625 == 0`).
pub fn emit_w3_k5_e19_625_from_erased(e: &mut Emit, cfg: WalkConfig) {
    e.x(V_LANES_E19_625[0]);
    emit_w1_sym128_walk_625(e, cfg);
}

/// Complete `Q = 625` (`max_q <= 624`) `W4` from pre-erased `(r_3, |v_3|, sig_3, m[0..237])`.
pub fn emit_w4_k5_e19_625_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_sym128_full_core_625(e, cfg);
    e.x(V_LANES_E19_625[0]);
}

// =================================================================================================
// `Q = 624` (`max_q <= 623`) ZERO-CLEAN-HELPER `case123_0h` ENGINE & `H = 2` WALKS!
//   - Zero clean ancillas, zero `Hmr`, zero QROM: uses only dirty loans (`p_lanes`),
//     `2`-involution controlled adders/subtractors (`V1=~dst`, `V2=~(dst-/+src)`),
//     fused `1x` Step 3 (`+/- B * X_hi`), and exact dirty-`acc || x_reg` Step 4!
// =================================================================================================

/// Zero-clean-ancilla asymmetric controlled addition (`if all(ctrls): dst += src mod 2^{dst.len()}`),
/// requiring `src.len() <= dst.len()`. Designed for `ctrls.len() in 1..=2`.
fn cadd_asym_dirty_mc(e: &mut Emit, ctrls: &[u16], src: &[u16], dst: &[u16], dirty: &[u16]) {
    let k = src.len();
    let w = dst.len();
    assert!(k <= w, "cadd_asym_dirty_mc: src.len()={} > dst.len()={}", k, w);
    if k == 0 || w == 0 {
        return;
    }
    if k == w {
        e.cadd_mod(ctrls, src, dst, dirty);
        return;
    }
    if w == k + 1 {
        e.cadd_cout(ctrls, src, &dst[..k], dst[k], dirty);
        return;
    }
    if w == k + 2 {
        e.cadd_cout2(ctrls, src, &dst[..k], dst[k], dst[k + 1], dirty);
        return;
    }
    // `w >= k + 3`: pick 1 dirty qubit `td` for midpoint-fused carry + 2-involution `cinc` on `dst[k..w]`.
    let td = *dirty
        .iter()
        .find(|&&q| !ctrls.contains(&q) && !src.contains(&q) && !dst.contains(&q))
        .expect("cadd_asym_dirty_mc: need 1 dirty carry toggle");
    let d_rest: Vec<u16> = dirty
        .iter()
        .copied()
        .filter(|&q| q != td && !ctrls.contains(&q) && !src.contains(&q) && !dst.contains(&q))
        .collect();
    let hi = &dst[k..w];
    let mut d_hi = Vec::with_capacity(d_rest.len() + k);
    d_hi.extend_from_slice(&d_rest);
    if d_hi.len() < hi.len() {
        // Inside `mid_fn`, `cdec_dirty(&[td], hi, &d_hi)` restores all its dirty loans cleanly before returning;
        // wait: `cadd_cout_with_mid` is at peak where `src` & `dst[..k]` hold intermediate values,
        // and `cdec_dirty` restores whatever values its dirty loans held at entry of `cdec_dirty`!
        d_hi.extend_from_slice(src);
        d_hi.extend_from_slice(&dst[..k]);
    }
    for &q in hi {
        e.cx(td, q);
    }
    e.cadd_cout_with_mid(ctrls, src, &dst[..k], td, &d_rest, |m| {
        for &q in hi {
            m.cx(td, q);
        }
        m.cdec_dirty(&[td], hi, &d_hi);
        for &q in hi {
            m.cx(td, q);
        }
    });
    e.cdec_dirty(&[td], hi, &d_hi);
    for &q in hi {
        e.cx(td, q);
    }
}

/// Exact adjoint of `cadd_asym_dirty_mc`: `if all(ctrls): dst -= src mod 2^{dst.len()}`.
fn csub_asym_dirty_mc(e: &mut Emit, ctrls: &[u16], src: &[u16], dst: &[u16], dirty: &[u16]) {
    e.reverse(|sub| cadd_asym_dirty_mc(sub, ctrls, src, dst, dirty));
}

/// Uncontrolled exact unitary `V` on `s_reg` (`a` qubits): maps `s_reg = 0^a -> (c_init * B^{-1}) mod 2^a`
/// (assuming odd `B`, reading only `b_reg[1..]`, and 100% invertible on ALL `2^a` states of `s_reg`!).
fn apply_v_odd_div_a(e: &mut Emit, b_reg: &[u16], s_reg: &[u16], c_init_u64: u64, dirty: &[u16], inv: bool) {
    let a = s_reg.len();
    if a == 0 {
        return;
    }
    if inv {
        e.reverse(|sub| apply_v_odd_div_a(sub, b_reg, s_reg, c_init_u64, dirty, false));
        return;
    }
    for j in 0..a {
        if ((c_init_u64 >> j) & 1) == 1 {
            e.x(s_reg[j]);
        }
    }
    if a>=2 && b_reg.len()>a {
        // Uncontrolled inverse odd multiplication. The low input
        // digit itself is the selector, so no sign loan is needed.
        let h=&b_reg[2..=a];
        e.reverse(|s| {
            for j in (1..h.len()).rev() { s.cx(h[j-1],h[j]); }
            for i in (0..a-1).rev() {
                reflected_row(s,&b_reg[1..=a],&s_reg[i+1..],s_reg[i]);
            }
            for j in 1..h.len() { s.cx(h[j-1],h[j]); }
            for i in 1..a { s.cx(h[i-1],s_reg[i]); }
            s.sub_mod(h,&s_reg[1..]);
        });
        return;
    }
    if b_reg.len() > 1 {
        for j in 0..a.saturating_sub(1) {
            let dst = &s_reg[j + 1..a];
            let use_b = (b_reg.len() - 1).min(dst.len());
            if use_b == 0 {
                continue;
            }
            let src = &b_reg[1..1 + use_b];
            let mut d_v = Vec::with_capacity(dirty.len() + j);
            d_v.extend_from_slice(dirty);
            d_v.extend_from_slice(&s_reg[..j]);
            csub_asym_dirty_mc(e, &[s_reg[j]], src, dst, &d_v);
        }
    }
}

// A toggle may leave its ladder loans changed until the matching
// inverse. Both the source and all of these loans are restored there.
fn echo_row<F: Fn(&mut Emit)>(e: &mut Emit, a: &[u16], b: &[u16], d: u16, toggle: F) {
    let n = a.len();
    masked_linear(e,a,b,false);
    for i in 0..n-1 { e.ccx(b[i],a[i],a[i+1]); }
    for i in 0..n { e.ccx(d,a[i],b[i]); e.cx(d,b[i]); }
    toggle(e);
    for i in (0..n).rev() {
        e.ccx(d,a[i],b[i]);
        if i>0 { e.ccx(b[i-1],a[i-1],a[i]); }
    }
    e.reverse(toggle);
    for &q in b { e.cx(d,q); }
    masked_linear(e,a,b,true);
}

// Propagate the XOR of the disjoint tag cases through one common
// conjunction. The inner ladder and the outer rungs are disjoint.
fn image_toggle(e: &mut Emit, outer: &[u16], low: &[u16], tag: &[u16],
                high: &[u16], first: u16, row: u16, d: u16, work: &[u16]) {
    let mut common = outer.to_vec();
    common.extend_from_slice(low);
    common.push(first);
    common.push(row);
    e.xs(low);
    if tag.is_empty() {
        e.toggle_dirty_ctrl(&common,d,work);
    } else {
        let m = common.len();
        let (r, inner) = work.split_at(m);
        let stage = |s: &mut Emit, j: usize| {
            s.ccx(common[j], r[j], if j+1 == m { d } else { r[j+1] });
        };
        for j in (0..m).rev() { stage(e,j); }
        let mut test = tag.to_vec();
        for h in 0..=high.len() {
            if h > 0 {
                let q = high[high.len()-h];
                e.x(q);
                test.push(q);
            }
            let mask: Vec<_> = tag.iter().enumerate()
                .filter_map(|(i,&v)| ((h >> i) & 1 == 0).then_some(v)).collect();
            e.xs(&mask);
            if test.len() == 1 { e.cx(test[0],r[0]); }
            else { e.toggle_dirty_ctrl(&test,r[0],inner); }
            e.xs(&mask);
        }
        e.xs(high);
        for j in 0..m { stage(e,j); }
    }
    e.xs(low);
}

// Only the target must be exact at the midpoint of echo_row.
// Its reverse toggle also repays the intermediate ladder loans.
fn prefix_echo(e: &mut Emit, cc: &[u16], bits: &[u16], td: u16, pool: &[u16]) {
    if bits.len()+cc.len()<3 || pool.len()+2<bits.len()+cc.len() {
        e.zero_test(cc,bits,td,pool);
    } else {
        e.xs(bits);
        e.toggle_dirty_ctrl(&[cc,bits].concat(),td,pool);
        e.xs(bits);
    }
}

// Rotate through the first one. A run of v zeros becomes the high
// prefix 0^v 1 of a self-delimiting normalized source. All rotations
// act below the prefix which controls them, including for zero input.
fn marker_mul(e: &mut Emit, en: &[u16], x: &[u16], factor: &[u16], start: usize,
              cap: usize, pool: &[u16], flag: Option<(u16,bool)>) {
    marker_product(e,en,x,factor,start,cap,pool,flag,false,false);
}

// A single active tail enable already guarantees both valuations
// are in range. Keep the interval check for the older chunked paths.
#[allow(clippy::too_many_arguments)]
fn marker_product(e: &mut Emit, en: &[u16], x: &[u16], factor: &[u16], start: usize,
              cap: usize, pool: &[u16], flag: Option<(u16,bool)>, full: bool, msb_one: bool) {
    let m = x.len();
    let n = factor.len();
    let (td,d) = (pool[0],&pool[1..]);
    let pack = |s: &mut Emit| {
        for j in 0..cap {
            let top = &factor[n-j..];
            if let Some((t,false)) = flag.filter(|_| j>1) {
                s.mcx_dirty(top,t,pool);
                s.crot_right(&[t],&factor[..n-j],1,pool);
                s.mcx_dirty(top,t,pool);
            } else { s.crot_right(top,&factor[..n-j],1,pool); }
            s.x(factor[n-j-1]);
        }
    };
    pack(e);
    // The packed prefix bits are inverted for the rotations. Restore
    // their ordinary polarity while using the word as an addend.
    e.xs(&factor[n-cap..]);
    // Keep the marker region out of the carry ladder. These top
    // source columns act only on the high part of X. An upper one
    // is data exactly when a more significant one is present.
    let low = n-cap;
    let arm = |s: &mut Emit| {
        if let Some((t,_)) = flag {
            s.zero_test(en,&factor[n-start..],t,d);
            s.zero_test(en,&factor[low..],t,d);
        }
    };
    if !full { arm(e); }
    let w = m.saturating_sub(low+1);
    let use_loan=m>=32 && low*2>=m && pool.len()>=m+w+3;
    let columns=|e: &mut Emit| {
        for j in low..n-1 {
            if j+1>=m { break; }
            let cc = [en,&factor[j..j+1]].concat();
            echo_row(e,&x[..m-j-1],&x[j+1..],td,|t| {
                prefix_echo(t,&cc,&factor[n-start..],td,d);
                if !msb_one { prefix_echo(t,&cc,&factor[j+1..],td,d); }
            });
        }
    };
    if full {
        assert!(use_loan && start==0 && en.len()==1);
        loan_rows(e,&factor[..low],x,pool,|s,i,sel,_|s.ccx(en[0],x[i],sel),columns);
    } else if use_loan {
        loan_rows(e,&factor[..low],x,pool,|s,i,sel,rest| {
            if let Some((t,guard))=flag {
                let cc=[en[0],t,x[i]];
                s.mcx_dirty(&cc[usize::from(!guard)..],sel,rest);
            } else {
                let cc=[en,&[x[i]]].concat();
                prefix_echo(s,&cc,&factor[n-start..],sel,rest);
                prefix_echo(s,&cc,&factor[low..],sel,rest);
            }
        },columns);
    } else {
        for i in (0..m-1).rev() {
            if i+1==w { columns(e); }
            let dst = &x[i+1..];
            let k = low.min(dst.len());
            if let Some((t,guard)) = flag {
                let cc = [en[0],t,x[i]];
                cadd_asym_dirty_mc(e,&cc[usize::from(!guard)..],&factor[..k],dst,pool);
                continue;
            }
            let (pad,rest) = d.split_at(dst.len()-k);
            let src = [&factor[..k],pad].concat();
            let toggle = |t: &mut Emit| {
                let cc = [en,&[x[i]]].concat();
                prefix_echo(t,&cc,&factor[n-start..],td,rest);
                prefix_echo(t,&cc,&factor[low..],td,rest);
            };
            echo_row(e,&src,dst,td,toggle);
            if !pad.is_empty() {
                e.reverse(|t| echo_row(t,pad,&dst[k..],td,toggle));
            }
        }
    }
    if !full { arm(e); }
    e.xs(&factor[low..]);
    e.reverse(pack);
}

// Split the valuation at four. In the long range the bottom
// two digits of X are fixed by the numerator congruence. They
// can be cleared before the product and used as shift controls.
fn short_numerator(e: &mut Emit, p: &WalkParams, g: u16, t: u16, guard: bool,
                   x: &[u16], a: &[u16], b: &[u16], d: &[u16],
                   even: bool, sign: bool, plus: bool) {
    let m=x.len();
    let active=[g,t];
    let en=&active[usize::from(!guard)..];
    let pred=[g,b[0]];
    let cc=&pred[..2-usize::from(even)];
    // Forward uses P-BX or P+BX. The adjoint branch starts
    // from the signed or unsigned output and uses P-BX or BX-P.
    let sub=!plus;
    let neg_bias=!(even && plus);
    let same=plus && !even;
    for base in [0,4] {
        let first=base.max(usize::from(even));
        let end=if base==0 {4} else {20};
        let gate=|s: &mut Emit| {
            s.zero_test(cc,&a[..first],t,d);
            s.zero_test(cc,&a[..end],t,d);
        };
        gate(e);
        let long=base!=0;
        let w=end-base-1;
        let count=[a[base],b[0],a[0],a[1]];
        let v=&count[..if long {4} else {2}];
        let hi: Vec<_>=a.iter().rev().take(w).copied().collect();
        let eng=MaskEngine::Direct{v_reg:v,max_v:w};
        let z=if long { [x,&a[2..4]].concat() } else { x.to_vec() };
        if long {
            clear_residue_pair(e,en,x,b,same,d);
            e.crot_right(en,x,2,d);
        }
        let norm=|s: &mut Emit| {
            s.mcx_dirty(en,b[0],d);
            norm_implicit(s,en,&a[base..],v,d);
        };
        norm(e);
        let fill=|s: &mut Emit, controls: &[u16], bits: &[u16]| {
            for &q in bits { s.mcx_dirty(controls,q,d); }
            for j in 0..w { emit_direct_gt_mcx(s,v,w,j,controls,hi[j],d); }
        };
        if sign {
            let split=m-if long {2} else {0};
            fill(e,&[en,&[x[split-1]]].concat(),&z[split..]);
        }
        implicit_rows(e,en,&b[1..],&z,z.len(),&hi,eng,d);
        if sub { fill(e,en,&z); }
        let translate=|s: &mut Emit, c: &[u16], j: usize, down: bool| {
            let dec=|u: &mut Emit| dec_through_mask(u,t,c,&z[j..],&hi,eng,d);
            if down { dec(s); } else { s.reverse(dec); }
        };
        if long {
            // B=1+2b1+4H. For s=1+2u, u=b1 or 1-b1.
            // B*s = (1+8b1 or 3) + 4H + 8uH.
            let row=|s: &mut Emit, c: &[u16], off: usize| {
                let low=&z[off..];
                let h=&b[2..];
                let (pad,rest)=d.split_at(low.len()-h.len());
                let add=|u: &mut Emit| {
                    joined_controls(u,c,&[h,pad].concat(),low,&hi,eng,rest);
                    u.reverse(|r| joined_controls(r,c,pad,&low[h.len()..],&hi,eng,rest));
                };
                if sub { s.reverse(add); } else { add(s); }
            };
            row(e,&active,0);
            let enabled=&[en,&b[1..2]].concat();
            if !same { e.x(b[1]); }
            row(e,enabled,1);
            if !same { e.x(b[1]); }
            if same { translate(e,enabled,1,false); }
            // After /4 and the complement adjustment, the
            // constant is -(2^30+244) or +(2^30+245).
            for j in [30,8,4,2] { translate(e,en,j,neg_bias^(j==4)); }
            if !neg_bias { translate(e,en,0,false); }
        } else {
            let naf=if sub { &p.cm1_naf } else { &p.c_naf };
            if guard || !e.bias_extended(en,&z,naf,d,neg_bias,Some((&hi,eng))) {
                for &(j,neg) in naf { translate(e,en,j,neg_bias^neg); }
            }
        }
        for j in 0..w { emit_direct_gt_cswap(e,v,w,j,en,z[j],hi[j],d); }
        e.barrel_rot_right(en,&z,v,d);
        if long { e.crot_right(en,&z,2,d); }
        e.reverse(norm);
        gate(e);
    }
    e.reverse(|s| marker_mul(s,cc,x,a,usize::from(even),20,d,Some((t,guard))));
}

fn clear_residue_pair(e: &mut Emit, en: &[u16], x: &[u16], b: &[u16], same: bool, d: &[u16]) {
    e.mcx_dirty(en,x[0],d);
    if !same { e.mcx_dirty(en,x[1],d); }
    e.mcx_dirty(&[en,&b[1..2]].concat(),x[1],d);
}

fn short_pair(e: &mut Emit, p: &WalkParams, g: u16, t: u16, guard: bool,
              x: &[u16], a: &[u16], b: &[u16], d: &[u16], sign: bool, plus: bool) {
    short_numerator(e,p,g,t,guard,x,a,b,d,false,false,plus);
    e.reverse(|s| short_numerator(s,p,g,t,guard,x,b,a,d,true,sign,plus));
}


// Return the low a solution digits to the high a places of D.
// The extension digit is a carry, never a digit of the solution.
#[allow(clippy::too_many_arguments)]
fn offset_prefix(e: &mut Emit, en: &[u16], a_reg: &[u16], b: &[u16],
                 c: u64, first: usize, d: &[u16], flag: u16, pool: &[u16]) {
    let width=d.len();
    let (bank,rest)=pool.split_at(width+1);
    let (mask,work)=rest.split_at(width+1);
    let full=&a_reg[..=width];
    let value=|s: &mut Emit, inv| apply_v_odd_div_a(s,b,full,c,work,inv);
    let seed=|s: &mut Emit| {
        value(s,false);
        s.add_mod(full,bank);
        value(s,true);
    };
    let send=|s: &mut Emit| {
        for a in first..=width {
            s.xs(&a_reg[..a]);
            // The last entry is the entire remaining zero prefix.
            // The carry tap below uses exactly the same partition.
            let capped=en.len()==1 && first==1 && width==19 && a==width;
            let end=if capped {a} else {a+1};
            let cc=[en,&a_reg[..end]].concat();
            let z=[&d[width-a..],&[flag]].concat();
            s.cadd_mod(&cc,&bank[..=a],&z,work);
            s.xs(&a_reg[..a]);
        }
    };
    let pulse=|s: &mut Emit| {
        if en.len()==1 && first==1 && width==19 {
            zero_vector(s,en,&a_reg[..width],mask,true,work);
            return;
        }
        for a in first..=width {
            s.xs(&a_reg[..a]);
            s.toggle_dirty_ctrl(&[en,&a_reg[..=a]].concat(),mask[a],&work[..a+en.len()]);
            s.xs(&a_reg[..a]);
        }
    };
    if en.len()==1 && first==1 && width==19 {
        // The carry bit is the high digit of the transfer, so its
        // two XOR corrections commute with both low additions.
        let stage=|s:&mut Emit| {
            value(s,false);
            for i in first..=width { s.ccx(mask[i],full[i],flag); }
            s.add_mod(full,bank);
            value(s,true);
        };
        e.reverse(send);
        stage(e);
        pulse(e);
        send(e);
        e.reverse(stage);
        e.reverse(pulse);
        return;
    }
    let read=|s: &mut Emit| {
        // The mask bits may be arbitrary, and the ladder loans
        // disturbed by pulse are excluded from the solution.
        let scratch=&work[width+en.len()..];
        apply_v_odd_div_a(s,b,full,c,scratch,false);
        for a in first..=width { s.ccx(mask[a],full[a],flag); }
        apply_v_odd_div_a(s,b,full,c,scratch,true);
    };
    e.reverse(send);
    seed(e);
    send(e);
    e.reverse(seed);
    read(e);
    pulse(e);
    read(e);
    e.reverse(pulse);
}


/// Zero-clean-helper Branch 1 engine (`0` clean ancillas, `0` `Hmr`, `0` QROM, NEVER mutates `a_reg` net!).
/// `mode`:
/// - `0`: `Y = (P - B * X) / A mod 2^{m_x}` (`add_b == None`)
/// - `1`: `Y = (P + B * X) / A mod 2^{m_x}` (`add_b == Some(NONE)`)
/// - `2`: `Y = (-P + B * X) / A mod 2^{m_x}` (used under `e.reverse` for Branch 2 of `Some(NONE)`)
/// Fires iff `all(en_ctrls) && a_reg[0..a_start] == 0 && a_reg[a_start..eff_la] != 0` (`eff_la = a_reg.len().min(ctz_cap)`).
#[allow(clippy::too_many_arguments)]
fn branch1_0h(
    e: &mut Emit,
    p: &WalkParams,
    en_ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    dirty: &[u16],
    mode: u8,
    a_start: usize,
    ctz_cap: usize,
    sign_extend_in: bool,
) {
    branch1_0h_ex(e, p, en_ctrls, x_reg, a_reg, b_reg, dirty, mode, a_start, ctz_cap, sign_extend_in, false);
}

#[allow(clippy::too_many_arguments)]
fn branch1_0h_ex(
    e: &mut Emit,
    p: &WalkParams,
    en_ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    dirty: &[u16],
    mode: u8,
    a_start: usize,
    ctz_cap: usize,
    sign_extend_in: bool,
    a_msb_one: bool,
) {
    let m_x = x_reg.len();
    let la = a_reg.len();
    let eff_la = la.min(ctz_cap);
    if eff_la <= a_start || m_x == 0 {
        return;
    }
    let max_a = eff_la - 1;
    assert!(max_a < m_x, "branch1_0h: max_a={} >= m_x={}", max_a, m_x);
    let dpool = make_dirty(dirty, &[], &[en_ctrls, x_reg, a_reg, b_reg]);
    assert!(
        dpool.len() >= 1 + max_a + 1,
        "branch1_0h: need at least {} dirty qubits, got {}",
        2 + max_a,
        dpool.len()
    );
    let td = dpool[0];
    let d_work = &dpool[1..];
    // `c_init` mod 2^{64}: Mode 1 uses `-P = +c_p`, Modes 0 & 2 use `+P = -c_p` (valid for all `a < p.n`, `a <= 64`)!
    assert!(max_a < p.n && max_a < 64);
    let c_init_u64: u64 = if mode == 1 { p.c_p } else { 0u64.wrapping_sub(p.c_p) };

    // Helper: `td ^= all(en_ctrls) & (a_reg[0..a] == 0) & a_reg[a]` (with optional extra control `extra_opt`)
    let toggle_pred_a = |e: &mut Emit, a: usize, extra_opt: Option<u16>, tgt: u16, d_mcx: &[u16]| {
        e.xs(&a_reg[..a]);
        let mut cc = Vec::with_capacity(en_ctrls.len() + a + 2);
        cc.extend_from_slice(en_ctrls);
        cc.extend_from_slice(&a_reg[..a]);
        cc.push(a_reg[a]);
        if let Some(ex) = extra_opt {
            cc.push(ex);
        }
        e.mcx_dirty(&cc, tgt, d_mcx);
        e.xs(&a_reg[..a]);
    };

    // Helper: `tgt ^= all(en_ctrls) & (a_reg[0..a_start] == 0) & (a_reg[a_start..eff_la] != 0) & extra_opt`
    let toggle_pred_any = |e: &mut Emit, extra_opt: Option<u16>, tgt: u16, d_mcx: &[u16]| {
        if a_start > 0 {
            e.xs(&a_reg[..a_start]);
        }
        let mut cc = Vec::with_capacity(en_ctrls.len() + a_start + 1);
        cc.extend_from_slice(en_ctrls);
        cc.extend_from_slice(&a_reg[..a_start]);
        if let Some(ex) = extra_opt {
            cc.push(ex);
        }
        e.mcx_dirty(&cc, tgt, d_mcx);
        e.zero_test(&cc, &a_reg[a_start..eff_la], tgt, d_mcx);
        if a_start > 0 {
            e.xs(&a_reg[..a_start]);
        }
    };

    // STEP 1 + STEP 2 (`a in max(1, a_start)..eff_la`): clear `x_reg[0..a] -> 0^a` via `V`, then rotate `x_reg` right by `a`.
    // All low inverses are prefixes of the widest one. Read each
    // requested digit through a borrowed mask before rotating X.
    let shared=max_a>=6 && d_work.len()>=3*max_a+en_ctrls.len()+4;
    if shared {
        let (mask,work)=d_work.split_at(max_a);
        let pulse=|s: &mut Emit| {
            for i in 0..max_a {
                s.zero_test(en_ctrls,&a_reg[..a_start.max(i+1)],mask[i],work);
                s.zero_test(en_ctrls,&a_reg[..eff_la],mask[i],work);
            }
        };
        let read=|s: &mut Emit| {
            let v=&a_reg[..max_a];
            apply_v_odd_div_a(s,b_reg,v,c_init_u64,work,false);
            for i in 0..max_a { s.ccx(mask[i],v[i],x_reg[i]); }
            apply_v_odd_div_a(s,b_reg,v,c_init_u64,work,true);
        };
        read(e);
        pulse(e);
        read(e);
        pulse(e);
    }
    for a in a_start.max(1)..eff_la {
        let mut d_mcx = Vec::with_capacity(d_work.len() + m_x);
        d_mcx.extend_from_slice(d_work);
        d_mcx.extend_from_slice(x_reg);
        if !shared {
            let s_reg = &a_reg[..a];
            for _ in 0..2 {
                toggle_pred_a(e,a,None,td,&d_mcx);
                apply_v_odd_div_a(e,b_reg,s_reg,c_init_u64,d_work,false);
                for j in 0..a { e.ccx(td,s_reg[j],x_reg[j]); }
                apply_v_odd_div_a(e,b_reg,s_reg,c_init_u64,d_work,true);
            }
        }

        e.xs(&a_reg[..a]);
        let mut cc = Vec::with_capacity(en_ctrls.len() + a + 1);
        cc.extend_from_slice(en_ctrls);
        cc.extend_from_slice(&a_reg[..a]);
        cc.push(a_reg[a]);
        e.crot_right(&cc, x_reg, a, &dpool);
        e.xs(&a_reg[..a]);

        if sign_extend_in {
            // `x_reg[m_x - 1 - a]` holds input sign bit `X[m_x - 1]` and `x_reg[m_x - a..m_x] == 0^a`:
            // copy sign bit into `x_reg[m_x - a..m_x]` so `X_hi` is 2's-complement sign-extended mod `2^{m_x}`!
            let s_bit = x_reg[m_x - 1 - a];
            let mut d_mcx_se = Vec::with_capacity(d_work.len() + m_x - 1);
            d_mcx_se.extend_from_slice(d_work);
            for (idx, &q) in x_reg.iter().enumerate() {
                if idx != m_x - 1 - a {
                    d_mcx_se.push(q);
                }
            }
            toggle_pred_a(e, a, Some(s_bit), td, &d_mcx_se);
            for j in m_x - a..m_x {
                e.cx(td, x_reg[j]);
            }
            toggle_pred_a(e, a, Some(s_bit), td, &d_mcx_se);
            for j in m_x - a..m_x {
                e.cx(td, x_reg[j]);
            }
        }
    }

    // STEP 3 (FUSED ONCE FOR ALL `a in a_start..eff_la`!): `x_reg <- (+/- B) * X_hi mod 2^{m_x}` controlled on `pred_any`.
    let b_msb_is_en = b_reg.len() == 128 && en_ctrls.contains(&b_reg[127]);
    let b_step3 = if b_msb_is_en { &b_reg[1..127] } else { &b_reg[1..] };
    if b_msb_is_en {
        assert!(a_start == 0 && mode == 0 && !sign_extend_in && m_x == 129);
        // Pre-add 2^{127} * (B_lo * X_hi mod 4) into x_reg[127..129] controlled on pred_any:
        // since B_lo is odd, B_lo^2 == 1 (mod 4), so B_lo * (X_hi + 2^{127}*B_lo*X_hi) == (B_lo + 2^{127}) * X_hi (mod 2^{129}).
        for _ in 0..2 {
            toggle_pred_any(e, None, td, d_work);
            e.ccx(td, x_reg[1], x_reg[128]);
            e.mcx_dirty(&[td, b_reg[1], x_reg[0]], x_reg[128], d_work);
            e.mcx_dirty(&[td, x_reg[0], x_reg[127]], x_reg[128], d_work);
        }
        for _ in 0..2 {
            toggle_pred_any(e, None, td, d_work);
            e.ccx(td, x_reg[0], x_reg[127]);
        }
    }
    if m_x>=32 && !b_step3.is_empty() && b_step3.len()*2>=m_x
        && dpool.len()>=m_x+m_x.saturating_sub(b_step3.len())+2 {
        loan_rows(e,b_step3,x_reg,&dpool,|s,i,sel,d| {
            let cc=[en_ctrls,&[x_reg[i]]].concat();
            prefix_echo(s,&cc,&a_reg[..a_start],sel,d);
            prefix_echo(s,&cc,&a_reg[..eff_la],sel,d);
        },|_| {});
    } else if b_reg.len() > 1 {
        for i in (0..m_x).rev() {
            let dst = &x_reg[i + 1..m_x];
            if dst.is_empty() {
                continue;
            }
            let use_b = (b_reg.len() - 1).min(dst.len());
            if use_b == 0 {
                continue;
            }
            let src = &b_reg[1..1 + use_b];
            if src.len() == dst.len() && !d_work.is_empty() {
                echo_row(e,src,dst,td,|s| {
                    let cc = [en_ctrls,&[x_reg[i]]].concat();
                    prefix_echo(s,&cc,&a_reg[..a_start],td,d_work);
                    prefix_echo(s,&cc,&a_reg[..eff_la],td,d_work);
                });
                continue;
            }
            if dst.len() == 1 {
                let mut d_mcx = Vec::with_capacity(dpool.len() + i);
                d_mcx.extend_from_slice(&dpool);
                d_mcx.extend_from_slice(&x_reg[..i]);
                if a_start > 0 {
                    e.xs(&a_reg[..a_start]);
                }
                let mut cc = Vec::with_capacity(en_ctrls.len() + a_start + 2);
                cc.extend_from_slice(en_ctrls);
                cc.extend_from_slice(&a_reg[..a_start]);
                cc.push(x_reg[i]);
                cc.push(src[0]);
                e.mcx_dirty(&cc, dst[0], &d_mcx);
                e.zero_test(&cc, &a_reg[a_start..eff_la], dst[0], &d_mcx);
                if a_start > 0 {
                    e.xs(&a_reg[..a_start]);
                }
            } else {
                let mut d_mcx = Vec::with_capacity(d_work.len() + dst.len());
                d_mcx.extend_from_slice(d_work);
                d_mcx.extend_from_slice(dst);
                for &q in dst {
                    e.cx(td, q);
                }
                toggle_pred_any(e, Some(x_reg[i]), td, &d_mcx);
                for &q in dst {
                    e.cx(td, q);
                }
                csub_asym_dirty_mc(e, &[td], src, dst, d_work);
                for &q in dst {
                    e.cx(td, q);
                }
                toggle_pred_any(e, Some(x_reg[i]), td, &d_mcx);
                csub_asym_dirty_mc(e, &[td], src, dst, d_work);
                for &q in dst {
                    e.cx(td, q);
                }
            }
        }
    }
    if mode == 0 {
        // Exact 1-involution controlled negation `if pred_any: x_reg <- (-x_reg) mod 2^{m_x}` (`neg^2 = I`!)
        let mut d_mcx = Vec::with_capacity(d_work.len() + m_x);
        d_mcx.extend_from_slice(d_work);
        d_mcx.extend_from_slice(x_reg);
        e.cneg_mod(&[td], x_reg, d_work);
        toggle_pred_any(e, None, td, &d_mcx);
        e.cneg_mod(&[td], x_reg, d_work);
        toggle_pred_any(e, None, td, &d_mcx);
    }

    // Step 4. Accumulate the selected s in a dirty word D. Charge B*D
    // twice for the entire range and account for D wrapping in between.
    let batch = max_a >= 6 && dpool.len() >= 2 + 3*max_a + m_x;
    let width = if batch { max_a } else { 0 };
    let (acc_all, pool) = d_work.split_at(width);
    let (d, pool) = pool.split_at(width);
    let product = |s: &mut Emit| {
        let q = [acc_all,x_reg].concat();
        if q.len()>b_reg.len() && b_reg.len()>=width+2 && pool.len()>=q.len()+1-b_reg.len() {
            // Each reflected row contributes D[j] times B plus a
            // fixed offset. The inverse pass cancels the offsets.
            let pad=&pool[..q.len()+1-b_reg.len()];
            let add=|s: &mut Emit| {
                let rows=|t: &mut Emit, a: &[u16], dst: &[u16]| {
                    let h=&a[1..];
                    let count=width.min(dst.len());
                    for j in count..dst.len() { t.cx(h[j-count],dst[j]); }
                    for i in (1..h.len()).rev() { t.cx(h[i-1],h[i]); }
                    for j in (0..count).rev() {
                        reflected_row(t,a,&dst[j..],d[j]);
                    }
                    for i in 1..h.len() { t.cx(h[i-1],h[i]); }
                    for j in 0..dst.len() { t.cx(h[j],dst[j]); }
                };
                rows(s,&[b_reg,pad].concat(),&q);
                s.reverse(|t| rows(t,pad,&q[b_reg.len()..]));
            };
            if mode==0 { s.reverse(add); } else { add(s); }
            return;
        }

        for j in 0..width {
            let dst = &q[j..];
            let b = &b_reg[..b_reg.len().min(dst.len())];
            if mode == 0 {
                csub_asym_dirty_mc(s,&[d[j]],b,dst,pool);
            } else {
                cadd_asym_dirty_mc(s,&[d[j]],b,dst,pool);
            }
        }
    };
    let narrow=batch && p.c_p==0x1000003d1 && p.n==256 && m_x+width<=p.n && m_x>=64;
    if narrow {
        let work=&pool[1..];
        // Translate the constant on the low 33+a digits. A single
        // common dirty add handles every carry above that interval.
        let (low,high)=x_reg.split_at(33);
        let word=&pool[..high.len()];
        let tap=word[0];
        let bias=|s: &mut Emit| {
            for &q in high { s.cx(tap,q); }
            s.sub_mod(word,high);
            for a in a_start..eff_la {
                let z=[&acc_all[width-a..],low,&[tap]].concat();
                s.xs(&a_reg[..a]);
                let cc=[en_ctrls,&a_reg[..=a]].concat();
                s.cadd_const_naf(&cc,&z,&p.c_naf,work);
                s.xs(&a_reg[..a]);
            }
            s.add_mod(word,high);
            // Lower field is unchanged by remaining term selection.
            // Undo each carry using the post-addition comparison.
            for a in a_start..eff_la {
                let z=[&acc_all[width-a..],low].concat();
                s.xs(&a_reg[..a]);
                let cc=[en_ctrls,&a_reg[..=a]].concat();
                s.zero_test(&cc,&z[32..],tap,work);
                let top=|t: &mut Emit| {
                    t.zero_test(&[&cc[..],&z[32..]].concat(),&z[10..32],td,work);
                };
                let small=|t: &mut Emit| {
                    t.cx(td,tap);
                    t.mcx_dirty(&[&[td][..],&z[6..10]].concat(),tap,work);
                    t.xs(&z[4..6]);
                    t.mcx_dirty(&[&[td][..],&z[4..10]].concat(),tap,work);
                    t.xs(&z[4..6]);
                    t.xs(&z[..4]);
                    t.x(z[5]);
                    t.mcx_dirty(&[&[td][..],&z[..10]].concat(),tap,work);
                    t.x(z[5]);
                    t.xs(&z[..4]);
                };
                small(s); top(s); small(s); top(s);
                s.xs(&a_reg[..a]);
            }
            for &q in high { s.cx(tap,q); }
        };
        if mode==2 { bias(e); } else { e.reverse(bias); }
    }

    let prefix=narrow && b_reg.len()<=m_x && eff_la==20 && en_ctrls.len()==2
        && b_reg.len()>eff_la && pool.len()>=97;
    if prefix {
        // Put the residue into a borrowed word with one extra carry bit.
        // One correction by B then serves every possible valuation.
        let flag=pool[pool.len()-1];
        let work=&pool[..pool.len()-1];
        let offset_add=|s: &mut Emit| {
            offset_prefix(s,en_ctrls,a_reg,b_reg,c_init_u64,a_start.max(1),d,flag,work);
        };
        let flip=|s: &mut Emit| { for &q in x_reg { s.cx(flag,q); } };
        let high=|s: &mut Emit| {
            if mode==0 { csub_asym_dirty_mc(s,&[flag],b_reg,x_reg,work); }
            else { cadd_asym_dirty_mc(s,&[flag],b_reg,x_reg,work); }
        };
        flip(e);
        e.reverse(high);
        offset_add(e);
        high(e);
        e.reverse(offset_add);
        flip(e);
        e.reverse(product);
        offset_add(e);
        product(e);
        e.reverse(offset_add);
    } else {
    if batch { e.reverse(product); }
    for a in a_start..eff_la {
        let (acc,d_s4) = if batch { (&acc_all[width-a..],pool) } else { d_work.split_at(a) };
        let digit = if batch { &d[width-a..] } else { &[] };
        let mut q_reg = Vec::with_capacity(m_x + a);
        q_reg.extend_from_slice(acc);
        q_reg.extend_from_slice(x_reg);
        let w_q = q_reg.len();
        let mut d_mcx = Vec::with_capacity(d_s4.len() + w_q);
        d_mcx.extend_from_slice(d_s4);
        d_mcx.extend_from_slice(&q_reg);

        for &q in q_reg.iter().chain(digit) { e.cx(td,q); }
        toggle_pred_a(e, a, None, td, &d_mcx);
        for &q in q_reg.iter().chain(digit) { e.cx(td,q); }

        let apply_u2 = |e: &mut Emit| {
            if a > 0 {
                apply_v_odd_div_a(e, b_reg, &a_reg[..a], c_init_u64, d_s4, false);
            }
            // Constant part of `Q - M(B, s)`:
            //   mode 0 (`M = P - B*s`): `Q - M = Q - P + B*s` -> `+ c_p (- 2^n)` and `+ B*s`
            //   mode 1 (`M = P + B*s`): `Q - M = Q - P - B*s` -> `+ c_p (- 2^n)` and `- B*s`
            //   mode 2 (`M = -P + B*s`): `Q - M = Q + P - B*s` -> `- c_p (+ 2^n)` and `- B*s`
            if !narrow && mode == 2 {
                e.csub_const_naf(&[td], &q_reg, &p.c_naf, d_s4);
                if w_q > p.n {
                    e.cinc_dirty(&[td], &q_reg[p.n..], d_s4);
                }
            } else if !narrow {
                e.cadd_const_naf(&[td], &q_reg, &p.c_naf, d_s4);
                if w_q > p.n {
                    e.cdec_dirty(&[td], &q_reg[p.n..], d_s4);
                }
            }
            if !batch {
                for j in 0..a {
                    let dst = &q_reg[j..];
                    let b = &b_reg[..b_reg.len().min(dst.len())];
                    if mode == 0 {
                        cadd_asym_dirty_mc(e,&[td,a_reg[j]],b,dst,d_s4);
                    } else {
                        csub_asym_dirty_mc(e,&[td,a_reg[j]],b,dst,d_s4);
                    }
                }
            } else if a > 0 {
                // D -= s. Each underflow requires X -= sign*B.
                // The midpoint exposes a dirty borrow, so echo the
                // reflection against the original loan on both sides.
                let flag = pool[0];
                let work = &pool[1..];
                let complement = |s: &mut Emit| {
                    for &q in x_reg { s.cx(flag,q); }
                };
                let add = |s: &mut Emit| {
                    let b = &b_reg[..b_reg.len().min(m_x)];
                    if mode == 0 {
                        csub_asym_dirty_mc(s,&[flag],b,x_reg,work);
                    } else {
                        cadd_asym_dirty_mc(s,&[flag],b,x_reg,work);
                    }
                };
                complement(e);
                e.csub_cout_with_mid(&[td],&a_reg[..a],digit,flag,work,|s| {
                    complement(s);
                    add(s);
                    complement(s);
                });
                add(e);
                complement(e);
            }
            for &q in q_reg.iter().chain(digit) { e.cx(td,q); }
            if a > 0 {
                apply_v_odd_div_a(e, b_reg, &a_reg[..a], c_init_u64, d_s4, true);
            }
        };

        apply_u2(e);
        toggle_pred_a(e, a, None, td, &d_mcx);
        apply_u2(e);
    }

    if batch {
        product(e);
        // Undo only the D translation, leaving Q untouched.
        e.reverse(|s| {
            for a in a_start.max(1)..eff_la {
                let digit = &d[width-a..];
                for &q in digit { s.cx(td,q); }
                toggle_pred_a(s,a,None,td,pool);
                for &q in digit { s.cx(td,q); }
                let reflect = |s: &mut Emit| {
                    apply_v_odd_div_a(s,b_reg,&a_reg[..a],c_init_u64,pool,false);
                    s.csub_mod(&[td],&a_reg[..a],digit,pool);
                    for &q in digit { s.cx(td,q); }
                    apply_v_odd_div_a(s,b_reg,&a_reg[..a],c_init_u64,pool,true);
                };
                reflect(s);
                toggle_pred_a(s,a,None,td,pool);
                reflect(s);
            }
        });
    }

    }
    if eff_la<=24 && la>eff_la && 2*(la+1-eff_la)>=m_x && dpool.len()>=m_x+eff_la+en_ctrls.len()+8 {
        e.reverse(|s| marker_product(s,en_ctrls,x_reg,a_reg,a_start,eff_la,&dpool,None,false,a_msb_one));
        return;
    }
    assert!(!a_msb_one, "branch1_0h_ex: a_msb_one requires marker_product fast path");
    // Step 5. Encode a group of shifts in the known low zero bits.
    // The image test includes the wrapped high zeros, so even arbitrary
    // off-sector inputs are classified exactly, then restored.
    let mut next = a_start;
    while next < eff_la {
        let a = next;
        let span = (eff_la - a).min(1usize << a.min(3));
        next += span;
        let a_odd = &a_reg[a..la];
        if a_odd.len() <= 1 { continue; }
        let nb = ceil_log2(span);
        let tag = &a_reg[a-nb..a];
        if nb > 0 { e.ctz_and_norm_right(&[], a_odd, tag, &dpool); }
        let select = |e: &mut Emit, bit: u16, loans: &[u16]| {
            let mut cc = en_ctrls.to_vec();
            cc.extend_from_slice(&a_reg[..a]);
            cc.push(a_odd[0]);
            cc.push(bit);
            e.xs(&a_reg[..a]);
            for s in 0..span {
                if s > 0 {
                    let q = a_reg[la-s];
                    e.x(q);
                    cc.push(q);
                }
                for (i,&q) in tag.iter().enumerate() {
                    if (s >> i) & 1 != 0 { e.x(q); }
                }
                e.mcx_dirty(&cc, td, loans);
                for (i,&q) in tag.iter().enumerate() {
                    if (s >> i) & 1 != 0 { e.x(q); }
                }
            }
            e.xs(&a_reg[la+1-span..]);
            e.xs(&a_reg[..a]);
        };
        for i in 0..m_x - 1 {
            let dst = &x_reg[i + 1..m_x];
            let use_a = (a_odd.len() - 1).min(dst.len());
            if use_a == 0 {
                continue;
            }
            let src = &a_odd[1..1 + use_a];
            if dst.len() + span <= a_odd.len() && d_work.len() >= en_ctrls.len()+a+span+2 {
                e.reverse(|s| echo_row(s, src, dst, td, |t| {
                    image_toggle(t,en_ctrls,&a_reg[..a-nb],tag,&a_reg[la+1-span..],
                                 a_odd[0],x_reg[i],td,d_work);
                }));
                continue;
            }
            if dst.len() == 1 && nb == 0 {
                let mut d_mcx = Vec::with_capacity(dpool.len() + i);
                d_mcx.extend_from_slice(&dpool);
                d_mcx.extend_from_slice(&x_reg[..i]);
                e.xs(&a_reg[..a]);
                let mut cc = Vec::with_capacity(en_ctrls.len() + a + 3);
                cc.extend_from_slice(en_ctrls);
                cc.extend_from_slice(&a_reg[..a]);
                cc.push(a_reg[a]);
                cc.push(x_reg[i]);
                cc.push(src[0]);
                e.mcx_dirty(&cc, dst[0], &d_mcx);
                e.xs(&a_reg[..a]);
            } else {
                let mut d_mcx = Vec::with_capacity(d_work.len() + dst.len());
                d_mcx.extend_from_slice(d_work);
                d_mcx.extend_from_slice(dst);
                for &q in dst {
                    e.cx(td, q);
                }
                let stacked = d_work.len() >= en_ctrls.len()+a+span+2;
                let pick = |s: &mut Emit| {
                    if stacked {
                        image_toggle(s,en_ctrls,&a_reg[..a-nb],tag,&a_reg[la+1-span..],
                                     a_odd[0],x_reg[i],td,d_work);
                    } else { select(s, x_reg[i], &d_mcx); }
                };
                pick(e);
                for &q in dst {
                    e.cx(td, q);
                }
                cadd_asym_dirty_mc(e, &[td], src, dst, d_work);
                for &q in dst {
                    e.cx(td, q);
                }
                e.reverse(pick);
                cadd_asym_dirty_mc(e, &[td], src, dst, d_work);
                for &q in dst {
                    e.cx(td, q);
                }
            }
        }
        if nb > 0 { e.un_ctz_and_norm_right(&[], a_odd, tag, &dpool); }
    }
}

// XOR enabled zero-prefix predicates into arbitrary destinations.
// The linear carry propagation sends a unit at wire zero to a prefix.
fn zero_vector(e:&mut Emit,cc:&[u16],a:&[u16],out:&[u16],onehot:bool,d:&[u16]) {
    assert_eq!(out.len(),a.len()+1);
    let basis=|s:&mut Emit| {
        for (i,&q) in a.iter().enumerate() {
            s.x(q);
            s.ccx(q,out[i],out[i+1]);
            s.x(q);
        }
        if onehot {
            for i in 0..a.len() { s.cx(out[i+1],out[i]); }
        }
    };
    e.reverse(basis);
    e.mcx_dirty(cc,out[0],d);
    basis(e);
}

// Add or subtract one bit of K shifted by 19-v. A selector flips
// a single bit in a borrowed addend. Reflect the destination around
// the difference when that bit was originally one.
fn tail_bias(e:&mut Emit,g:u16,u:&[u16],low:&[u16],x:&[u16],pool:&[u16]) {
    let z=[low,x].concat();
    for (j,neg) in [(32,false),(10,false),(6,true),(4,false),(0,false)] {
        let dst=&z[j..];
        let (word,d)=pool.split_at(dst.len());
        let chosen:Vec<_>=word[..20].iter().rev().copied().collect();
        let read=|s:&mut Emit| {
            let (bank,work)=d.split_at(20);
            for &q in &dst[1..] { s.cx(dst[0],q); }
            for _ in 0..2 {
                for i in 0..20 { s.ccx(bank[i],chosen[i],dst[0]); }
                zero_vector(s,&[g],&u[..19],bank,true,work);
            }
            for &q in &dst[1..] { s.cx(dst[0],q); }
        };
        let run=|s:&mut Emit| {
            read(s);
            s.sub_mod(word,dst);
            zero_vector(s,&[g],&u[..19],&chosen,true,d);
            s.add_mod(word,dst);
            zero_vector(s,&[g],&u[..19],&chosen,true,d);
            read(s);
        };
        if neg {run(e);} else {e.reverse(run);}
    }
}

// Expose the high part of a word whose low v digits solve
// odd*X = -K mod 2^v. Inverse on the output branch, including sign.
fn peel_tail(e:&mut Emit, g:u16, x:&[u16], a:&[u16], odd:&[u16],
             sign:bool, d:&[u16], even:bool, flag:Option<u16>) {
    let cap=20;
    let w=cap-1;
    let cc=if even { vec![g] } else { vec![g,odd[0]] };
    let (mask,work)=d.split_at(w);
    let pulse=|s:&mut Emit| {
        let wires=[&work[..1],mask].concat();
        zero_vector(s,&cc,&a[..w],&wires,false,&work[1..]);
        s.mcx_dirty(&cc,work[0],&work[1..]);
    };
    let read=|s:&mut Emit| {
        let z=&a[..w];
        apply_v_odd_div_a(s,odd,z,0u64.wrapping_sub(0x1000003d1),work,false);
        for i in 0..w { s.ccx(mask[i],z[i],x[i]); }
        apply_v_odd_div_a(s,odd,z,0u64.wrapping_sub(0x1000003d1),work,true);
    };
    read(e);
    pulse(e);
    read(e);
    e.reverse(pulse);
    for j in 0..5 {
        let h=1<<j;
        let gate=|s:&mut Emit,q:u16| {
            let wires=&work[..cap];
            for _ in 0..2 {
                for i in (h..cap).step_by(h) { s.cx(wires[i],q); }
                zero_vector(s,&cc,&a[..w],wires,false,&work[cap..]);
            }
        };
        if let Some(t)=flag {
            gate(e,t);
            e.crot_right(&[t],x,h,d);
            gate(e,t);
        } else {
            let t=mask[0];
            for r in [x.len()-1,x.len()-1-h] {
                let pairs:Vec<_>=(0..x.len()).map(|i|(i,(r+x.len()-i)%x.len())).filter(|&(i,j)|i<j).collect();
                for &(i,j) in &pairs { e.cx(x[i],x[j]); }
                for _ in 0..2 {
                    for &(i,j) in &pairs { e.ccx(t,x[j],x[i]); }
                    gate(e,t);
                }
                for &(i,j) in &pairs { e.cx(x[i],x[j]); }
            }
        }
    }
    if sign {
        for v in 1..cap {
            e.xs(&a[..v]);
            let ctrl=[&cc[..],&a[..=v],&[x[x.len()-v-1]]].concat();
            let hi=&x[x.len()-v..];
            for &q in &hi[1..] { e.cx(hi[0],q); }
            e.mcx_dirty(&ctrl,hi[0],d);
            for &q in &hi[1..] { e.cx(hi[0],q); }
            e.xs(&a[..v]);
        }
    }
}

// Strip the constrained residue, multiply by the odd part of B,
// reflect at (-K - F*s)/2^v, then divide by the odd part of A.
// F is the unshifted odd operand. The conjugate peel installs
// the output residue and removes its high extension.
// A holds the member to normalize, B the odd member with B[0]
// reserved for the original parity. At a positive valuation the
// first one moves to the high end, below the reversed zero prefix.
fn pack_member(s:&mut Emit, a:&[u16], flag:Option<u16>, pool:&[u16]) {
    let n=a.len();
    if n>80 {
        // l = min(1 + number of low zeros, 20). Rotate the long
        // suffix first, then put its first l bits at the front of
        // the last twenty slots for the short packing network.
        let (t,d)=(flag.unwrap_or(pool[0]),&pool[1..]);
        let rotate=|s:&mut Emit,r:&[u16],left:bool| {
            for bit in 0..5 {
                let h=1<<bit;
                let pulse=|s:&mut Emit| {
                    let bank=&d[..20];
                    let read=|s:&mut Emit| {
                        for j in (h..=20).step_by(h) { s.cx(bank[j-1],t); }
                    };
                    read(s);
                    zero_vector(s,&[],&a[..19],bank,false,&d[20..]);
                    read(s);
                };
                if flag.is_some() {
                    pulse(s);
                    if left {s.crot_left(&[t],r,h,d);} else {s.crot_right(&[t],r,h,d);}
                    s.reverse(pulse);
                } else {
                    let m=r.len();
                    let shift=if left {h}else{m-h};
                    for axis in [m-1,shift-1] {
                        let reflect=|s:&mut Emit| {
                            for i in 0..m {
                                let j=(m+axis-i)%m;
                                if i<j {s.cswap(&[t],r[i],r[j],&[]);}
                            }
                        };
                        reflect(s);
                        pulse(s);
                        reflect(s);
                    }
                }
            }
        };
        rotate(s,&a[20..],false);
        rotate(s,&a[n-20..],true);
        pack_member(s,&[&a[..20],&a[n-20..]].concat(),flag,pool);
        return;
    }
    for j in 0..20 {
        let top=&a[n-j..];
        if let Some(t)=flag.filter(|_| j>1) {
            s.mcx_dirty(top,t,pool);
            s.crot_right(&[t],&a[..n-j],1,pool);
            s.mcx_dirty(top,t,pool);
        } else { s.crot_right(top,&a[..n-j],1,pool); }
        s.x(a[n-j-1]);
    }
    s.xs(&a[n-20..]);
}

fn member_product(e:&mut Emit, g:u16, x:&[u16], a:&[u16], b:&[u16],
                  first:bool, flag:Option<u16>, pool:&[u16]) {
    let c=a.len().min(b.len());
    let z=&a[..c];
    let p=b[0];
    // p selects the odd member. The other product reverses that choice.
    if !first { e.x(p); }
    let swap=|s:&mut Emit| {
        for j in 0..c-1 { s.cswap(&[p],z[j],b[j+1],pool); }
    };
    swap(e);
    let extra=if first {b.get(c)}else{a.get(c)};
    let low=c-20;
    let m=x.len();
    let (td,d)=(flag.unwrap_or(pool[0]),&pool[1..]);
    let column=|s:&mut Emit,src:&[u16],dst:&[u16],td:u16,toggle:&dyn Fn(&mut Emit)|{
        if flag.is_some(){
            toggle(s);
            s.cadd_mod(&[td],src,dst,d);
            s.reverse(toggle);
        }else{
            echo_row(s,src,dst,td,toggle);
        }
    };
    let columns=|s:&mut Emit| {
        for j in low..c-1 {
            // Drop the marker when using the packed member, unless
            // the longer selected operand supplies a one above it.
            column(s,&x[..m-j-1],&x[j+1..],td,&|t| {
                t.ccx(g,z[j],td);
                t.x(p);
                let cc=[&[g,z[j],p][..],extra.copied().as_slice()].concat();
                if let Some(&v)=extra { t.x(v); }
                prefix_echo(t,&cc,&z[j+1..],td,d);
                if let Some(&v)=extra { t.x(v); }
                t.x(p);
            });
        }
        if let Some(&v)=extra {
            // The highest column is present for the odd member or
            // a packed member of valuation zero.
            column(s,&x[..m-c],&x[c..],td,&|t| {
                t.ccx(g,v,td);
                t.x(p);
                t.x(z[c-1]);
                t.mcx_dirty(&[g,v,p,z[c-1]],td,d);
                t.x(z[c-1]);
                t.x(p);
            });
        }
    };
    if let Some(f)=flag {
        // No marker padding is needed when the source fills the
        // destination. Split before touching a pending selector.
        let split=m-low;
        let spare=[f,pool[split]];
        let pad=&pool[..split];
        let emit=|s:&mut Emit,src:&[u16],dst:&[u16],off:usize,rows:usize|{
            signed_rows(s,src,dst,rows,&spare,&[],|t,i,q|t.ccx(g,x[off+i],q));
        };
        emit(e,&z[..low],&x[split..],split,low-1);
        columns(e);
        e.reverse(|s|emit(s,pad,&x[low..],0,split-1));
        emit(e,&[&z[..low],pad].concat(),x,0,split);
    } else {
        loan_rows(e,&z[..low],x,pool,|s,i,q,_|s.ccx(g,x[i],q),columns);
    }
    e.reverse(swap);
    if !first { e.x(p); }
}


fn tail_field(e:&mut Emit,g:u16,x:&[u16],a:&[u16],b:&[u16],pool:&[u16],
              sign:bool,plus:bool,flag:Option<u16>) {
    tail_field_mode(e,g,x,a,b,pool,sign,plus,flag,g);
}

// The dynamic plus predicate implies the division enable.
fn tail_field_mode(e:&mut Emit,g:u16,x:&[u16],a:&[u16],b:&[u16],pool:&[u16],
                   sign:bool,plus:bool,flag:Option<u16>,positive:u16) {
    let w=19;
    let cap=20;
    let m=x.len();
    if plus { e.cneg_mod(&[positive],x,pool); }
    peel_tail(e,g,x,a,b,false,pool,false,flag);
    if plus {
        let targets:Vec<_>=pool[..1].iter().chain(x[m-w..].iter().rev()).copied().collect();
        zero_vector(e,&[positive,b[0]],&a[..w],&targets,false,&pool[1..]);
        e.ccx(positive,b[0],pool[0]);
    }
    let swap=|s:&mut Emit| {
        s.x(b[0]);
        s.cx(b[0],a[0]);
        for (&u,&v) in a[1..].iter().zip(&b[1..]) { s.cswap(&[b[0]],u,v,pool); }
        s.x(b[0]);
    };
    swap(e);
    let common=a.len().min(b.len());
    pack_member(e,&a[..common],flag,pool);
    member_product(e,g,x,a,b,true,flag,pool);
    let marker:Vec<_>=a[..common].iter().rev().take(cap).copied().collect();
    let u=&marker[..];
    let high=if a.len()>b.len(){Some(a[common])}else{b.get(common).copied()};
    let f=[&u[..1],&b[1..common]].concat();
    // The low bank starts dirty. Product and bias together change
    // its containing word by a multiple of 2^w, restoring every bit.
    let (low,rest)=pool.split_at(w);
    let (digit,rest)=rest.split_at(w);
    let (slot,work)=rest.split_first().unwrap();
    let carry=flag.unwrap_or(*slot);
    let z=[low,x].concat();
    let apply=|s:&mut Emit| {
        offset_prefix(s,&[g],u,&f,0u64.wrapping_sub(0x1000003d1),1,digit,carry,work);
    };
    // For positive v, !u[0] is the implicit one. At v=0 the
    // two products cancel for any value of the low factor bit.
    let product=|s:&mut Emit| {
        let rows=|t:&mut Emit,a:&[u16],dst:&[u16]| {
            let h=&a[1..];
            for j in w..dst.len() { t.cx(h[j-w],dst[j]); }
            for i in (1..h.len()).rev() { t.cx(h[i-1],h[i]); }
            for j in (0..w).rev() { reflected_row(t,a,&dst[j..],digit[j]); }
            for i in 1..h.len() { t.cx(h[i-1],h[i]); }
            for j in 0..dst.len() { t.cx(h[j],dst[j]); }
        };
        let pad=&work[..z.len()+1-common];
        s.x(u[0]);
        rows(s,&[&f[..],pad].concat(),&z);
        s.reverse(|t|rows(t,pad,&z[common..]));
        s.x(u[0]);
        if let Some(q)=high {
            if a.len()>b.len(){s.x(b[0]);}
            cadd_asym_dirty_mc(s,&[q,b[0]],digit,&z[common..],work);
            if a.len()>b.len(){s.x(b[0]);}
        }
    };
    let wrap=|s:&mut Emit| {
        s.x(u[0]);
        cadd_asym_dirty_mc(s,&[carry],&f,x,work);
        s.x(u[0]);
        if let Some(q)=high {
            if a.len()>b.len(){s.x(b[0]);}
            s.cinc_dirty(&[q,b[0],carry],&x[common..],work);
            if a.len()>b.len(){s.x(b[0]);}
        }
    };
    e.cneg_mod(&[g],x,pool);
    let flip=|s:&mut Emit| { for &q in x { s.cx(carry,q); } };
    // A clean carry can be read during the product. For a dirty
    // carry isolate its change with two reflected observations.
    if flag.is_none() {
        flip(e);
        wrap(e);
        apply(e);
        e.reverse(wrap);
        e.reverse(apply);
        flip(e);
    }
    product(e);
    apply(e);
    if flag.is_some() { e.reverse(wrap); }
    e.reverse(product);
    e.reverse(apply);
    tail_bias(e,g,u,low,x,work);
    e.reverse(|s| member_product(s,g,x,a,b,false,flag,pool));
    e.reverse(|s| pack_member(s,&a[..common],flag,pool));
    e.reverse(swap);
    e.reverse(|s| peel_tail(s,g,x,b,a,sign,pool,true,flag));
}

/// Complete ZERO-CLEAN-HELPER `case123_0h` (`0` clean helpers, `0` `Hmr`, `0` QROM)!
/// Maps `x_reg: X -> Y` controlled on `all(en_ctrls)`, solving:
/// - `always_add == false`: `A * Y + B * X = P` (`Y` signed 2's-complement if `sign_cleanup == true`, else unsigned)
/// - `always_add == true`:  `A * Y - B * X = P` (`sign_cleanup == false`)
/// Exact for all `ctz(A) < ctz_cap` (Branch 1, `B` odd) and `1 <= ctz(B) < ctz_cap` (Branch 2, `A` odd).
#[allow(clippy::too_many_arguments)]
pub fn case123_0h(
    e: &mut Emit,
    p: &WalkParams,
    en_ctrls: &[u16],
    x_reg: &[u16],
    a_reg: &[u16],
    b_reg: &[u16],
    dirty: &[u16],
    sign_cleanup: bool,
    always_add: bool,
    ctz_cap: usize,
) {
    assert!(!(sign_cleanup && always_add), "case123_0h: sign_cleanup only supported with always_add=false");
    if p.n==256 && p.c_p==0x1000003d1 && ctz_cap==20 && en_ctrls.len()==1
        && (129..=130).contains(&x_reg.len()) && (127..=128).contains(&a_reg.len())
        && (127..=128).contains(&b_reg.len()) && dirty.len()>=210 {
        tail_field(e,en_ctrls[0],x_reg,a_reg,b_reg,dirty,sign_cleanup,always_add,None);
        return;
    }
    // Branch 1 (`B` odd, `a in 0..eff_la`):
    let mut en_b1 = Vec::with_capacity(en_ctrls.len() + 1);
    en_b1.extend_from_slice(en_ctrls);
    en_b1.push(b_reg[0]);
    let mode_b1 = if always_add { 1 } else { 0 };
    branch1_0h(e, p, &en_b1, x_reg, a_reg, b_reg, dirty, mode_b1, 0, ctz_cap, false);

    // Branch 2 (`A` odd, `B` even, `b in 1..eff_lb`): exact adjoint of Branch 1 with `A <-> B`!
    let mut en_b2 = Vec::with_capacity(en_ctrls.len() + 1);
    en_b2.extend_from_slice(en_ctrls);
    en_b2.push(a_reg[0]);
    let mode_b2 = if always_add { 2 } else { 0 };
    e.reverse(|sub| {
        branch1_0h(sub, p, &en_b2, x_reg, b_reg, a_reg, dirty, mode_b2, 1, ctz_cap, sign_cleanup);
    });
}

// =================================================================================================
// `Q = 624` (`max_q <= 623`) CANONICAL `H = 2` WALK LAYOUT & `k = 127 (2h)` ENGINE!
// Option A, Q623. At k=124,125,126,127 there are 4,3,2,1 helpers.
// V[126]=500 and V[127]=501 are data at the last level.
// Paired argument retained for ABI compatibility. Repeated q499 denotes
// a single helper and is dispatched before generating any paired gates.
pub const H2_LANES_624: [u16; 2] = [499, 499];
pub const SIG_LANE_624: u16 = 502;
pub const V_LANES_E19_624: [u16; 128] = [
    493, 494, 495, 496, 497, 498,
    503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518,
    519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534,
    535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550,
    551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566,
    567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582,
    583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598,
    599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614,
    615, 616, 617, 618, 619, 620, 621, 622, 500,
    501, // V[127]
];

pub const SYM128_K125_BITS_624: [u16; 4] = [63176, NONE, 63177, 63178];
pub const SYM128_K126_BITS_624: [u16; 4] = [63186, NONE, 63187, 63225];
pub const SYM128_K126_OV_BIT_BASE_624: u16 = 63189; // 19 overflow bits at k126

// R34 Option A. Keep the historical public wrapper names for existing callers.
pub(crate) fn route_params(nv:usize)->WalkParams {
    let mut p=sym128_k127_params_625();
    p.v_lim=nv;
    p.r_lim=256-nv;
    p.p_lanes=(256..493).collect();
    p.v_lanes=V_LANES_E19_624[..nv].to_vec();
    p.sig_lane=502;
    p.h_lanes=[499,NONE,NONE,NONE,NONE];
    p.h_lanes[1..129-nv].copy_from_slice(&V_LANES_E19_624[nv..]);
    p.bit_base=if nv==124 {62556} else {62552};
    p.bit_limit=63998;
    p.scratch_bit=63999;
    p.width=623;
    p.assert_disjoint();
    p
}
pub fn sym128_k127_params_624()->WalkParams {route_params(128)}
pub fn sym128_k126_params_624()->WalkParams {route_params(127)}
pub fn sym128_k125_params_624()->WalkParams {route_params(126)}
pub fn sym128_body_params_624()->WalkParams {route_params(124)}

// Relabel the selected passenger pair to 00. In each other sector the
// controlled network is the identity. A dirty echo adds a third control.
fn sector_body(e:&mut Emit,a:u16,b:u16,g:u16,_j:usize,rows:&[Row],slot:Option<u16>) {
    let mut plain=false;
    for &[op,x,y,z] in rows {
        if op==OP_BIT_STORE0 {
            if x==NONE-1 {plain=!plain;}
            continue;
        }
        assert!(x!=g && y!=g && z!=g);
        if plain {e.push([op,x,y,z]);continue;}
        match op {
            OP_X=>e.cx(g,x),
            OP_CX=>e.ccx(g,x,y),
            OP_CCX|OP_CZ=>{
                let mut q=256;
                while q==x || q==y || q==z || q==g || q==a || q==b {q+=1;}
                for _ in 0..2 {
                    e.ccx(g,x,q);
                    if op==OP_CCX {e.ccx(q,y,z);} else {e.cz_c(q,y,z);}
                }
            }
            OP_HMR=>e.hmr(x,slot.unwrap()),
            OP_Z=>e.cz_c(g,x,slot.unwrap_or(y)),
            _=>panic!("unexpected sector op {op}")
        }
    }
    assert!(!plain);
}
fn sector(e:&mut Emit,a:u16,b:u16,g:u16,j:usize,rows:&[Row],read:bool,slot:Option<u16>) {
    let label=|s:&mut Emit| { if j&1!=0 {s.x(a);} if j&2!=0 {s.x(b);} };
    let flag=|s:&mut Emit| {s.x(a);s.x(b);s.ccx(a,b,g);s.x(a);s.x(b);};
    label(e);
    flag(e);
    sector_body(e,a,b,g,j,rows,slot);
    flag(e);
    if read {
        // Selected output (a,b,g)=(0,y,y) becomes (0,0,y).
        e.x(a);e.ccx(a,g,b);e.x(a);
    }
    label(e);
    if read {e.hmr(g,slot.unwrap());}
}
fn route_pair(p:&WalkParams)->WalkParams {
    let mut v=p.clone();
    v.h_lanes[1]=v.p_lanes.pop().unwrap();
    v.h_lanes[0]=v.p_lanes.pop().unwrap();
    v
}
fn route_forward(e:&mut Emit,p:&WalkParams,d:usize,c:usize){
    assert_eq!((d,c),(19,20));
    let g=p.h_lanes[0];
    let r=&p.r_lanes[..129];
    let t=&p.v_lanes;
    let small=p.t_reg(127);
    let ext=[&small[..],&[t[127]]].concat();
    // 1) T_hat computation: index the 4-sector ov_0/ov_1 Hmr bits by (r[0], r[1]) instead of
    //    passengers! r[0..107] is untouched by emit_compute_t_hat_k127_2h AND is 100% identical
    //    when W2 reaches emit_uncompute_t_hat_k127_2h, making ov_0/ov_1 passenger-independent!
    let mut v_div = p.clone();
    v_div.p_lanes.pop();
    v_div.p_lanes.pop();
    v_div.h_lanes[0] = r[0];
    v_div.h_lanes[1] = r[1];
    let div=e.capture(|s|emit_compute_t_hat_k127_2h(s,&v_div,d,true));
    let mut start=0;
    for (i,row) in div.iter().enumerate(){
        if row[0]==OP_HMR {
            assert_eq!(row[1],r[1]);
            let base = if start==0 {63209} else {63213};
            for j in 0..4 {sector(e,r[0],r[1],g,j,&div[start..i],true,Some(base+j as u16));}
            start=i+1;
        }
    }
    assert_eq!(start,div.len());
    // 2) early_sign (b_sb = 63217): direct 2-pass dirty-echo into clean g -> 1 single Hmr(g, 63217)!
    {
        let high = r[128];
        let q = p.p_lanes[p.p_lanes.len() - 1];
        let d_pool = &p.p_lanes[..p.p_lanes.len() - 1];
        let cut = 127 - d - 9;
        let z = [&t[cut..127], &[high], &r[..128]].concat();
        let top = &z[z.len() - 128..];
        let pass = |s: &mut Emit| {
            s.x(high);
            s.reverse(|u| decode_high(u, &ext, cut, &z, d_pool));
            s.xs(top);
            s.ccx(q, ext[127], g);
            s.mcx_dirty(&[q, ext[127], top[127]], g, d_pool);
            s.clt(&[q, ext[127], top[127]], &top[..127], &ext[..127], g, d_pool);
            s.xs(top);
            decode_high(s, &ext, cut, &z, d_pool);
            s.x(high);
        };
        pass(e);
        e.cx(high, q);
        pass(e);
        e.cx(high, q);
        e.x(high);
        e.csub_mod(&[g], &[&t[..127], &[high]].concat(), &ext, d_pool);
        e.x(high);
        e.hmr(g, 63217);
    }
    // 3) First fire (b_f1 = 63208): single passenger-independent Hmr(g, 63208)!
    e.cx(r[128],g);
    tail_field(e,g,r,&t[..127],&ext,&p.p_lanes,false,false,None);
    for j in 0..127 {e.cswap(&[g],t[j],small[j],&p.p_lanes);}
    e.cx(g,p.sig_lane);
    e.hmr(g,63208);
    // 4) Second fire (b_f2 = 63221): when f2 == 1, T_want = T_old + T_new satisfies
    //    P = T_old*R_new + T_new*R_0 < T_want*2^{129} ==> T_want >= 2^{127} and T_want < 2^{128},
    //    so T_want[127] == 1 == g ALWAYS! Run direct branch1_0h without sector() -> 1 single Hmr(g, 63221)!
    {
        e.cx(r[128], g);
        e.cadd_mod(&[g], &t[..127], &small[..127], &p.p_lanes);
        let mut t2_full = small.clone();
        t2_full.push(g);
        branch1_0h_ex(e, p, &[g, small[0]], r, t, &t2_full, &p.p_lanes, 0, 0, c, false, false);
        e.reverse(|sub| {
            branch1_0h_ex(sub, p, &[g, t[0]], r, &small[..127], t, &p.p_lanes, 0, 1, c, false, true);
        });
        for j in 0..127 { e.cswap(&[g], t[j], small[j], &p.p_lanes); }
        e.cswap(&[g], t[127], r[128], &p.p_lanes);
        e.cx(g, t[127]);
        e.cx(g, p.sig_lane);
        e.hmr(g, 63221);
    }
}
fn route_inverse(e:&mut Emit,p:&WalkParams,d:usize,c:usize,drop_ov:bool){
    assert_eq!((d,c),(19,20));
    let v=route_pair(p);
    let [a,b,..]=v.h_lanes;
    let rows=e.capture(|s|emit_w2_k127_2h_ex(s,&v,d,c,drop_ov));
    for j in 0..4 {sector(e,a,b,p.h_lanes[0],j,&rows,false,None);}
    for bit in (63208..=63217).chain(std::iter::once(63221)) {e.bstore0(bit);}
}


// Preserve the original planner and accumulator widths at the spare-lane boundaries.
fn route_body(e:&mut Emit,p:&WalkParams,k:usize,cfg:WalkConfig,back:bool) {
    let fast=k>=2 && k<=if back {cfg.k_fast_w2} else {cfg.k_fast_w1};
    let mut v=p.clone();
    let g=v.v_lanes.pop().unwrap();
    let b=v.p_lanes.pop().unwrap();
    let a=v.p_lanes.pop().unwrap();
    v.v_lanes.extend([a,b]);
    v.v_lim=125;
    v.r_lim=131;
    v.bit_base=62555;
    let plan=|q:&WalkParams| if fast {
        if is_direct_qwant(q,k,cfg) {bucket_plan_qwant(q,k,cfg.d_cap)} else {bucket_plan(q,k,cfg.d_cap)}
    } else {bucket_plan_band_c(q,k,cfg.d_cap_c_for(q,k),q.v_lim-1-k)};
    let bucket_change=if k==1 {false} else {
        let old=plan(&v);
        (cfg.k_fast_w2>=103 && matches!(k,104|105))
        || old!=plan(p) || old.iter().any(|z|match *z {
            DBucket::QhiRange{d_lo,d_hi,w}=>{
                let span=d_hi-d_lo+1;
                let pad=if fast {3} else {2};
                let need=span+1+(w+pad).saturating_sub(d_lo+1)+ceil_log2(span)+2;
                124-k+(if fast {1} else {2})==need+w
            },_=>false
        })
    };
    let level=|s:&mut Emit,q:&WalkParams|match (fast,back) {
        (true,false)=>emit_w1_level_fast(s,q,k,cfg),
        (true,true)=>emit_w2_level_fast(s,q,k,cfg),
        (false,false)=>emit_w1_level_exact(s,q,k,cfg),
        (false,true)=>emit_w2_level_exact(s,q,k,cfg),
    };
    if !bucket_change && !(fast && k>=83) {return level(e,p);}
    // Only run the enlarged workspace for precision-sensitive stages.
    if fast {
        let marked=|q:&WalkParams| {
            let mut marks=Vec::new();
            let rows=e.capture(|s| if back {
                emit_w2_level_fast_marked(s,q,k,cfg,Some(&mut marks))
            } else {
                emit_w1_level_fast_marked(s,q,k,cfg,Some(&mut marks))
            });
            (rows,marks)
        };
        let (wide,wm)=marked(&v);
        let (native,nm)=marked(p);
        let (mut l,mut r)=(0,0);
        assert_eq!(wm.len(),nm.len());
        for ((name,i),(other,j)) in wm.into_iter().zip(nm) {
            assert_eq!(name,other);
            let use_wide=match name {
                "S1_That"|"S5_Bkt"|"S6_RevThat"=>bucket_change,
                "S1_G2G1"=>k>=83,
                "S23_MacAdj"|"S6_Mac"=>k>=84,
                "S234_C123H"=>k>=86,
                "S2_Replace"|"S4_C123"|"S5_Fin"=>false,
                _=>unreachable!()
            };
            if use_wide {route_segment(e,a,b,g,&wide[l..i]);}
            else {for &row in &native[r..j] {e.push(row);}}
            (l,r)=(i,j);
        }
        assert_eq!((l,r),(wide.len(),native.len()));
        return;
    }
    if !back {
        // Exact W1: ONLY emit_compute_t_hat_exact depends on bucket_plan_band_c(&v)!
        let d_cap_k = cfg.d_cap_c_for(&v, k);
        let wide_that = e.capture(|s| emit_compute_t_hat_exact(s, &v, k, d_cap_k, v.h_lanes[3], true, &v.h_lanes));
        route_segment(e, a, b, g, &wide_that);
        emit_w1_level_exact_tail(e, p, k, cfg);
        return;
    }
    if !(cfg.k_fast_w2 >= 103 && matches!(k, 104 | 105)) {
        // Exact W2: Steps A+B+C are 100% exact (independent of bucket_plan_band_c); only Steps D+E need &v!
        let mut nm = Vec::new();
        let native = e.capture(|s| emit_w2_level_exact_marked(s, p, k, cfg, Some(&mut nm)));
        let n_abc = nm.iter().find(|&&(name, _)| name == "Exact_ABC").unwrap().1;
        for &row in &native[..n_abc] { e.push(row); }
        let mut wm = Vec::new();
        let wide = e.capture(|s| emit_w2_level_exact_marked(s, &v, k, cfg, Some(&mut wm)));
        let w_abc = wm.iter().find(|&&(name, _)| name == "Exact_ABC").unwrap().1;
        route_segment(e, a, b, g, &wide[w_abc..]);
        return;
    }
    let rows=e.capture(|s|level(s,&v));
    route_segment(e,a,b,g,&rows);
}
fn route_segment(e:&mut Emit,a:u16,b:u16,g:u16,rows:&[Row]) {
    let is_plain=|r:&Row| r[0]==OP_BIT_STORE0 && r[1]==NONE-1;
    let mut start=0;
    for i in 0..=rows.len() {
        if i<rows.len() && (matches!(rows[i][0],OP_CCX|OP_X|OP_CX) || is_plain(&rows[i])) {continue;}
        let part=&rows[start..i];
        let touches=|r:&Row| !is_plain(r) && (r[1..].contains(&a)||r[1..].contains(&b));
        if let Some(lo0)=part.iter().position(touches) {
            let mut hi=part.iter().rposition(touches).unwrap()+1;
            let mut depth=false;
            let mut lo=0usize;
            for idx in 0..=lo0 {
                if !depth { lo=idx; }
                if idx<part.len() && is_plain(&part[idx]) { depth=!depth; }
            }
            let mut bal=false;
            for idx in lo..hi {
                if is_plain(&part[idx]) { bal=!bal; }
            }
            while bal {
                assert!(hi<part.len(), "unbalanced plain marker in route_segment");
                if is_plain(&part[hi]) { bal=!bal; }
                hi+=1;
            }
            for &r in &part[..lo] { if !is_plain(&r) { e.push(r); } }
            for j in 0..4 {sector(e,a,b,g,j,&part[lo..hi],false,None);}
            for &r in &part[hi..] { if !is_plain(&r) { e.push(r); } }
        } else {for &r in part { if !is_plain(&r) { e.push(r); } }}
        if i<rows.len() {
            assert!(!touches(&rows[i]));
            e.push(rows[i]);
        }
        start=i+1;
    }
}
#[allow(clippy::too_many_arguments)]
fn residue_test(e: &mut Emit, en: u16, target: u16, r: &[u16], den: &[u16],
                t: &[u16], top: u16, q: &[u16], first: usize,
                work: &[u16], pool: &[u16], p_hi: u128) {
    residue_digits(e,en,target,r,den,t,top,q,first,work,pool,p_hi,None);
}

#[allow(clippy::too_many_arguments)]
fn residue_digits(e: &mut Emit, en: u16, target: u16, r: &[u16], den: &[u16],
                  t: &[u16], top: u16, q: &[u16], first: usize,
                  work: &[u16], pool: &[u16], p_hi: u128, extra: Option<(u16,u16)>) {
    residue_guarded(e,en,target,r,den,t,top,q,first,work,pool,p_hi,extra,None);
}

fn tail_difference(e:&mut Emit, en:u16, target:u16, r:&[u16], den:&[u16],
                   x:&[u16], end:usize, pool:&[u16]) {
    let k=den.len();
    let fire=r[r.len()-1];
    let bank=[x,&[fire]].concat();
    toggle_en_bucket(e,fire,den,7,end-1,en,pool);
    e.cx(en,fire);
    let run=|s:&mut Emit| tight_window(s,en,&bank,den,7,end,pool);
    run(e);
    for d in 7..end {
        let j=k-d;
        let w=d+4;
        let flag=den[k-1];
        let top=den[j-1];
        let arm=|s:&mut Emit| {
            s.xs(&den[j..k-1]);
            s.mcx_dirty(&[&[en][..],&den[j-1..k-1]].concat(),flag,pool);
            s.xs(&den[j..k-1]);
            s.cx(flag,top);
        };
        arm(e);
        let q:Vec<_>=bank[j..].iter().rev().copied().collect();
        residue_guarded(e,flag,target,&r[r.len()-w..r.len()-1],&den[j-w..j-1],
                        &x[j-w..j],top,&q,0,&den[j..k-1],pool,(1u128<<(2*w-1))-1,None,Some(en));
        e.reverse(arm);
    }
    e.reverse(run);
    e.cx(en,fire);
    toggle_en_bucket(e,fire,den,7,end-1,en,pool);
}

#[allow(clippy::too_many_arguments)]
fn residue_guarded(e: &mut Emit, en: u16, target: u16, r: &[u16], den: &[u16],
                t: &[u16], top: u16, q: &[u16], first: usize,
                work: &[u16], pool: &[u16], p_hi: u128, extra: Option<(u16,u16)>, guard:Option<u16>) {
    let w=t.len();
    let d=w-4;
    let sh=w-3;
    let mut z=t.to_vec();
    if let Some((bit,_))=extra { z.push(bit); }
    z.push(top);
    let hi=&z[sh..];
    let bits=hi.len();
    let mask=(1u64<<bits)-1;
    assert!(d>=1 && work.len()+usize::from(guard.is_some())>=d && q.len()+first==d+2 && den.len()==w-1);
    let run=|s: &mut Emit| {
        // All intermediate digits are observed only through en.
        s.xs(&z);
        let load=|u: &mut Emit, addr: &[u16], n: usize, tab: &[u64]| {
            let (dst,spare)=work.split_at(n);
            latent_table(u,en,addr,dst,tab,spare,pool);
        };
        if w<=9 {
            let tab:Vec<_>=(0..1usize<<(w-1)).map(|i| {
                (1+(p_hi/((1u128<<(w-1))+i as u128)) as u64)&mask
            }).collect();
            if work.len()>=bits {
                load(s,r,bits,&tab);
                s.add_mod(&work[..bits],hi);
            } else {
                for i in 0..bits {
                    let col:Vec<_>=tab.iter().map(|x|(x>>i)&1).collect();
                    load(s,r,1,&col);
                    s.cinc_dirty(&work[..1],&hi[i..],pool);
                    s.reverse(|u|load(u,r,1,&col));
                }
            }
        } else {
            let quad=w>=15;
            let lo=if quad {(2*w-5)/3} else {w/2};
            let seg=w-1-lo;
            let chunk=w-lo-2;
            let cw=if quad {
                let den=(1u128<<(w-1)) as f64;
                let upper=((p_hi as f64)*((1u64<<(2*lo)) as f64)/(den*den*den)).ceil() as u64+2;
                ((64-upper.leading_zeros()) as usize).clamp(1,chunk)
            } else {0};
            let mut pairs=Vec::new();
            if quad {
                for i in 0..lo { for j in i..lo {
                    let shift=2*lo-i-j-usize::from(i!=j);
                    if shift<=cw { pairs.push((i,j,shift)); }
                }}
            }
            let addr=&r[lo..];
            let mut a=vec![]; let mut b=vec![]; let mut c=vec![];
            for i in 0..1<<seg {
                let (x,y,z)=qrom_mac_seg_coeffs(p_hi,w,lo,seg,cw,quad,i,&pairs);
                a.push((x+1)&mask);
                b.push(y^((x+1)&mask));
                c.push(z^y);
            }
            load(s,addr,bits,&a);
            s.add_mod(&work[..bits],hi);
            load(s,addr,lo+1,&b);
            let row=|u: &mut Emit, cc: &[u16], n: usize, shift: usize, sub: bool| {
                rounded_row(u,cc,&work[..n.min(shift+bits)],shift,hi,pool,sub);
            };
            for i in 0..lo { row(s,&[r[i]],lo+1,lo-i,true); }
            if quad {
                load(s,addr,lo+1,&c);
                for (i,j,shift) in pairs {
                    row(s,&[r[i],r[j]][..1+usize::from(i!=j)],cw,shift,false);
                }
            }
        }
        // Subtract D once, then the variable quotient product.
        s.csub_norm_div(&[],den,&z[bits-4..],pool);
        for (i,&digit) in q.iter().enumerate() {
            let dst=&z[i+first..];
            if dst.len()>=w { s.csub_norm_div(&[digit],den,dst,pool); }
            else { s.csub_mod(&[digit],&den[..dst.len()],dst,pool); }
        }
    };
    run(e);
    if let Some((bit,high))=extra {
        // First split the four possible remainders at 2D. Shift the
        // signed result by +/-D and test again in the narrower ring.
        e.cx(en,high);
        e.ccx(en,top,high);
        let adjust=|s: &mut Emit| {
            for &v in &z[..=w] { s.cx(high,v); }
            s.add_cout(&[den,&[en]].concat(),&z[..w],bit);
            for &v in &z[..=w] { s.cx(high,v); }
        };
        adjust(e);
        e.cx(en,target);
        e.ccx(en,bit,target);
        e.reverse(adjust);
    } else if let Some(g)=guard {
        e.ccx(g,en,target);
        e.mcx_dirty(&[g,en,top],target,pool);
    } else {
        e.cx(en,target);
        e.ccx(en,top,target);
    }
    e.reverse(run);
}


// Load one reciprocal, emit the high quotient digits, and repay the
// reciprocal before reusing its workspace for the low digit(s).
#[allow(clippy::too_many_arguments)]
fn quotient_prefix(e: &mut Emit, p: &WalkParams, en: u16, r: &[u16], den: &[u16],
                   t: &[u16], rem: &[u16], q: &[u16], pool: &[u16], ph: u128) {
    let w = t.len();
    let skip = w-2-q.len();
    let (&msb, low) = q.split_last().unwrap();
    let init = |s: &mut Emit| {
        emit_q_hi_into_rem_no_cbit(s,p,en,r,rem,ph,pool,false);
        for (i,&b) in t[w-3..].iter().enumerate() {
            s.cdec_dirty(&[en,b],&rem[i..],pool);
        }
    };
    init(e);
    e.cge_norm_div(&[en],rem,den,msb,pool);
    if !low.is_empty() {
        e.csub_norm_div(&[en,msb],den,rem,pool);
        e.x(t[w-4]);
        signed_digits(e,en,&[&t[w-4..=w-4],rem].concat(),&[den,&[en]].concat(),
                      low,None,Some(&t[skip..]),None,pool);
        e.x(t[w-4]);
        e.cadd_norm_div(&[en,msb],den,rem,pool);
    }
    e.reverse(init);
}

#[allow(clippy::too_many_arguments)]
fn tail_quotient(e: &mut Emit, p: &WalkParams, en: u16, r: &[u16], den: &[u16],
                 t: &[u16], work: &[u16], top: u16, q: &[u16], pool: &[u16], ph: u128) {
    let skip = t.len()-work.len()-1;
    assert!((1..=2).contains(&skip));
    let rem = [work,&[top],&q[..skip]].concat();
    quotient_prefix(e,p,en,r,den,t,&rem,&q[skip..],pool,ph);
    let (spare,extra) = work.split_at(work.len()+1-skip);
    residue_digits(e,en,q[0],r,den,t,top,&q[skip..],skip,spare,pool,ph,
                   extra.first().map(|&b| (b,q[1])));
}


/// Exact `Q = 624` (`max_q <= 623`) `W1` `compute_T_hat` at `k = 127` with one clean helper for the repeated q499 argument.
/// ZERO extra `Hmr`, 100% bit-identical `q_hat` and `T_hat` to `Q = 625` & `Q = 626`!
pub(crate) fn emit_compute_t_hat_k127_2h(e: &mut Emit, p: &WalkParams, d_cap: usize, correct_ov: bool) {
    let k=p.v_lim-1;
    let single=k==127 && p.width==623 && p.p_lanes.len()==235;
    let ov_base=if k==126 {SYM128_K126_OV_BIT_BASE_624} else if single {63209} else {SYM128_K127_OV_BIT_BASE_625};
    let m = p.n - k; // 129
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let tbl_d0 = qhat_k127_d0_table(p);


    let end=d_cap.min(k-1);
    let bundle=p.n==256 && end>6 && end<=20 && correct_ov;
    let limit=if bundle {6} else {end};
    let bank=[&t_ext[..],&[h1]].concat();
    let pool=&p.p_lanes;
    let divide=|s:&mut Emit| {
        toggle_en_bucket(s,r_reg[m-1],t_big,6,end-1,h0,pool);
        tight_window(s,h0,&bank,t_big,6,end,pool);
        toggle_en_bucket(s,r_reg[m-1],t_big,6,end-1,h0,pool);
    };
    let place=|s:&mut Emit,d:usize| {
        let j=k-d;
        let q=[&[r_reg[m-1]][..],&t_big[j..k],&[h1]].concat();
        // q[0] belongs in h1, which itself holds a quotient digit.
        s.cswap(&[h0],q[0],h1,pool);
        for i in 1..d+2 {
            s.cswap(&[h0],if i==d+1 {q[0]} else {q[i]},bank[k+1-i],pool);
        }
    };
    for d in 0..limit {
        let j = k - d;
        let w = d + 4;
        let sr = m - w;
        let st = j - w;
        let sh_q = w - 3;
        let p_hi = p.p_shr_u128(sr + st + sh_q);
        let r_lo = &r_reg[sr..m - 1];
        let t_lo = &t_big[st..j - 1];
        let t_hi = &t_small[st..j];

        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, r_reg[m - 1]], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(r_reg[m - 1]);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        toggle_en_d(e);

        if d == 0 {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);
            let mut addr10 = Vec::with_capacity(10);
            addr10.extend_from_slice(r_lo);
            addr10.extend_from_slice(t_lo);
            addr10.extend_from_slice(t_hi);
            let dpool_0 = make_dirty(&p.p_lanes, &[], &[&[h0, h1, v_k, r_reg[m - 1], t_big[j - 1]], &addr10]);
            gray_qrom_xor_ex(e, h0, &addr10, &[h1, r_reg[m - 1]], &tbl_d0, v_k, true, &[t_big[j - 1]], true, &dpool_0);
            e.cx(h0, t_big[j - 1]);
            // Now `h1 = h0 & q_hat[0]`, `r_reg[128] = q_msb` (when `h0 == 1`, untouched when `h0 == 0`!).
            let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1], p.sig_lane], &t_ext, t_big]);
            e.reverse(|sub| {
                sub.divmod_inplace_norm(&[h0], &t_ext, &t_big[..j - 1], &[h1], None, &dpool_dm);
            });
            let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1], p.sig_lane], &t_ext, &t_big[..j]]);
            e.cadd_cout(&[h0, r_reg[m - 1]], &t_big[..j], &t_ext[1..k+1], h1, &dpool_add);
            e.ccx(h0, h1, r_reg[m - 1]);
            e.x(h1);
            e.cge_norm_div(&[h0, h1], &t_ext[1..k+1], &t_big[..j - 1], r_reg[m - 1], &dpool_add);
            e.x(h1);
            e.cx(h0, r_reg[m - 1]);
            if correct_ov {
                csub_asym_dirty_mc(e, &[h0,h1][usize::from(!single)..], &t_big[..j], &t_ext, &dpool_add);
            }
            if !single { e.hmr(h1, ov_base); }
        } else {
            e.cx(h0, r_reg[m - 1]);
            e.cx(h0, t_big[j - 1]);

            tail_quotient(e,p,h0,r_lo,t_lo,t_hi,&[&t_small[j..k],&[v_k]].concat(),
                          t_big[j-1],&[&[r_reg[m-1]][..],&t_big[j..k],&[h1]].concat(),&p.p_lanes,p_hi);

            // Step D: Restore `t_big[j-1]`, consume `[r_reg[128], t_big[j..k]]` (`d + 1` bits!) into `t_ext`,
            //         restore `r_reg[128]`, add `q_msb * 2^{d+1} * T_old` with `ov_t -> t_big[j]`,
            //         uncompute `h1 = q_msb`, swap `t_big[j] <-> h1`, optional `correct_ov`, `Hmr(h1, b_ov_d)`!
            e.cx(h0, t_big[j - 1]);
            let mut q_lo1 = Vec::with_capacity(d + 1);
            q_lo1.push(r_reg[m - 1]);
            q_lo1.extend_from_slice(&t_big[j..k]);
            let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], &t_ext, t_big, &q_lo1]);
            e.reverse(|sub| {
                sub.divmod_with_leading_one(h0, &t_ext, &t_big[..j], &q_lo1, None, &dpool_dm);
            });
            e.cx(h0, r_reg[m - 1]);

            let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, t_big[j], p.sig_lane], &t_ext, &t_big[..j]]);
            e.cadd_cout(&[h0,h1][usize::from(!single)..], &t_big[..j], &t_ext[d + 1..k+1], t_big[j], &dpool_add);
            e.ccx(h0, t_big[j], h1);
            e.x(t_big[j]);
            e.cge_norm_div(&[h0, t_big[j]], &t_ext[d + 1..k+1], &t_big[..j - 1], h1, &dpool_add);
            e.x(t_big[j]);
            e.cswap(&[h0], t_big[j], h1, &dpool_add);
            if correct_ov {
                csub_asym_dirty_mc(e, &[h0,h1][usize::from(!single)..], &t_big[..j], &t_ext, &dpool_add);
            }
            if !single { e.hmr(h1, ov_base + d as u16); }
        }

        toggle_en_d(e);
    }
    if single { assert!(bundle); e.hmr(h1,ov_base); }
    if bundle {
        for d in 6..end {
            let j = k - d;
            let w = d + 4;
            let sr = m - w;
            let st = j - w;
            let sh_q = w - 3;
            let p_hi = p.p_shr_u128(sr + st + sh_q);
            let r_lo = &r_reg[sr..m - 1];
            let t_lo = &t_big[st..j - 1];
            let t_hi = &t_small[st..j];

            let toggle_en_d = |e: &mut Emit| {
                let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, r_reg[m - 1]], t_big]);
                e.xs(&t_big[j..k]);
                let mut cc = Vec::with_capacity(d + 2);
                cc.push(r_reg[m - 1]);
                cc.push(t_big[j - 1]);
                cc.extend_from_slice(&t_big[j..k]);
                e.mcx_dirty(&cc, h0, &dpool_e);
                e.xs(&t_big[j..k]);
            };
            toggle_en_d(e);
            e.cx(h0,r_reg[m-1]);
            e.cx(h0,t_big[j-1]);
            tail_quotient(e,p,h0,r_lo,t_lo,t_hi,&[&t_small[j..k],&[v_k]].concat(),
                          t_big[j-1],&[&[r_reg[m-1]][..],&t_big[j..k],&[h1]].concat(),pool,p_hi);
            e.cx(h0,t_big[j-1]);
            place(e,d);
            e.cx(h0,r_reg[m-1]);
            toggle_en_d(e);
        }
        e.reverse(divide);
        csub_asym_dirty_mc(e,&[h1],t_big,&t_ext,pool);
        if single { e.hmr(h1,ov_base+1); return; }
        e.cswap(&[],h0,h1,pool);
        for d in 6..end {
            let j=k-d;
            e.xs(&t_big[j..]);
            e.mcx_dirty(&[&[h0][..],&t_big[j-1..]].concat(),h1,pool);
            e.xs(&t_big[j..]);
            e.cx(h1,h0);
            e.hmr(h1,ov_base + d as u16);
        }
    }
}

/// Exact `Q = 624` (`max_q <= 623`) `W2` reverse of `emit_compute_t_hat_k127_2h` starting from
/// `[t_ext, h1 = ov_t] = T_hat_raw`, `h0 = 0`, with one clean helper for the repeated q499 argument.
pub(crate) fn emit_uncompute_t_hat_k127_2h(e: &mut Emit, p: &WalkParams, d_cap: usize, mutant_drop_ov_repay: bool) {
    let k=p.v_lim-1;
    let single=k==127 && p.width==623 && p.p_lanes.len()==235;
    let ov_base=if k==126 {SYM128_K126_OV_BIT_BASE_624} else if single {63209} else {SYM128_K127_OV_BIT_BASE_625};
    let m = p.n - k; // 129
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let tbl_d0 = qhat_k127_d0_table(p);


    let end=d_cap.min(k-1);
    let bundle=p.n==256 && end>6 && end<=20;
    let limit=if bundle {6} else {end};
    let bank=[&t_ext[..],&[h1]].concat();
    let pool=&p.p_lanes;
    let divide=|s:&mut Emit| {
        toggle_en_bucket(s,r_reg[m-1],t_big,6,end-1,h0,pool);
        tight_window(s,h0,&bank,t_big,6,end,pool);
        toggle_en_bucket(s,r_reg[m-1],t_big,6,end-1,h0,pool);
    };
    let place=|s:&mut Emit,d:usize| {
        let j=k-d;
        let q=[&[r_reg[m-1]][..],&t_big[j..k],&[h1]].concat();
        // q[0] belongs in h1, which itself holds a quotient digit.
        s.cswap(&[h0],q[0],h1,pool);
        for i in 1..d+2 {
            s.cswap(&[h0],if i==d+1 {q[0]} else {q[i]},bank[k+1-i],pool);
        }
    };
    if bundle {
        for d in (6..end).rev() {
            let j = k - d;
            let toggle_en_d = |e: &mut Emit| {
                let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1]], t_big]);
                e.xs(&t_big[j..k]);
                let mut cc = Vec::with_capacity(d + 2);
                cc.push(r_reg[m - 1]);
                cc.push(t_big[j - 1]);
                cc.extend_from_slice(&t_big[j..k]);
                e.mcx_dirty(&cc, h0, &dpool_e);
                e.xs(&t_big[j..k]);
            };
            toggle_en_d(e);
            // 1. Repay & clear `b_ov_d` using 1-gate `CZ_c(h0, h1, b_ov_d)` (or r[0..2]-indexed repay in `single` mode!):
            if single {
                if !mutant_drop_ov_repay {
                    let base_r = 63213u16;
                    let (q0, q1) = (r_reg[0], r_reg[1]);
                    let tmp = p.p_lanes[0];
                    let d_rest = &p.p_lanes[1..];
                    for jr in 0..4u16 {
                        if jr & 1 == 0 { e.x(q0); }
                        if jr & 2 == 0 { e.x(q1); }
                        e.mcx_dirty(&[h0, q0, q1], tmp, d_rest);
                        e.cz_c(tmp, h1, base_r + jr);
                        e.mcx_dirty(&[h0, q0, q1], tmp, d_rest);
                        e.cz_c(tmp, h1, base_r + jr);
                        if jr & 2 == 0 { e.x(q1); }
                        if jr & 1 == 0 { e.x(q0); }
                    }
                }
            } else {
                let b_ov_d = ov_base + d as u16;
                if !mutant_drop_ov_repay {
                    e.cz_c(h0, h1, b_ov_d);
                }
                e.bstore0(b_ov_d);
            }

            toggle_en_d(e);
        }
        divide(e);
        for d in (6..end).rev() {
            let j = k - d;
            let w = d + 4;
            let sr = m - w;
            let st = j - w;
            let sh_q = w - 3;
            let p_hi = p.p_shr_u128(sr + st + sh_q);
            let r_lo = &r_reg[sr..m - 1];
            let t_lo = &t_big[st..j - 1];
            let t_hi = &t_small[st..j];

            let toggle_en_d = |e: &mut Emit| {
                let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1]], t_big]);
                e.xs(&t_big[j..k]);
                let mut cc = Vec::with_capacity(d + 2);
                cc.push(r_reg[m - 1]);
                cc.push(t_big[j - 1]);
                cc.extend_from_slice(&t_big[j..k]);
                e.mcx_dirty(&cc, h0, &dpool_e);
                e.xs(&t_big[j..k]);
            };
            toggle_en_d(e);
            e.reverse(|e| {
            e.cx(h0,r_reg[m-1]);
            e.cx(h0,t_big[j-1]);
            tail_quotient(e,p,h0,r_lo,t_lo,t_hi,&[&t_small[j..k],&[v_k]].concat(),
                          t_big[j-1],&[&[r_reg[m-1]][..],&t_big[j..k],&[h1]].concat(),pool,p_hi);
            e.cx(h0,t_big[j-1]);
            place(e,d);
            e.cx(h0,r_reg[m-1]);
            });
            toggle_en_d(e);
        }
    }
    for d in (0..limit).rev() {
        let j = k - d;
        let w = d + 4;
        let sr = m - w;
        let st = j - w;
        let sh_q = w - 3;
        let p_hi = p.p_shr_u128(sr + st + sh_q);
        let r_lo = &r_reg[sr..m - 1];
        let t_lo = &t_big[st..j - 1];
        let t_hi = &t_small[st..j];

        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1]], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(r_reg[m - 1]);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        toggle_en_d(e);

        // 1. Repay & clear `b_ov_d` using 1-gate `CZ_c(h0, h1, b_ov_d)` (or r[0..2]-indexed repay in `single` mode!):
        if single {
            if !mutant_drop_ov_repay {
                let base_r = 63209u16;
                let (q0, q1) = (r_reg[0], r_reg[1]);
                let tmp = p.p_lanes[0];
                let d_rest = &p.p_lanes[1..];
                for jr in 0..4u16 {
                    if jr & 1 == 0 { e.x(q0); }
                    if jr & 2 == 0 { e.x(q1); }
                    e.mcx_dirty(&[h0, q0, q1], tmp, d_rest);
                    e.cz_c(tmp, h1, base_r + jr);
                    e.mcx_dirty(&[h0, q0, q1], tmp, d_rest);
                    e.cz_c(tmp, h1, base_r + jr);
                    if jr & 2 == 0 { e.x(q1); }
                    if jr & 1 == 0 { e.x(q0); }
                }
            }
        } else {
            let b_ov_d = ov_base + d as u16;
            if !mutant_drop_ov_repay {
                e.cz_c(h0, h1, b_ov_d);
            }
            e.bstore0(b_ov_d);
        }

        if d == 0 {
            let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1], p.sig_lane], &t_ext, &t_big[..j]]);
            e.cx(h0, r_reg[m - 1]);
            e.ccx(h0, h1, r_reg[m - 1]);
            e.x(h1);
            e.cge_norm_div(&[h0, h1], &t_ext[1..k+1], &t_big[..j - 1], r_reg[m - 1], &dpool_add);
            e.x(h1);
            e.reverse(|sub| {
                sub.cadd_cout(&[h0, r_reg[m - 1]], &t_big[..j], &t_ext[1..k+1], h1, &dpool_add);
            });
            let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h1, r_reg[m - 1], p.sig_lane], &t_ext, t_big]);
            e.divmod_inplace_norm(&[h0], &t_ext, &t_big[..j - 1], &[h1], None, &dpool_dm);
            e.cx(h0, t_big[j - 1]);
            let mut addr10 = Vec::with_capacity(10);
            addr10.extend_from_slice(r_lo);
            addr10.extend_from_slice(t_lo);
            addr10.extend_from_slice(t_hi);
            let dpool_0 = make_dirty(&p.p_lanes, &[], &[&[h0, h1, v_k, r_reg[m - 1], t_big[j - 1]], &addr10]);
            gray_qrom_xor_ex(e, h0, &addr10, &[h1, r_reg[m - 1]], &tbl_d0, v_k, true, &[t_big[j - 1]], true, &dpool_0);
            e.cx(h0, t_big[j - 1]);
            e.cx(h0, r_reg[m - 1]);
        } else {
            // Reverse Step D: move `h1 = ov_t` into `t_big[j]` when `h0 == 1`, recompute `h1 = q_msb`,
            // reverse `cadd_cout` (clears `t_big[j] -> 0`!), extract `q_lo1 = [r_reg[128], t_big[j..k]]`!
            let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, t_big[j], p.sig_lane], &t_ext, &t_big[..j]]);
            e.cswap(&[h0], t_big[j], h1, &dpool_add);
            e.ccx(h0, t_big[j], h1);
            e.x(t_big[j]);
            e.cge_norm_div(&[h0, t_big[j]], &t_ext[d + 1..k+1], &t_big[..j - 1], h1, &dpool_add);
            e.x(t_big[j]);
            e.reverse(|sub| {
                sub.cadd_cout(&[h0, h1], &t_big[..j], &t_ext[d + 1..k+1], t_big[j], &dpool_add);
            });
            e.cx(h0, r_reg[m - 1]);
            let mut q_lo1 = Vec::with_capacity(d + 1);
            q_lo1.push(r_reg[m - 1]);
            q_lo1.extend_from_slice(&t_big[j..k]);
            let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], &t_ext, t_big, &q_lo1]);
            e.divmod_with_leading_one(h0, &t_ext, &t_big[..j], &q_lo1, None, &dpool_dm);
            e.cx(h0, t_big[j - 1]);

            e.reverse(|e| {
                tail_quotient(e,p,h0,r_lo,t_lo,t_hi,&[&t_small[j..k],&[v_k]].concat(),
                          t_big[j-1],&[&[r_reg[m-1]][..],&t_big[j..k],&[h1]].concat(),&p.p_lanes,p_hi);
            });
            e.cx(h0, t_big[j - 1]);
            e.cx(h0, r_reg[m - 1]);
        }

        toggle_en_d(e);
    }
}

/// Standalone `Q = 624` (`max_q <= 623`) `W1` level `k = 127` with one clean helper for the repeated q499 argument.
/// ZERO extra `Hmr` (exact same `Hmr` bits as `Q = 625`), uses `case123_0h` for all 3 `case123` calls!
pub fn emit_w1_k127_2h(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize) {
    if p.h_lanes[1]==NONE { return route_forward(e,p,d_cap,ctz_cap); }
    let k=p.v_lim-1;
    let single=k==127 && p.width==623 && p.p_lanes.len()==235;
    let m = p.n - k; // 129
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let [b_f1, _b_ov_unused, b_sb, b_f2] = if k==126 {SYM128_K126_BITS_624} else if single {[63208,NONE,63217,63221]} else {SYM128_K127_BITS};

    // 1. Exact `T_hat` on strictly 2 helpers -> `t_ext = T_hat_corr`, `h0 = h1 = 0`, `b_ov_d` measured per-`d`!
    emit_compute_t_hat_k127_2h(e, p, d_cap, true);

    // 2. Call 1 (`f1 = h0`): `x_ext = [r_reg, h1]`, `case123_0h` (`sign_cleanup = true`, `always_add = false`)!

    if p.n==256 && p.c_p==0x1000003d1 && ctz_cap==20 && d_cap<=20 && (125..=127).contains(&k) {
        early_sign(e,p,k,d_cap,b_sb);
        tail_field(e,h0,r_reg,t_big,&t_ext,&p.p_lanes,false,false,Some(h1));
    } else {
    e.cx(r_reg[m - 1], h0);
    let mut x_ext = r_reg.to_vec();
    x_ext.push(h1);
    let dpool_c1 = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_ext, t_big, &t_ext]);
    case123_0h(e, p, &[h0], &x_ext, t_big, &t_ext, &dpool_c1, true, false, ctz_cap);

    // 3. Call 2 (`s_bit = h1`): `h1 == 1 ==> h0 == 1`, so `X(h0)` makes `h0 == 0` when `h1 == 1` -> `t_big_ext = [t_big, h0]`!
    {
        e.x(h0);
        let mut t_big_ext = t_big.to_vec();
        t_big_ext.push(h0);
        let dpool_sb = make_dirty(&p.p_lanes, &[], &[&[h1, p.sig_lane], r_reg, &t_big_ext, &t_ext]);
        e.cneg_mod(&[h1], r_reg, &dpool_sb);
        e.difference(h1,&t_ext,&t_big_ext,&dpool_sb);
        case123_0h(e, p, &[h1], r_reg, &t_ext, &t_big_ext, &dpool_sb, false, false, ctz_cap);
        for j in 0..k + 1 {
            e.cswap(&[h1], t_big_ext[j], t_ext[j], &dpool_sb);
        }
        e.csub_mod(&[h1], &t_ext, &t_big_ext, &dpool_sb);
        e.x(h0);
    }
    e.hmr(h1, b_sb);
    }

    // 4. Swap `(T_old, t_small)` under `h0`, flip `sig`:
    let dpool_sw = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], t_big, &t_small]);
    for j in 0..k {
        e.cswap(&[h0], t_big[j], t_small[j], &dpool_sw);
    }
    e.cx(h0, p.sig_lane);

    // 5. `fire2 = h0 & r_reg[128]` into `h1`, `Hmr(h0, b_f1)` FIRST (frees `h0` for `t2_ext[127]`!), `case123_0h`!
    e.ccx(h0, r_reg[m - 1], h1);
    e.hmr(h0, b_f1);

    let t_new = &p.v_lanes[..k + 1];
    let mut t2_ext = t_small.clone();
    t2_ext.push(h0);
    let dpool_f2 = make_dirty(&p.p_lanes, &[], &[&[h1, p.sig_lane], r_reg, t_new, &t2_ext]);
    e.cadd_mod(&[h1], t_new, &t2_ext, &dpool_f2);
    case123_0h(e, p, &[h1], r_reg, t_new, &t2_ext, &dpool_f2, false, false, ctz_cap);
    for j in 0..k + 1 {
        e.cswap(&[h1], t_new[j], t2_ext[j], &dpool_f2);
    }
    e.cswap(&[h1], h0, r_reg[m - 1], &dpool_f2);
    e.cx(h1, p.sig_lane);
    e.hmr(h1, b_f2);
}

/// Exact `W2 k = 127 (2h)` Step D quotient-difference check (`out_diff ^= en_d & [q_hat >= q_1 + 1]`) for `d >= 1`
/// with out_diff live across the length loop. Only the output tap needs the enable.
#[allow(clippy::too_many_arguments)]
fn check_q_hat_gt_q1_2h(
    e: &mut Emit,
    p: &WalkParams,
    k: usize,
    d: usize,
    h0: u16,
    out_diff: u16,
    r_reg: &[u16],
    t_big: &[u16],
    t_small: &[u16],
    v_k: u16,
    dirty: &[u16],
) {
    assert!(d >= 1);
    let m = p.n - k;
    let j = k - d;
    let w = d + 4;
    let sr = m - w;
    let st = j - w;
    let sh_q = w - 3;
    let p_hi = p.p_shr_u128(sr + st + sh_q);
    let r_lo = &r_reg[sr..m - 1];
    let t_lo = &t_big[st..j - 1];
    let t_hi = &t_small[st..j];
    let q=[&[r_reg[m-1]][..],&t_big[j+1..k],&[v_k,t_big[j]]].concat();
    residue_test(e,h0,out_diff,r_lo,t_lo,t_hi,t_big[j-1],&q,0,&t_small[j..k],dirty,p_hi);
}

/// Standalone `Q = 624` (`max_q <= 623`) `W2` level `k = 127` with one clean helper for the repeated q499 argument.
/// Both candidate outcomes share the signed division. Measurement slots are unchanged.
pub fn emit_w2_k127_2h(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize) {
    emit_w2_k127_2h_ex(e, p, d_cap, ctz_cap, false);
}

pub fn emit_w2_k127_2h_ex(e: &mut Emit, p: &WalkParams, d_cap: usize, ctz_cap: usize, mutant_drop_ov_repay: bool) {
    if p.h_lanes[1]==NONE { return route_inverse(e,p,d_cap,ctz_cap,mutant_drop_ov_repay); }
    let k=p.v_lim-1;
    let single=k==127 && p.width==623 && p.p_lanes.len()==235;
    let m = p.n - k; // 129
    let r_reg = &p.r_lanes[..m];
    let t_big = &p.v_lanes[..k];
    let t_new = &p.v_lanes[..k + 1];
    let v_k = p.v_lanes[k];
    let t_small = p.t_reg(k);
    let h0 = p.h_lanes[0];
    let h1 = p.h_lanes[1];
    let [b_f1, _b_ov_unused, b_sb, b_f2] = if k==126 {SYM128_K126_BITS_624} else if single {[63208,NONE,63217,63221]} else {SYM128_K127_BITS};

    // Steps A and B share the candidate cleanup.
    {
        let dpool_cf = make_dirty(&p.p_lanes, &[], &[&[h0, r_reg[m - 1], p.sig_lane], t_new, &t_small]);
        e.cx(r_reg[m - 1], h0);
        e.x(r_reg[m - 1]);
        e.clt(&[t_new[k], r_reg[m - 1], t_small[k - 1]], &t_new[1..k], &t_small[..k - 1], h0, &dpool_cf);
        e.x(r_reg[m - 1]);
        if !single { e.hmr(r_reg[m - 1], p.scratch_bit); }

        // Step A fwd (`h0 = h_cand`, `x_ext = [r_reg, h1]`, `case123_0h` with `always_add = true`):
        let mut x_ext = r_reg.to_vec();
        x_ext.push(h1);
        let dpool_a = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_ext, t_new, &t_small]);
        e.difference(h0,&t_new[..k],&t_small,&dpool_a);
        if single { e.cge(&[h0],&t_new[..k],&t_small,r_reg[m-1],&dpool_a); }
        case123_0h(e, p, &[h0], &x_ext, t_new, &t_small, &dpool_a, false, true, ctz_cap);

        // `CX(h1, h0)`: now `(h0 = f2, h1 = h_rm)` are mutually exclusive (`f2 == 1 ==> h_rm == 0`)!
        e.cx(h1, h0);

        // Subtract D on acceptance. Restore the candidate enable after both repayments.
        let dpool_sub = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], t_new, &t_small]);
        csub_asym_dirty_mc(e, &[h0], &t_small, t_new, &dpool_sub);
        if !single { e.cz_c(h0, t_new[k], p.scratch_bit); e.bstore0(p.scratch_bit); }
        e.z_c(h0, b_f2);
        e.bstore0(b_f2);
        e.cx(h0, p.sig_lane);
        e.cx(h1,h0);
        finish_candidate(e,p,h0,h1,r_reg,t_new,&t_small,&[],ctz_cap);
    }
    // Exit of Step A+B: `h0 = h1 = 0` GLOBALLY CLEAN!

    // STEP C (Call 4 + Call 5 on `H = [h0, h1]` via `case123_0h`!):
    let toggle_try1 = |e: &mut Emit| {
        e.x(t_new[k]);
        e.x(t_new[k - 1]);
        e.ccx(t_new[k], t_new[k - 1], h0);
        e.x(t_new[k - 1]);
        e.x(t_new[k]);
        e.x(h0);
    };
    toggle_try1(e);
    let mut x_c4 = r_reg.to_vec();
    x_c4.push(h1);
    let dpool_c4 = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_c4, t_new, &t_small]);
    case123_0h(e, p, &[h0], &x_c4, t_new, &t_small, &dpool_c4, false, false, ctz_cap);

    // Temporarily clear `h0 = try1 -> 0`, arm `x_c5[129] = h0 = h1`, run Call 5 (clears `h0 -> 0`!):
    toggle_try1(e);
    e.cx(h1, h0);
    let mut x_c5 = r_reg.to_vec();
    x_c5.push(h0);
    let dpool_c5 = make_dirty(&p.p_lanes, &[], &[&[h1, p.sig_lane], &x_c5, t_new, &t_small]);
    case123_0h(e, p, &[h1], &x_c5, &t_small, t_new, &dpool_c5, false, false, ctz_cap);
    toggle_try1(e);
    e.cx(h0, h1);
    e.cx(r_reg[m - 1], h1);
    toggle_try1(e);

    let f1 = r_reg[m - 1];
    e.z_c(f1, b_f1);
    e.bstore0(b_f1);
    e.cx(f1, p.sig_lane);
    let dpool_sw = make_dirty(&p.p_lanes, &[], &[&[f1, h0, h1, p.sig_lane], t_big, &t_small]);
    for j in 0..k {
        e.cswap(&[f1], t_big[j], t_small[j], &dpool_sw);
    }

    // STEP D: Compute `h_diff = h1 = [q_hat == q_1 + 1]` on strictly 2 helpers (`h0 = en_d`, `h1 = h_diff`)!
    let mut t_ext = t_small.clone();
    t_ext.push(v_k);
    let tbl_d0 = qhat_k127_d0_table(p);
    let mut tbl_diff_12 = vec![0u64; 4096];
    for q1_val in 0..3u64 {
        for idx in 0..1024usize {
            let a12 = idx | ((q1_val as usize) << 10);
            tbl_diff_12[a12] = u64::from(tbl_d0[idx] >= q1_val + 1);
        }
    }

    let end=d_cap.min(k-1);
    let bundle=p.n==256 && end>7 && end<=20;
    if bundle { tail_difference(e,h0,h1,r_reg,t_big,&t_ext,end,&p.p_lanes); }
    for d in 0..if bundle {7} else {end} {
        let j = k - d;
        let toggle_en_d = |e: &mut Emit| {
            let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, h1, f1], t_big]);
            e.xs(&t_big[j..k]);
            let mut cc = Vec::with_capacity(d + 2);
            cc.push(f1);
            cc.push(t_big[j - 1]);
            cc.extend_from_slice(&t_big[j..k]);
            e.mcx_dirty(&cc, h0, &dpool_e);
            e.xs(&t_big[j..k]);
        };
        toggle_en_d(e);

        let dpool_dm = make_dirty(&p.p_lanes, &[], &[&[h0, h1, f1, p.sig_lane], &t_ext, t_big]);
        if d == 0 {
            // Lease `f1 = r_reg[128]` for `q_1[1]` and `t_big[126]` as temp to extract `q_1[0]` into `v_k`!
            e.cx(h0, f1);
            e.cge_norm_div(&[h0], &t_ext[1..k+1], &t_big[..k - 1], f1, &dpool_dm);
            e.csub_norm_div(&[h0, f1], &t_big[..k - 1], &t_ext[1..k+1], &dpool_dm);
            e.cx(h0, t_big[k - 1]);
            e.cge_norm_div(&[h0], &t_ext, &t_big[..k - 1], t_big[k - 1], &dpool_dm);
            e.csub_norm_div(&[h0, t_big[k - 1]], &t_big[..k - 1], &t_ext, &dpool_dm);
            e.cswap(&[h0], t_big[k - 1], v_k, &dpool_dm);

            // 1-shot 12-bit QROM on `[addr10, v_k = q_1[0], f1 = q_1[1]]` with clean `c_bit = t_big[126]`!
            let mut addr12 = Vec::with_capacity(12);
            addr12.extend_from_slice(&r_reg[m - 4..m - 1]);
            addr12.extend_from_slice(&t_big[k - 4..k - 1]);
            addr12.extend_from_slice(&t_small[k - 4..k]);
            addr12.push(v_k);
            addr12.push(f1);
            let dpool_0 = make_dirty(&p.p_lanes, &[], &[&[h0, h1, t_big[k - 1]], &addr12]);
            gray_qrom_xor_ex(e, h0, &addr12, &[h1], &tbl_diff_12, t_big[k - 1], true, &[], true, &dpool_0);

            // Reverse `q_1` extraction:
            e.cswap(&[h0], t_big[k - 1], v_k, &dpool_dm);
            e.cadd_norm_div(&[h0, t_big[k - 1]], &t_big[..k - 1], &t_ext, &dpool_dm);
            e.cge_norm_div(&[h0], &t_ext, &t_big[..k - 1], t_big[k - 1], &dpool_dm);
            e.cx(h0, t_big[k - 1]);
            e.cadd_norm_div(&[h0, f1], &t_big[..k - 1], &t_ext[1..k+1], &dpool_dm);
            e.cge_norm_div(&[h0], &t_ext[1..k+1], &t_big[..k - 1], f1, &dpool_dm);
            e.cx(h0, f1);
        } else {
            // Extract `q_1[d+1]` -> `t_big[j]`, `q_1[d]` -> `v_k` (via `f1`), `q_1[0..d]` -> `[f1, t_big[j+1..k]]`!
            e.cx(h0, f1);
            e.cge_norm_div(&[h0], &t_ext[d + 1..k+1], &t_big[..j - 1], t_big[j], &dpool_dm);
            e.csub_norm_div(&[h0, t_big[j]], &t_big[..j - 1], &t_ext[d + 1..k+1], &dpool_dm);
            e.cge_norm_div(&[h0], &t_ext[d..k+1], &t_big[..j - 1], f1, &dpool_dm);
            e.csub_norm_div(&[h0, f1], &t_big[..j - 1], &t_ext[d..k+1], &dpool_dm);
            e.cswap(&[h0], f1, v_k, &dpool_dm);

            let mut q_lo_d = Vec::with_capacity(d);
            q_lo_d.push(f1);
            q_lo_d.extend_from_slice(&t_big[j + 1..k]);
            if single { e.bstore0(NONE - 1); }
            e.divmod_with_leading_one(h0,&t_ext[..k],&t_big[..j],&q_lo_d,None,&dpool_dm);
            if single { e.bstore0(NONE - 1); }

            e.cx(h0, t_big[j - 1]);
            check_q_hat_gt_q1_2h(e, p, k, d, h0, h1, r_reg, t_big, &t_small, v_k, &p.p_lanes);
            e.cx(h0, t_big[j - 1]);

            if single { e.bstore0(NONE - 1); }
            e.reverse(|sub| {
                sub.divmod_with_leading_one(h0,&t_ext[..k],&t_big[..j],&q_lo_d,None,&dpool_dm);
            });
            if single { e.bstore0(NONE - 1); }
            e.cswap(&[h0], f1, v_k, &dpool_dm);
            e.cadd_norm_div(&[h0, f1], &t_big[..j - 1], &t_ext[d..k+1], &dpool_dm);
            e.cge_norm_div(&[h0], &t_ext[d..k+1], &t_big[..j - 1], f1, &dpool_dm);
            e.cadd_norm_div(&[h0, t_big[j]], &t_big[..j - 1], &t_ext[d + 1..k+1], &dpool_dm);
            e.cge_norm_div(&[h0], &t_ext[d + 1..k+1], &t_big[..j - 1], t_big[j], &dpool_dm);
            e.cx(h0, f1);
        }

        toggle_en_d(e);
    }
    // Exit of Step D: `h0 = 0`, `h1 = h_diff`, `t_ext = T_new`!

    // STEP E: Convert `T_new -> [T_hat_raw, h0 = ov_t]` via 1-call `cadd_cout2`, compute `h1 = s_bit`, repay `b_sb`,
    //         `Hmr(h1, scratch)`, clear `scratch` via `case123_0h(&[f1, !h0])` fwd+rev, move `h0 -> h1`, uncompute `T_hat`!
    {
        let dpool_add = make_dirty(&p.p_lanes, &[], &[&[h0, h1, p.sig_lane], t_big, &t_ext]);
        e.cadd_cout2(&[h1], t_big, &t_ext[..k], t_ext[k], h0, &dpool_add);
    }
    e.cx(h0, h1); // `h1 = s_bit`, `h0 = ov_t`
    e.z_c(h1, b_sb);
    e.bstore0(b_sb);
    if !single { e.hmr(h1, p.scratch_bit); } // `h1 = 0` globally clean!

    // `ov_t == 1 ==> f1 == 1`, so `CX(f1, h0)` maps `h0: ov_t -> f1 & !ov_t` (single-qubit `en_e`, DISJOINT from `x_e`!)!
    e.cx(f1, h0);
    if p.n==256 && p.c_p==0x1000003d1 && d_cap<=20 {
        // The top input bit is one on the observed sector. Reuse
        // it as the high zero and test its omitted term by carry.
        let cut=k-d_cap-9;
        let z=[&t_big[cut..],&[f1],&r_reg[..m-1]].concat();
        e.cx(h0,f1);
        let decode=|u:&mut Emit| decode_high(u,&t_ext,cut,&z,&p.p_lanes);
        if single { e.bstore0(NONE - 1); }
        e.reverse(decode);
        if single { e.bstore0(NONE - 1); }
        let top=&z[z.len()-k-1..];
        let tap=|s:&mut Emit|{
            s.xs(top);
            s.ccx(h0,t_ext[k],h1);
            s.mcx_dirty(&[h0,t_ext[k],top[k]],h1,&p.p_lanes);
            s.clt(&[h0,t_ext[k],top[k]],&top[..k],&t_ext[..k],h1,&p.p_lanes);
            s.xs(top);
        };
        tap(e);
        if !single { e.z_c(h1,p.scratch_bit); e.bstore0(p.scratch_bit); tap(e); }
        if single { e.bstore0(NONE - 1); }
        decode(e);
        if single { e.bstore0(NONE - 1); }
        e.cx(h0,f1);
    } else {
        let mut x_e = r_reg.to_vec();
        x_e.push(h1);
        let dpool_e = make_dirty(&p.p_lanes, &[], &[&[h0, p.sig_lane], &x_e, t_big, &t_ext]);
        case123_0h(e, p, &[h0], &x_e, t_big, &t_ext, &dpool_e, true, false, ctz_cap);
        e.z_c(h1, p.scratch_bit);
        e.bstore0(p.scratch_bit);
        e.reverse(|sub| {
            case123_0h(sub, p, &[h0], &x_e, t_big, &t_ext, &dpool_e, true, false, ctz_cap);
        });
    }
    e.cx(f1, h0);

    // Move `h0 = ov_t` into `h1` (`h1 == 0` globally clean -> 2 CXs!):
    e.cx(h0, h1);
    e.cx(h1, h0);

    // Uncompute `T_hat_raw` -> `[t_old, 0]` and repay all per-`d` `b_ov_d` bits on strictly 2 helpers:
    emit_uncompute_t_hat_k127_2h(e, p, d_cap, mutant_drop_ov_repay);
}

/// Option A `Q = 623` (`max_q = 622`) `Sym-(128, 128)` `W1` walk (`k = 0..=127` + 128-bit `t_final` Hmr erasure)!
pub fn emit_w1_sym128_walk_624(e: &mut Emit, cfg: WalkConfig) {
    let p_body = sym128_body_params_624();
    let p_k125 = sym128_k125_params_624();
    let p_k126 = sym128_k126_params_624();
    let p_k127 = sym128_k127_params_624();
    emit_w1_level_0(e, &p_body);
    for k in 1..p_body.v_lim {
        route_body(e,&p_body,k,cfg,false);
    }
    emit_w1_level_4h(
        e,
        &route_params(125),
        124,
        cfg.d_cap_c_for(&p_body, 124),
        cfg.ctz_for(&p_body, 124),
        [63172,63173,63174,63175],
    );
    emit_w1_level_3h(
        e,
        &p_k125,
        125,
        cfg.d_cap_c_for(&p_body, 125),
        cfg.ctz_for(&p_body, 125),
        SYM128_K125_BITS_624,
        63179,
    );
    emit_w1_k127_2h(e,&p_k126,cfg.d_cap_c_for(&p_body,126),cfg.ctz_for(&p_body,126));
    emit_w1_k127_2h(
        e,
        &p_k127,
        cfg.d_cap_c_for(&p_body, 127),
        cfg.ctz_for(&p_body, 127),
    );
    let t_fin = p_k127.t_reg(128);
    for j in 0..128usize {
        e.hmr(t_fin[j], 62552 + j as u16);
    }
}

/// Option A `Q = 623` (`max_q = 622`) `Sym-(128, 128)` `W2` body (`t_final` repayment + `k = 127..=0`)!
pub fn emit_w2_sym128_walk_body_624(e: &mut Emit, cfg: WalkConfig) {
    let p_body = sym128_body_params_624();
    let p_k125 = sym128_k125_params_624();
    let p_k126 = sym128_k126_params_624();
    let p_k127 = sym128_k127_params_624();
    let t_fin = p_k127.t_reg(128);
    for j in 0..128usize {
        e.z_c(t_fin[j], 62552 + j as u16);
        e.bstore0(62552 + j as u16);
    }
    emit_w2_k127_2h(
        e,
        &p_k127,
        cfg.d_cap_c_for(&p_body, 127),
        cfg.ctz_for(&p_body, 127),
    );
    emit_w2_k127_2h(e,&p_k126,cfg.d_cap_c_for(&p_body,126),cfg.ctz_for(&p_body,126));
    emit_w2_level_3h_ex(
        e,
        &p_k125,
        125,
        cfg.d_cap_c_for(&p_body, 125),
        cfg.ctz_for(&p_body, 125),
        SYM128_K125_BITS_624,
        63179,
        false,
    );
    emit_w2_level_4h(
        e,
        &route_params(125),
        124,
        cfg.d_cap_c_for(&p_body, 124),
        cfg.ctz_for(&p_body, 124),
        [63172,63173,63174,63175],
    );
    for k in (1..p_body.v_lim).rev() {
        route_body(e,&p_body,k,cfg,true);
    }
    emit_w2_level_0(e, &p_body);
}

// =================================================================================================
// `Q = 624` (`max_q <= 623`) ZERO-3RD-HELPER `emit_t_final_sym128_2h` (`H = [499, 500]`)!
//   - Step 1 (`divmod_loop`): `h0 = en_sh`, `h1 = q_s`, `q_top` in `t_out[11]`.
//   - Step 2 (`inner_walk`): `l_vec = [t_big, h0]`, `r_vec = [r_reg, h1]`, `fire_fwd = t_out[12]`.
//   - Step 3 (`t_final` CRT): `q_top` parked in `r_reg[0]`; `e>=6` uses `t_out[126..128]` + `w_lsb[5]`,
//     `e in 2..=5` uses guarded `t_out[126..128]` + zero-`ov` `i=1` + direct `er` loop,
//     `e==1` uses guarded `w_lsb[0]`, `e==0` uses zero-`ge` `double_mod_0ge` (writes `sub_flag` into `t_acc[0]`)!
//   - Step 4: `258`-wire signed `Relay2n1` (`l = [t_big[0], t_big[2..128], h0]`, `r = [r_reg, h1]`, `sign = Some(t_big[1])`,
//     `q_top` untouched in `t_out[0]`!).
//   - Step 5: `t_out[0]` parity recovery on strictly `[h0, h1]` via `toggle_c_wrap_0scr` + `xor_ctz_parity_2h`
//     + `+1` temporary `Hmr(h0, b_cwrap)` (repaid & `BitStore0`-cleared inside Step 5b -> `0.0000` extra lambda!).
// =================================================================================================

/// For e_min=6 the helpers are globally clean. The other two
/// branches must guard their helpers even on disabled inputs.
#[allow(clippy::too_many_arguments)]
fn emit_mul_p_mod_todd_2h_guarded(
    e: &mut Emit,
    en: u16,
    t_out: &[u16],
    w_lsb: &[u16],
    u_lsb: &[u16],
    e_min: usize,
    e_max: usize,
    e_rem: &[u16],
    ov: u16,
    ge: u16,
    dpool: &[u16],
) {
    let n = w_lsb.len();
    let l_len = n - e_min;
    let t_odd = &w_lsb[e_min..n];
    let t_acc = &t_out[..l_len];

    let guarded=e_min<6;
    terminal_poly(e,en,u_lsb,w_lsb,t_odd,t_acc,ov,guarded,e_rem,e_max-e_min,dpool,|s,a,top| {
        compare_sub_digit(s,en,t_odd,a,top,ge,guarded,dpool);
        s.ccx(en,a[0],ge);
    });
}

/// For odd T the low bit of the shifted accumulator holds the reduction bit.
#[allow(clippy::too_many_arguments)]
fn emit_mul_p_mod_todd_0ge(
    e: &mut Emit,
    t_out: &[u16],
    w_lsb: &[u16],
    u_lsb: &[u16],
    ov: u16,
    dpool: &[u16],
) {
    let en = w_lsb[0];
    let t_odd = w_lsb;
    let t_acc = t_out;

    terminal_poly(e,en,u_lsb,w_lsb,t_odd,t_acc,ov,false,&[],0,dpool,|s,a,top| {
        // Adding the complement of the upper word subtracts
        // ceil(M/2). Carry and incoming overflow are disjoint.
        let src=&t_odd[1..];
        let dst=&a[1..];
        let k=src.len()-1;
        let d=dpool[0];
        s.xs(src);
        for j in 1..=k { s.cx(src[j],dst[j]); }
        s.ccx(en,src[k],top);
        for j in (1..k).rev() { s.cx(src[j],src[j+1]); }
        for j in 0..k { s.ccx(dst[j],src[j],src[j+1]); }
        s.mcx_dirty(&[en,dst[k],src[k]],top,dpool);
        s.finish_borrowed_sum(&[en,top],src,dst,d,&dpool[1..],None);
        for j in 1..=k { s.cx(src[j],dst[j]); }
        s.xs(src);
        s.cswap(&[en],top,a[0],dpool);
    });
}

/// Zero-`r_reg[0]` CRT lift for `emit_t_final_sym128_2h`:
/// - `ge_opt = Some(ge)` (`e in 6..=31` with `ge = w_lsb[5]`; `e == 1` with `ge = w_lsb[0]`): `ge` is `0` when `en == 1`
///   (all `ge`/`ov`-controlled gates guarded by `en`).
/// - `ge_opt = None` (`e in 2..=5`, `e_min = 2`, `e_max = 5`): `i = 0` uses guarded `ov = t_out[127]`, `i = 1` uses
///   zero-`ov` parity split, `i in 2..=4` loops directly over `er in (i - 1)..=3` with `ov = w_lsb[127]`!
#[allow(clippy::too_many_arguments)]
fn emit_crt_lift_2e_2h(
    e: &mut Emit,
    en: u16,
    t_out: &[u16],
    w_lsb: &[u16],
    u_lsb: &[u16],
    e_min: usize,
    e_max: usize,
    e_rem: &[u16],
    ge_opt: Option<u16>,
    dpool: &[u16],
) {
    let n = w_lsb.len();
    let l_len = n - e_min;
    let t_odd = &w_lsb[e_min..n];
    emit_mul_neg977_mod2w(e, en, &u_lsb[..e_max], dpool);

    if let Some(ge) = ge_opt {
        for i in 0..e_max {
            if i < e_min {
                let ov = ge;
                e.ccx(en, t_out[i], ov);
                e.ccx(en, u_lsb[i], ov);
                e.cadd_cout(&[en, ov], t_odd, &t_out[i..i + l_len], t_out[i + l_len], dpool);
                e.cx(en, ov);
                e.x(t_out[i + l_len]);
                e.clt(&[en, t_out[i + l_len]], &t_out[i..i + l_len], t_odd, ov, dpool);
                e.x(t_out[i + l_len]);
            } else {
                let nb = e_rem.len();
                let compute_step_en = |e: &mut Emit| {
                    let mut cc = Vec::with_capacity(1 + nb);
                    for er in (i - e_min + 1)..=(e_max - e_min) {
                        for bit in 0..nb {
                            if (er >> bit) & 1 == 0 {
                                e.x(e_rem[bit]);
                            }
                        }
                        cc.clear();
                        cc.push(en);
                        cc.extend_from_slice(e_rem);
                        e.mcx_dirty(&cc, ge, dpool);
                        for bit in 0..nb {
                            if (er >> bit) & 1 == 0 {
                                e.x(e_rem[bit]);
                            }
                        }
                    }
                };
                let ov = w_lsb[n - 1];
                let rem_len = n - i;
                compute_step_en(e);
                e.mcx_dirty(&[en, ge, t_out[i]], ov, dpool);
                e.mcx_dirty(&[en, ge, u_lsb[i]], ov, dpool);
                if i == e_min {
                    e.cadd_cout(&[en, ge, ov], &t_odd[..l_len - 1], &t_out[i..n - 1], t_out[n - 1], dpool);
                    e.ccx(en, ge, ov);
                    e.x(t_out[n - 1]);
                    e.clt(&[en, ge, t_out[n - 1]], &t_out[i..n - 1], &t_odd[..l_len - 1], ov, dpool);
                    e.x(t_out[n - 1]);
                } else {
                    e.cadd_mod(&[en, ge, ov], &t_odd[..rem_len], &t_out[i..n], dpool);
                    e.ccx(en, ge, ov);
                    e.clt(&[en, ge], &t_out[i..n], &t_odd[..rem_len], ov, dpool);
                }
                compute_step_en(e);
            }
        }
    } else {
        // `e in 2..=5` (`e_min = 2`, `e_max = 5`, `l_len = 126`, `e_rem = w_lsb[0..2]`):
        assert_eq!(e_min, 2);
        assert_eq!(e_max, 5);
        assert_eq!(e_rem.len(), 2);

        // `i = 0`: `t_out[127]` is clean `0` whenever `en == 1` (`0 + 126 = 126 < 127`)!
        {
            let ov = t_out[n - 1];
            e.ccx(en, t_out[0], ov);
            e.ccx(en, u_lsb[0], ov);
            e.cadd_cout(&[en, ov], t_odd, &t_out[0..l_len], t_out[l_len], dpool);
            e.cx(en, ov);
            e.x(t_out[l_len]);
            e.clt(&[en, t_out[l_len]], &t_out[0..l_len], t_odd, ov, dpool);
            e.x(t_out[l_len]);
        }
        // `i = 1`: ZERO `ov` parity-split addition into `t_out[1..128]`!
        {
            // Case A: `t_out[1] == 0 && u_lsb[1] == 1` -> add `t_odd[1..]` into `[t_out[2..127], t_out[127]]`.
            e.x(t_out[1]);
            e.cadd_cout(&[en, t_out[1], u_lsb[1]], &t_odd[1..], &t_out[2..n - 1], t_out[n - 1], dpool);
            e.x(t_out[1]);
            // Case B: `t_out[1] == 1 && u_lsb[1] == 0` -> add `t_odd[1..] + 1` into `[t_out[2..127], t_out[127]]`.
            e.x(u_lsb[1]);
            e.cinc_dirty(&[en, t_out[1], u_lsb[1]], &t_out[2..n], dpool);
            e.cadd_cout(&[en, t_out[1], u_lsb[1]], &t_odd[1..], &t_out[2..n - 1], t_out[n - 1], dpool);
            e.x(u_lsb[1]);
            // Flip `t_out[1]` iff `added == [[u_lsb[1], t_out[2..128]] >= t_odd]`:
            e.ccx(en, t_out[n - 1], t_out[1]);
            e.x(t_out[n - 1]);
            e.ccx(en, t_out[n - 1], t_out[1]);
            let mut new_lo = Vec::with_capacity(l_len);
            new_lo.push(u_lsb[1]);
            new_lo.extend_from_slice(&t_out[2..n - 1]);
            e.clt(&[en, t_out[n - 1]], &new_lo, t_odd, t_out[1], dpool);
            e.x(t_out[n - 1]);
        }
        // `i in 2..=4`: direct loop over `er in (i - 1)..=3` with `ov = w_lsb[n - 1]` (`0` whenever `er >= 1`)!
        let ov = w_lsb[n - 1];
        for i in 2..5usize {
            let rem_len = n - i;
            for er in (i - 1)..=3usize {
                for bit in 0..2usize {
                    if (er >> bit) & 1 == 0 {
                        e.x(e_rem[bit]);
                    }
                }
                let c_er = [en, e_rem[0], e_rem[1]];
                let c_t = [en, e_rem[0], e_rem[1], t_out[i]];
                let c_u = [en, e_rem[0], e_rem[1], u_lsb[i]];
                let c_ov = [en, e_rem[0], e_rem[1], ov];
                e.mcx_dirty(&c_t, ov, dpool);
                e.mcx_dirty(&c_u, ov, dpool);
                if i == 2 {
                    e.cadd_cout(&c_ov, &t_odd[..l_len - 1], &t_out[2..n - 1], t_out[n - 1], dpool);
                    e.mcx_dirty(&c_er, ov, dpool);
                    e.x(t_out[n - 1]);
                    let c_lt = [en, e_rem[0], e_rem[1], t_out[n - 1]];
                    e.clt(&c_lt, &t_out[2..n - 1], &t_odd[..l_len - 1], ov, dpool);
                    e.x(t_out[n - 1]);
                } else {
                    e.cadd_mod(&c_ov, &t_odd[..rem_len], &t_out[i..n], dpool);
                    e.mcx_dirty(&c_er, ov, dpool);
                    e.clt(&c_er, &t_out[i..n], &t_odd[..rem_len], ov, dpool);
                }
                for bit in 0..2usize {
                    if (er >> bit) & 1 == 0 {
                        e.x(e_rem[bit]);
                    }
                }
            }
        }
    }

    e.reverse(|e| emit_mul_neg977_mod2w(e, en, &u_lsb[..e_max], dpool));
}

// A normalized digit. On an enabled trial h receives the comparison
// and the low word is reduced if the updated digit is one.
fn inner_digit(e: &mut Emit, en: u16, a: &[u16], b: &[u16], h: u16, tmp: u16) {
    let k=a.len()-1;
    e.xs(b);
    for j in 1..=k { e.cx(a[j],b[j]); }
    if k>0 {
        e.ccx(en,a[k],h);
        for i in (1..k).rev() { e.cx(a[i],a[i+1]); }
        for i in 0..k { e.ccx(b[i],a[i],a[i+1]); }
    }
    e.ccx(en,a[k],tmp);
    e.ccx(tmp,b[k],h);
    e.ccx(en,a[k],tmp);
    e.cx(en,h);
    e.ccx(en,h,tmp);
    e.ccx(tmp,a[k],b[k]);
    for i in (0..k).rev() {
        e.ccx(b[i],a[i],a[i+1]);
        e.ccx(tmp,a[i],b[i]);
    }
    e.ccx(en,h,tmp);
    for i in 1..k { e.cx(a[i],a[i+1]); }
    for i in 1..=k { e.cx(a[i],b[i]); }
    e.xs(b);
}

// The extra digit ov starts clean. The incoming low zero is the carry
// tap during the ladder. The reduction decision becomes the odd digit.
fn parity_double(e: &mut Emit, en: u16, d: &[u16], high: u16, modulus: &[u16],
                 ov: u16, dirty: &[u16]) {
    let mt=modulus[127];
    let a=&modulus[1..127];
    let b=&d[1..];
    let k=a.len()-1;
    for &v in d { e.cswap(&[en],v,ov,dirty); }
    e.cswap(&[en,mt],high,ov,dirty);
    let carry=d[0];
    e.xs(a);
    for i in 1..=k { e.cx(a[i],b[i]); }
    e.cx(a[k],carry);
    for i in (1..k).rev() { e.cx(a[i],a[i+1]); }
    for i in 0..k { e.ccx(b[i],a[i],a[i+1]); }
    e.ccx(b[k],a[k],carry);
    e.ccx(en,carry,ov);
    e.x(high);
    e.mcx_dirty(&[en,mt,high,carry],ov,dirty);
    e.x(high);
    e.mcx_dirty(&[mt,ov,carry],high,dirty);
    e.ccx(b[k],a[k],carry);
    for i in (0..=k).rev() {
        e.ccx(ov,a[i],b[i]);
        if i>0 { e.ccx(b[i-1],a[i-1],a[i]); }
    }
    for i in 1..k { e.cx(a[i],a[i+1]); }
    e.cx(a[k],carry);
    for i in 1..=k { e.cx(a[i],b[i]); }
    e.xs(a);
    e.cswap(&[en],carry,ov,dirty);
}
fn unit_odd(e: &mut Emit, ctrls: &[u16], d_lo: &[u16], h1: u16, m_reg: &[u16], h2: u16, dirty: &[u16]) {
    assert_eq!(d_lo.len(), 127);
    assert_eq!(m_reg.len(), 128);
    let m_top = m_reg[127];
    e.cinc_dirty(ctrls, d_lo, dirty);
    let mut cc_top = Vec::with_capacity(ctrls.len() + 2);
    cc_top.extend_from_slice(ctrls);
    cc_top.push(m_top);
    e.zero_test(&cc_top, d_lo, h1, dirty);

    for i in 0..127 {
        if i==0 {e.x(d_lo[i]);}else{e.cx(m_reg[i], d_lo[i]);}
    }
    e.x(m_top);
    e.zero_test(&cc_top, d_lo, h2, dirty);
    e.x(m_top);
    cc_top.push(h1);
    e.zero_test(&cc_top, d_lo, h2, dirty);
    cc_top.pop();
    for i in 0..127 {
        if i==0 {e.x(d_lo[i]);}else{e.cx(m_reg[i], d_lo[i]);}
    }

    for i in 0..127 {
        if i==0 {e.cx(h2,d_lo[i]);}else{e.ccx(h2, m_reg[i], d_lo[i]);}
    }
    e.ccx(h2, m_top, h1);

    e.x(m_top);
    e.zero_test(&cc_top, d_lo, h2, dirty);
    e.x(m_top);
    e.x(h1);
    cc_top.push(h1);
    e.zero_test(&cc_top, d_lo, h2, dirty);
    e.x(h1);
}

// The incoming bit is the carry out of the selected width.
// Compare with the odd modulus and consume the same carry ladder
// for the selected subtraction. With mt=0 high is a passenger.
fn reduce_odd(e:&mut Emit,m:&[u16],d:&[u16],high:u16,q:u16,pool:&[u16]){
    let mt=m[127];
    let a=&m[..127];
    let k=126;
    let tap=|s:&mut Emit,c:&[u16]|{
        s.mcx_dirty(c,q,pool);
        s.x(high);
        s.mcx_dirty(&[c,&[mt,high]].concat(),q,pool);
        s.x(high);
    };
    e.xs(d);
    for i in 1..=k {e.cx(a[i],d[i]);}
    tap(e,&[]);
    tap(e,&[a[k]]);
    for i in (1..k).rev(){e.cx(a[i],a[i+1]);}
    e.cx(d[0],a[1]);
    for i in 1..k {e.ccx(d[i],a[i],a[i+1]);}
    tap(e,&[d[k],a[k]]);
    e.ccx(q,mt,high);
    e.mcx_dirty(&[q,mt,d[k],a[k]],high,pool);
    for i in (1..=k).rev(){
        e.ccx(q,a[i],d[i]);
        if i>1 {e.ccx(d[i-1],a[i-1],a[i]);}
    }
    e.cx(d[0],a[1]);
    for i in 1..k {e.cx(a[i],a[i+1]);}
    e.mcx_dirty(&[q,mt,a[k]],high,pool);
    e.cx(q,d[0]);
    for i in 1..=k {e.cx(a[i],d[i]);}
    e.xs(d);
}

fn slice_odd(e:&mut Emit,bit:u16,start:usize,a:&[u16],d:&[u16],h:u16,m:&[u16],q:u16,pool:&[u16]){
    let hi=&d[a.len()..];
    let mt=m[127];
    let (pad,p)=pool.split_at(hi.len());
    let full=[a,pad].concat();
    let plus=|s:&mut Emit| {
        s.reverse(|v|v.cadd_cout_sel2(&[bit],mt,pad,hi,h,q,p));
        s.cadd_cout_sel2(&[bit],mt,&full,d,h,q,p);
    };
    // The idle slice selector can be exchanged with the empty
    // carry just around the addition. The zero addend never wraps.
    let park=|s:&mut Emit| {
        if start>=100 {
            let tail=&m[start..];
            s.xs(tail);
            s.cswap(tail,bit,q,pool);
            s.xs(tail);
        }
    };
    park(e);
    plus(e);
    park(e);
    reduce_odd(e,m,d,h,q,pool);
    park(e);
    e.xs(hi);
    // The width condition 1 XOR (mt AND h) enters only the
    // first rung. The rest of the dirty ladder is common.
    let tap=|s:&mut Emit,last:&[u16]| {
        let c=[hi,last].concat();
        let n=c.len();
        let d=&pool[..n-1];
        for pass in 0..2 {
            if pass==0 {
                s.ccx(bit,c[0],d[0]);
                s.mcx_dirty(&[bit,c[0],mt,h],d[0],&pool[n..]);
            }
            for i in 1..n-1 {s.ccx(d[i-1],c[i],d[i]);}
            s.ccx(d[n-2],c[n-1],q);
            for i in (1..n-1).rev(){s.ccx(d[i-1],c[i],d[i]);}
            if pass==0 {
                s.mcx_dirty(&[bit,c[0],mt,h],d[0],&pool[n..]);
                s.ccx(bit,c[0],d[0]);
            }
        }
    };
    let k=a.len()-1;
    let chain=|s:&mut Emit| {
        s.xs(&d[..=k]);
        for i in 1..=k {s.cx(a[i],d[i]);}
        for i in (1..k).rev(){s.cx(a[i],a[i+1]);}
        for i in 0..k {s.ccx(d[i],a[i],a[i+1]);}
    };
    tap(e,&a[k..]);
    chain(e);
    tap(e,&[d[k],a[k]]);
    e.reverse(chain);
    e.xs(hi);
    park(e);
}

// Carry into the full width occurs when the low suffix wraps
// and the newly toggled top digit is zero. On short widths the
// suffix wrap itself is the carry, regardless of the passenger.
fn add_at_58(e:&mut Emit,t_big:&[u16],d_lo:&[u16],h1:u16,h0:u16,dp_rest:&[u16]){
    let (en_odd,m_top)=(t_big[0],t_big[127]);
    let upper=&d_lo[58..];
    e.cinc_dirty(&[en_odd],upper,dp_rest);
    e.zero_test(&[en_odd,m_top],upper,h1,dp_rest);
    e.zero_test(&[en_odd],upper,h0,dp_rest);
    e.zero_test(&[en_odd,m_top,h1],upper,h0,dp_rest);
    reduce_odd(e,t_big,d_lo,h1,h0,dp_rest);
    e.zero_test(&[en_odd],upper,h0,dp_rest);
    e.zero_test(&[en_odd,m_top,h1],upper,h0,dp_rest);
}

fn single_odd(e: &mut Emit, d: &[u16], high: u16, modulus: &[u16],
                 ov: u16, dirty: &[u16]) {
    let mt=modulus[127];
    let a=&modulus[1..127];
    let b=&d[1..];
    let k=a.len()-1;
    for &v in d { e.cswap(&[],v,ov,dirty); }
    e.cswap(&[mt],high,ov,dirty);
    let carry=d[0];
    e.xs(a);
    for i in 1..=k { e.cx(a[i],b[i]); }
    e.cx(a[k],carry);
    for i in (1..k).rev() { e.cx(a[i],a[i+1]); }
    for i in 0..k { e.ccx(b[i],a[i],a[i+1]); }
    e.ccx(b[k],a[k],carry);
    e.cx(carry,ov);
    e.x(high);
    e.mcx_dirty(&[mt,high,carry],ov,dirty);
    e.x(high);
    e.mcx_dirty(&[mt,ov,carry],high,dirty);
    e.ccx(b[k],a[k],carry);
    for i in (0..=k).rev() {
        e.ccx(ov,a[i],b[i]);
        if i>0 { e.ccx(b[i-1],a[i-1],a[i]); }
    }
    for i in 1..k { e.cx(a[i],a[i+1]); }
    e.cx(a[k],carry);
    for i in 1..=k { e.cx(a[i],b[i]); }
    e.xs(a);
    e.cswap(&[],carry,ov,dirty);
}

// On n=127+mt digits, store u with 2u+1 a signed odd
// representative in [-M,M). The top sign rotates to the bottom.
// After +/- floor(M/2) the parity recovers the old sign.
fn odd_run(e:&mut Emit,d:&[u16],high:u16,m:&[u16],q:u16,pool:&[u16],count:usize) {
    let mt=m[127];
    let a=&m[1..127];
    let add=|s:&mut Emit| {
        let b=&d[..126];
        let top=d[126];
        for i in 1..126 {s.cx(a[i],b[i]);}
        s.mcx_dirty(&[mt,a[125],top],high,pool);
        // The two halves of a carry are applied to the
        // same original top bit before toggling it.
        for i in (1..125).rev(){s.cx(a[i],a[i+1]);}
        for i in 0..125 {s.ccx(b[i],a[i],a[i+1]);}
        s.mcx_dirty(&[mt,b[125],a[125],top],high,pool);
        s.ccx(b[125],a[125],top);
        for i in (1..126).rev(){s.cx(a[i],b[i]);s.ccx(b[i-1],a[i-1],a[i]);}
        for i in 1..125 {s.cx(a[i],a[i+1]);}
        s.cx(a[125],top);
        for i in 0..126 {s.cx(a[i],b[i]);}
    };
    e.xs(a);
    add(e);
    e.xs(a);
    e.x(d[126]);e.cx(mt,d[126]);
    e.cx(mt,high);
    let shift=|s:&mut Emit| {
        for &v in d {s.cswap(&[],v,q,pool);}
        s.cswap(&[mt],high,q,pool);
    };
    for _ in 1..count {
        shift(e);
        e.cx(q,d[0]);
        e.x(q);
        for &v in d {e.cx(q,v);}
        e.ccx(q,mt,high);
        add(e);e.ccx(mt,d[126],high);e.cx(mt,d[126]);
        e.ccx(q,mt,high);
        for &v in d {e.cx(q,v);}
        e.x(q);
        e.cx(a[0],q);e.cx(d[0],q);
    }
    shift(e);
    e.x(d[0]);
    e.odd_cadd_cout_sel(&[q],mt,&m[..127],d,high,pool);
    e.ccx(q,mt,high);
    e.x(q);e.cx(d[0],q);
}



// Same single-sector schedule as the six-real-tag inner walk. Keep
// dividend windows stationary and route all retired quotient bits once.
fn inner_walk(e: &mut Emit, l: &[u16], r: &[u16], free: &[u16], pool: &[u16]) {
    let n=l.len()-1;
    let (tst,sign,aux,work,fire)=(free[6],free[7],free[8],free[9],free[12]);
    let clean=&free[13..99];
    for k in 0..n {
        let m=n-k;
        let a=&l[..m];
        let b=&r[..m];
        let u:Vec<_>=l[m..].iter().rev().copied().collect();
        let v:Vec<_>=r[m..].iter().rev().copied().collect();
        let tag=[&free[..6],&r[m..=m]].concat();
        let select=|s: &mut Emit| {
            s.zero_test_hybrid(&[],&a[1..],tst,clean,pool);
            s.x(tst);
            s.clt(&[tst],b,a,fire,pool);
            s.x(tst);
            s.zero_test_hybrid(&[],&a[1..],tst,clean,pool);
        };
        if k>0 && m>1 {
            select(e);
            let q=tag[0];
            let near=|s: &mut Emit| {
                s.cx(b[m-1],q);
                s.x(b[m-1]);
                s.clt(&[b[m-1]],&a[1..],&b[..m-1],q,pool);
                s.x(b[m-1]);
            };
            near(e);
            e.ccx(fire,q,work);
            e.cx(work,tst);
            e.xs(&u);
            e.clt(&[work],&u,&v,tst,pool);
            e.xs(&u);
            e.ccx(fire,q,work);
            e.reverse(near);
            e.csub_mod(&[tst],b,a,pool);
            for i in 0..m { e.cswap(&[tst],a[i],b[i],pool); }
            e.cadd_mod(&[tst],&v,&u,pool);
            for i in 0..=k { e.cswap(&[tst],u[i],v[i],pool); }
            e.cx(tst,sign);
            e.cx(l[m],tst);
        } else {select(e);}
        e.cx(fire,r[m]);
        let norm=|s: &mut Emit| {
            s.reflected_shift(b,&tag,0,true,&[fire],Some(work),Some((&[fire],clean)),pool);
        };
        norm(e);
        let top=b[m-1];
        e.cx(fire,top);
        e.x(tst);
        inner_digit(e,fire,&[&b[..m-1],&[tst]].concat(),a,top,aux);
        e.x(tst);
        // Cache fire AND (shift >= 2*j). Interpolate odd thresholds
        // at their two uses, with an implicit zero at the right edge.
        let tab=[&[fire][..],&clean[..(m-1)/2]].concat();
        let mid=|s: &mut Emit, i: usize, bit: usize, out: u16| {
            let h=1usize<<bit;
            let lo=tab[(i-h)/2];
            if i+h<m {
                let hi=tab[(i+h)/2];
                s.cx(hi,out); s.cx(hi,lo);
                s.ccx(tag[bit],lo,out);
                s.cx(hi,lo);
            } else { s.ccx(tag[bit],lo,out); }
        };
        let fill=|s: &mut Emit| {
            for bit in (1..7).rev() {
                let h=1usize<<bit;
                for i in (h..m).step_by(2*h) { mid(s,i,bit,tab[i/2]); }
            }
        };
        fill(e);
        let gate=|s: &mut Emit, j: usize| {
            if j%2==0 { tab[j/2] } else { mid(s,j,0,tst); tst }
        };
        // In each group, the active digits form a prefix. The
        // remaining rows telescope, including on arbitrary data.
        let pad=&clean[(m-1)/2..];
        let sel=free[10];
        let windows=|s:&mut Emit,coeff:Option<(&[u16],&[u16])>,lo:usize,hi:usize| {
            let len=hi-lo;
            let k0=coeff.map_or(m-1-lo,|(v,_)|v.len());
            if len==1 {
                for i in lo..hi {
                    let ctl=gate(s,i+1);
                    if let Some((v,z))=coeff {
                        let off=m-2-i;
                        s.cswap(&[ctl],b[i],z[off+k0],pool);
                        inner_digit(s,ctl,v,&z[off..off+k0],b[i],aux);
                    } else {
                        let j=m-1-i;
                        inner_digit(s,ctl,&[&b[i+1..m-1],&[fire]].concat(),&a[..j],a[j],aux);
                        s.cswap(&[ctl],a[j],b[i],pool);
                    }
                    gate(s,i+1);
                }
                return;
            }
            let pulse=|s:&mut Emit,i:usize| {
                let ctl=gate(s,i+1);
                s.ccx(ctl,b[i],sel);
                gate(s,i+1);
            };
            for i in lo..hi {
                let ext=&pad[..=i-lo];
                let (src,dst,sign)=if let Some((v,z))=coeff {
                    let off=m-2-i;
                    ([v,ext].concat(),&z[off..m-1-lo+k0],z[off+k0])
                } else {
                    ([&b[i+1..m-1],&[fire],ext].concat(),&a[..m-lo],a[m-1-i])
                };
                if i==lo {
                    s.sub_mod(&src,dst);
                } else {
                    pulse(s,i-1);
                    for &q in dst {s.cx(sel,q);}
                    if coeff.is_none() {
                        // Dprev=2D+bit. Add the discarded bit on
                        // a positive row. The negative row
                        // uses no carry.
                        s.x(sel);
                        s.add_mod(&[&b[i..i+1],&src].concat(),&[&[sel],dst].concat());
                        s.cx(b[i],sel);
                        s.x(sel);
                    } else {s.add_mod(&src,dst);}
                    for &q in dst {s.cx(sel,q);}
                    pulse(s,i-1);
                }
                let ctl=gate(s,i+1);
                s.cx(ctl,b[i]);
                s.ccx(ctl,sign,b[i]);
                gate(s,i+1);
                if i+1==hi {
                    pulse(s,i);
                    s.x(sel);
                    s.cadd_mod(&[sel],&src,dst,pool);
                    s.x(sel);
                    pulse(s,i);
                }
            }
        };
        let chunks=|s:&mut Emit,coeff:Option<(&[u16],&[u16])>|{
            // Price both a single guarded digit and every feasible
            // signed block, including the final controlled repayment.
            let mut cost=vec![0usize;m];
            let mut next=vec![m-1;m];
            for i in (0..m-1).rev() {
                let k0=coeff.map_or(m-1-i,|(v,_)|v.len());
                let odd=usize::from(i%2==0);
                cost[i]=3*k0+7+2*odd+cost[i+1];
                next[i]=i+1;
                let mut sum=0;
                for h in 1..=pad.len().min(m-1-i) {
                    let width=k0+if coeff.is_some(){h}else{1};
                    let tap=usize::from((i+h)%2==1);
                    sum+=2*(width-1)+2*usize::from(coeff.is_none()&&h!=1)+3+6*tap;
                    let price=sum+3*width-2+cost[i+h];
                    if price<cost[i] {cost[i]=price;next[i]=i+h;}
                }
            }
            let mut i=0;
            while i<m-1 {
                windows(s,coeff,i,next[i]);
                i=next[i];
            }
        };
        chunks(e,None);
        let rotate=|s: &mut Emit, z: &[u16], left: bool| {
            s.reflected_shift(z,&tag,0,left,&[fire],Some(work),None,pool);
        };
        // The quotient is in the low zeros of the normalized divisor.
        // Align the coefficient once. At active step i its low digit
        // has static index m-2-i in z and the next high digit is free.
        rotate(e,l,true);
        let mut z: Vec<_>=l.iter().rev().copied().collect();
        z.rotate_right(m-1);
        e.x(work);
        let coeff=[&v[..k],&[work]].concat();
        e.reverse(|s|chunks(s,Some((&coeff,&z))));
        e.reverse(fill);
        e.reverse(|s| inner_digit(s,fire,&coeff,&z[m-1..n],top,aux));
        e.x(work);
        e.cx(fire,top);
        rotate(e,l,false);
        e.reverse(norm);
        e.cx(fire,r[m]);
        for i in 0..=n { e.cswap(&[fire],l[i],r[i],pool); }
        e.cx(fire,sign);
        e.cx(l[m],fire);
    }
}


// u = x-ceil(W/2), q = [u<0]. Then the next centered digit is
// 2u + q*(W mod 2) + (2q-1)*floor(W/2). At the first set column
// of W the reduced value determines q, including on even moduli.
fn scaled_run(e:&mut Emit,x:&[u16],w:&[u16],q:u16,count:usize,low:Option<&[u16]>,d:&[u16]) {
    let a=&w[1..];
    let mut z=x.to_vec();
    let center=|s:&mut Emit| {
        s.xs(a);
        s.add_cout(a,&x[..127],x[127]);
        s.xs(a);
        s.x(x[127]);
        s.x(w[0]);s.cinc_dirty(&w[..1],x,d);s.x(w[0]);
    };
    center(e);
    let propagate=|s:&mut Emit| {
        for j in 1..31 {s.x(w[j]);s.ccx(w[j],d[j],d[j+1]);s.x(w[j]);}
    };
    for step in 1..=count {
        z.rotate_right(1);
        e.cx(z[0],q);
        e.cx(q,z[0]);
        e.ccx(q,w[0],z[0]);
        e.x(q);
        for &b in &z {e.cx(q,b);}
        e.add_cout(a,&z[..127],z[127]);
        for &b in &z {e.cx(q,b);}
        e.x(q);
        let mask=|s:&mut Emit| {
            for j in 0..32 {
                s.cx(w[j+1],z[j]);
                if let Some(p)=low {
                    if j>=step {s.cx(p[j-step],z[j]);}
                    if j>step {s.cx(p[j-step-1],z[j]);}
                }
            }
        };
        mask(e);
        // Xor the data digit at the first one of W. The initial
        // dirty ladder cancels between the two reads.
        let read=|s:&mut Emit| {
            for j in 1..32 {
                s.cx(z[j-1],z[j]);s.ccx(z[j],d[j],q);s.cx(z[j-1],z[j]);
            }
        };
        e.cx(z[0],q);
        read(e);
        e.reverse(propagate);
        e.x(d[1]);e.cx(w[0],d[1]);
        propagate(e);read(e);
        mask(e);
    }
    if count%2==1 {
        e.reverse(propagate);
        e.x(d[1]);e.cx(w[0],d[1]);
        propagate(e);
    }
    e.crot_left(&[],&z,count%128,d);
    e.reverse(center);
}

// Accumulate the 64-bit slice at weight 31. Suffixes above the
// modulus length contain parked quotient bits, excluded from the sum.
fn scaled_slice(e:&mut Emit,x:&[u16],w:&[u16],u:&[u16],upper:bool,f:u16,d:&[u16]) {
    let lo=&x[31..95];
    let hi=&x[95..];
    let (tap,pool)=(d[0],&d[1..]);
    let park=|s:&mut Emit| {
        if !upper {return;}
        let bank=&pool[..27];
        let ladder=|t:&mut Emit| {
            for i in (100..126).rev(){t.ccx(w[i],bank[i-99],bank[i-100]);}
        };
        let pulse=|t:&mut Emit|{
            t.reverse(ladder); t.ccx(w[127],w[126],bank[26]);ladder(t);
        };
        let read=|t:&mut Emit|{
            for i in 100..127 {t.cswap(&[bank[i-100]],u[i],x[i+1],&[]);}
        };
        s.xs(&w[100..]);
        read(s);pulse(s);read(s);pulse(s);
        s.xs(&w[100..]);
    };
    let add=|s:&mut Emit,c:u16| {
        park(s);
        s.add_cout(if upper {&u[64..]}else{&u[..64]},lo,c);
        if upper {
            s.x(w[127]);
            s.cdec_dirty(&[w[127],u[127]],&[lo[63],c],pool);
            s.x(w[127]);
        }
        park(s);
    };
    let borrow=|s:&mut Emit,nonzero:bool| {
        let read=|v:&mut Emit|{
            if nonzero {v.cx(tap,f);}
            v.zero_test(&[tap],hi,f,pool);
        };
        read(s);s.reverse(|v|add(v,tap));read(s);add(s,tap);
    };
    add(e,f);
    e.cinc_dirty(&[f],hi,d);
    borrow(e,true);
    e.cge(&[],x,w,f,d);
    e.csub_mod(&[f],w,x,d);
    borrow(e,false);
}

fn scaled_poly(e:&mut Emit,x:&[u16],w:&[u16],u:&[u16],q:u16,d:&[u16]){
    for i in 64..128 {
        e.cx(u[i],x[i-33]);
        if i>=100 {e.zero_test(&[u[i]],&w[i..],x[i-33],d);}
    }
    let mut prev=320;
    for (k,j,neg) in [(0,256,false),(64,32,true),(64,10,true),(64,6,false),
                      (64,4,true),(64,0,true),(0,32,true),(0,10,true),
                      (0,6,false),(0,4,true),(0,0,true)] {
        scaled_run(e,x,w,q,prev-(k+j),None,d);
        let term=|s:&mut Emit|scaled_slice(s,x,w,u,k==64,q,d);
        if neg {e.reverse(term);} else {term(e);}
        prev=k+j;
    }
    // The low 31 product digits are -977*u. For a step i<=v2(W)
    // these supply the two low-product taps needed by the inverse.
    let low=|s:&mut Emit|{
        for i in (0..30).rev() {
            s.cadd_const_u64(&[u[i]],&u[i+1..31],((1u64<<30)-489)&((1u64<<(30-i))-1),d);
        }
    };
    low(e);
    e.reverse(|s|scaled_run(s,x,w,q,31,Some(&u[..31]),d));
    e.reverse(low);
}

/// Option A `Q = 623` (`max_q = 622`) `Sym-(128, 128)` `t_final` recovery with one clean helper for the repeated q499 argument.
pub fn emit_t_final_sym128_2h(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    h2: [u16; 2],
    dpool: &[u16],
    b_t0: u16,
    b_cwrap: u16,
) {
    emit_t_final_sym128_2h_ex(e, r_reg, t_big, t_out, h2, dpool, b_t0, b_cwrap, false);
}

#[allow(clippy::too_many_arguments)]
pub fn emit_t_final_sym128_2h_ex(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    h2: [u16; 2],
    dpool: &[u16],
    b_t0: u16,
    b_cwrap: u16,
    mutant_drop_repay: bool,
) {
    if h2[1]!=h2[0] {
        return final_pair(e,r_reg,t_big,t_out,h2,dpool,b_t0,b_cwrap,mutant_drop_repay);
    }
    assert_eq!(dpool.len(),237);
    let n = 128usize;
    assert_eq!(r_reg.len(), n);
    assert_eq!(t_big.len(), n);
    assert_eq!(t_out.len(), n);
    let g = h2[0];
    let a = dpool[235];
    let b = dpool[236];
    let dp234 = &dpool[..234];
    let slots = [b_t0, 63226, 63227, 63228];

    // Phase A (Step 1): Direct 1x divmod + sh-loop using real clean [g, t_out[99]] (ZERO sector()!).
    {
        let q = &t_out[..29];
        e.nonzero_test(&[], &t_big[99..], g, dpool);
        e.divmod_inplace_any_d(&[g], r_reg, t_big, q, t_out[99], Some(t_out[29]), dpool);
        e.nonzero_test(&[], &t_big[99..], g, dpool);
        for sh in 0..=28usize {
            let j = n - sh;
            let gate = |s: &mut Emit| {
                s.xs(&t_big[j..]);
                s.mcx_dirty(&t_big[j - 1..], g, dpool);
                s.xs(&t_big[j..]);
            };
            gate(e);
            for i in 0..sh { e.cswap(&[g], q[i], t_out[j + i], dpool); }
            if sh != 11 { e.cswap(&[g], q[sh], t_out[11], dpool); }
            gate(e);
        }
    }

    // Phase B (Steps 2+3+4+5a): Conjugate C_g(Step 3) by R = shift_in + relay_2n1_canonical(fwd)
    // in plain mode (R^dagger * I * R = I identically on all 3 wrong sectors!).
    let shift_out = |s: &mut Emit| {
        for i in 1..127usize {
            s.cx(t_big[i], t_big[i + 1]);
            s.cx(t_big[i + 1], t_big[i]);
            s.cx(t_big[i], t_big[i + 1]);
        }
        s.cx(t_big[127], a);
        s.cx(a, t_big[127]);
        s.cx(t_big[127], a);
    };
    let mut l_2n1: Vec<i32> = Vec::with_capacity(n);
    l_2n1.push(t_big[0] as i32);
    for i in 2..n { l_2n1.push(t_big[i] as i32); }
    l_2n1.push(a as i32);
    let mut r_vec: Vec<i32> = r_reg.iter().map(|&q| q as i32).collect();
    r_vec.push(b as i32);
    let loan_vec: Vec<i32> = dp234.iter().map(|&q| q as i32).collect();
    let rel_cfg_fwd = relay::Relay2n1Cfg {
        n,
        l: l_2n1,
        r: r_vec,
        loan: loan_vec,
        sign: Some(t_big[1] as i32),
        back: false,
        all_gcd: false,
        no_prelude: false,
    };
    let r_rows = e.capture(|s| {
        s.reverse(shift_out);
        relay::emit_2n1_canonical(&rel_cfg_fwd, &[], |kind, x, y, t| match kind {
            0 => s.x(t),
            1 => s.cx(y, t),
            _ => s.ccx(x, y, t),
        })
        .expect("emit_t_final_1h: relay_2n1_canonical fwd 128");
    });

    // Capture Step 3 (W) and Step 5a (s5a) once!
    let mut l_u16 = t_big.to_vec(); l_u16.push(a);
    let mut r_u16 = r_reg.to_vec(); r_u16.push(b);
    let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_u16[j]).collect();
    let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_u16[j]).collect();
    let w_rows = e.capture(|u| {
        let apply_sign = |s: &mut Emit, sg: u16| {
            s.xs(&w_lsb);
            s.cadd_mod(&[sg], &w_lsb, &u_lsb, dp234);
            s.xs(&w_lsb);
            for &q in &u_lsb { s.cx(sg, q); }
        };
        let toggle_sign_from_usigned = |s: &mut Emit, sg: u16| {
            let high = u_lsb[n - 1];
            s.cx(high, sg);
            s.x(high);
            s.clt(&[high], &w_lsb[1..n], &u_lsb[..n - 1], sg, dp234);
            s.x(high);
        };
        let en_even = t_big[0];
        let park_q_hi = |s: &mut Emit| {
            for sh in 1..=28usize {
                let j = n - sh;
                let toggle_en_sh = |t: &mut Emit| {
                    t.xs(&w_lsb[j..n]);
                    t.mcx_dirty(&w_lsb[j - 1..n], en_even, dp234);
                    t.xs(&w_lsb[j..n]);
                };
                toggle_en_sh(s);
                for i in j..n { s.cswap(&[en_even], t_out[i], u_lsb[i], dp234); }
                toggle_en_sh(s);
            }
        };
        // 3a: t_big[1] == sign_out, r_reg[0] == 0 -> move sign_out to r_reg[0] so t_big[1] == 0 (u_pos[127]).
        u.cx(t_big[1], r_reg[0]);
        u.cx(r_reg[0], t_big[1]);
        apply_sign(u, r_reg[0]);
        toggle_sign_from_usigned(u, r_reg[0]);
        u.cswap(&[], t_out[11], r_reg[0], dp234);
        // 3b + 3c + 3d
        u.x(en_even);
        park_q_hi(u);
        scaled_poly(u, t_out, &w_lsb, &u_lsb, en_even, dp234);
        park_q_hi(u);
        u.x(en_even);
        // 3e: Hmr(t_out[0]), park q_top into t_out[0], un-apply sign_out -> t_big[1] = sign_out, r_reg[0] = 0!
        u.hmr(t_out[0], b_t0);
        u.cswap(&[], r_reg[0], t_out[0], dp234);
        toggle_sign_from_usigned(u, r_reg[0]);
        u.reverse(|sub| apply_sign(sub, r_reg[0]));
        u.cx(r_reg[0], t_big[1]);
        u.cx(t_big[1], r_reg[0]);
    });
    let s5a_rows = e.capture(|u| {
        u.cswap(&[], a, t_out[0], dp234);
        u.cx(t_big[127], b);
        u.cadd_mod(&[b, a], t_big, r_reg, dp234);
        u.cx(b, a);
        u.clt(&[b], r_reg, t_big, a, dp234);
        u.x(b);
        u.cswap(&[b], a, r_reg[127], dp234);
        u.x(b);
        u.cx(t_big[127], b);
    });
    for j in 0..4usize {
        let label = |s: &mut Emit| { if j & 1 != 0 { s.x(a); } if j & 2 != 0 { s.x(b); } };
        let flag = |s: &mut Emit| { s.x(a); s.x(b); s.ccx(a, b, g); s.x(a); s.x(b); };
        label(e);
        flag(e);
        for &r in &r_rows { e.push(r); }
        sector_body(e, a, b, g, j, &w_rows, Some(slots[j]));
        for &r in r_rows.iter().rev() { e.push(r); }
        sector_body(e, a, b, g, j, &s5a_rows, Some(slots[j]));
        flag(e);
        label(e);
    }
    drop(r_rows);
    drop(w_rows);
    drop(s5a_rows);

    // Phase C (Part 2: Step 5b + 5c + Step 6) — reuse existing final_pair suffix for now!
    let rows_all = e.capture(|u| final_pair_part2(u, r_reg, t_big, t_out, [a, b], &dpool[..235], b_t0, b_cwrap, mutant_drop_repay));
    for j in 0..4usize {
        sector(e, a, b, g, j, &rows_all, false, Some(slots[j]));
    }
    for slot in slots { e.bstore0(slot); }
}

fn final_pair(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    h2: [u16; 2],
    dpool: &[u16],
    b_t0: u16,
    b_cwrap: u16,
    mutant_drop_repay: bool,
) {
    let n = 128usize;
    assert_eq!(r_reg.len(), n);
    assert_eq!(t_big.len(), n);
    assert_eq!(t_out.len(), n);
    let single=dpool.len()==235;
    assert!(single || dpool.len()>=237);
    let loan=dpool[234];
    let dpool=if single { &dpool[..234] } else { dpool };
    let [h0, h1] = h2;

    // One variable-divisor pass for bit lengths 100 through 128.
    // The output is still empty, so use its low end for all digits.
    let q=&t_out[..29];
    e.nonzero_test(&[],&t_big[99..],h0,dpool);
    e.divmod_inplace_any_d(&[h0],r_reg,t_big,q,h1,Some(t_out[29]),dpool);
    e.nonzero_test(&[],&t_big[99..],h0,dpool);
    for sh in 0..=28usize {
        let j=n-sh;
        let gate=|s: &mut Emit| {
            s.xs(&t_big[j..]);
            s.mcx_dirty(&t_big[j-1..],h0,dpool);
            s.xs(&t_big[j..]);
        };
        gate(e);
        for i in 0..sh { e.cswap(&[h0],q[i],t_out[j+i],dpool); }
        if sh!=11 { e.cswap(&[h0],q[sh],t_out[11],dpool); }
        gate(e);
    }

    // Step 2: Prelude + `inner_walk` (`fire_fwd = t_out[12]`, `q_top` untouched in `t_out[11]`!)
    let mut l_vec: Vec<i32> = t_big.iter().map(|&q| q as i32).collect();
    l_vec.push(h0 as i32);
    let mut r_vec: Vec<i32> = r_reg.iter().map(|&q| q as i32).collect();
    r_vec.push(h1 as i32);
    let loan_vec: Vec<i32> = dpool.iter().map(|&q| q as i32).collect();
    let sign_q = t_out[7];

    {
        let high = r_reg[n - 1];
        e.cx(high, sign_q);
        e.x(high);
        e.clt(&[high], &t_big[1..n], &r_reg[..n - 1], sign_q, dpool);
        e.x(high);
        e.xs(t_big);
        e.cadd_mod(&[sign_q], t_big, r_reg, dpool);
        e.xs(t_big);
        for &q in r_reg {
            e.cx(sign_q, q);
        }
        e.x(h1);
    }
    inner_walk(e,&[t_big,&[h0]].concat(),&[r_reg,&[h1]].concat(),t_out,dpool);
    e.x(sign_q);

    // Step 3: Exact `t_final = (P * u_signed) mod T_final` into `t_out[0..j]` with `q_top` parked in `r_reg[0]`!
    let u_lsb: Vec<u16> = (1..=n).rev().map(|j| l_vec[j] as u16).collect();
    let w_lsb: Vec<u16> = (1..=n).rev().map(|j| r_vec[j] as u16).collect();
    let apply_sign = |e: &mut Emit, sg: u16| {
        e.xs(&w_lsb);
        e.cadd_mod(&[sg], &w_lsb, &u_lsb, dpool);
        e.xs(&w_lsb);
        for &q in &u_lsb {
            e.cx(sg, q);
        }
    };
    let toggle_sign_from_usigned = |e: &mut Emit, sg: u16| {
        let high = u_lsb[n - 1];
        e.cx(high, sg);
        e.x(high);
        e.clt(&[high], &w_lsb[1..n], &u_lsb[..n - 1], sg, dpool);
        e.x(high);
    };
    // 3a: Apply `sign_out` (clears `t_out[7] -> 0`), park `q_top` from `t_out[11]` into clean `r_reg[0]`!
    apply_sign(e, sign_q);
    toggle_sign_from_usigned(e, sign_q);
    e.cswap(&[], t_out[11], r_reg[0], dpool);

    // 3b: Flip `t_big[0]` (`1 -> 0` globally clean!) and park `q_0[0..sh]` into `u_lsb[j..128]`.
    let en_even = t_big[0];
    e.x(en_even);
    let park_q_hi = |e: &mut Emit| {
        for sh in 1..=28usize {
            let j = n - sh;
            let toggle_en_sh = |e: &mut Emit| {
                e.xs(&w_lsb[j..n]);
                e.mcx_dirty(&w_lsb[j - 1..n], en_even, dpool);
                e.xs(&w_lsb[j..n]);
            };
            toggle_en_sh(e);
            for i in j..n {
                e.cswap(&[en_even], t_out[i], u_lsb[i], dpool);
            }
            toggle_en_sh(e);
        }
    };
    park_q_hi(e);

    scaled_poly(e,t_out,&w_lsb,&u_lsb,en_even,dpool);

    // 3d: Unpark `q_0[0..sh]` back into `t_out[j..128]`, restore `t_big[0] = 1`.
    park_q_hi(e);
    e.x(en_even);

    // 3e: `Hmr(t_out[0], b_t0)`, move `q_top` `r_reg[0] -> t_out[0]` (`r_reg[0] = 0` CLEAN!),
    //     un-apply `sign_out` via `r_reg[0]`, move `sign_out` `r_reg[0] -> t_big[1]` (`u_pos < 2^{127} => t_big[1] == 0`!)!
    e.hmr(t_out[0], b_t0);
    e.cswap(&[], r_reg[0], t_out[0], dpool);
    toggle_sign_from_usigned(e, r_reg[0]);
    e.reverse(|sub| apply_sign(sub, r_reg[0]));
    e.cx(r_reg[0], t_big[1]);
    e.cx(t_big[1], r_reg[0]);
    // Now `r_reg[0] == 0` CLEAN, `t_big[1] == sign_out`, `t_out[0] == q_top`!

    // Step 4: EXACT `258`-wire signed `Relay2n1Cfg(n = 128, sign = Some(t_big[1]), back = true)`!
    let mut l_2n1: Vec<i32> = Vec::with_capacity(n);
    l_2n1.push(t_big[0] as i32);
    for i in 2..n {
        l_2n1.push(t_big[i] as i32);
    }
    l_2n1.push(h0 as i32);
    let rel_cfg = relay::Relay2n1Cfg {
        n,
        l: l_2n1,
        r: r_vec, // `[r_reg[0..128], h1]`, len = 129!
        loan: loan_vec,
        sign: Some(t_big[1] as i32),
        back: true,
        all_gcd: false,
        no_prelude: false,
    };
    relay::emit_2n1_stream(&rel_cfg, |kind, a, b, t| match kind {
        0 => e.x(t),
        1 => e.cx(b, t),
        _ => e.ccx(a, b, t),
    })
    .expect("emit_t_final_sym128_2h: relay_2n1 rev 128");
    // Un-shift `[t_big[1]=0, t_big[2..128]=T[1..127], h0=T[127]]` -> `t_big[0..128] = T_final`, `h0 = 0`!
    for i in 1..127usize {
        e.cx(t_big[i], t_big[i + 1]);
        e.cx(t_big[i + 1], t_big[i]);
        e.cx(t_big[i], t_big[i + 1]);
    }
    e.cx(t_big[127], h0);
    e.cx(h0, t_big[127]);
    e.cx(t_big[127], h0);
    e.cswap(&[], h0, t_out[0], dpool);
    // Now: `t_big = T_final`, `r_reg = r_0`, `t_out[0] = 0`, `h0 = q_top`, `h1 = 0`!

    // Step 5a: Undo `sh == 0` (`t_big[127] == 1`) of `divmod_loop` & park `q_top(sh >= 1)` into `r_reg[127]`!
    e.cx(t_big[127], h1);
    e.cadd_mod(&[h1, h0], t_big, r_reg, dpool);
    e.cx(h1, h0);
    e.clt(&[h1], r_reg, t_big, h0, dpool);
    e.x(h1);
    e.cswap(&[h1], h0, r_reg[127], dpool);
    e.x(h1);
    e.cx(t_big[127], h1);
    // Now `h0 = h1 = 0` GLOBALLY CLEAN!

    // Step 5b: `T_final` odd (`en_odd = t_big[0] == 1`) parity recovery on STRICTLY `[h0, h1]`!
    if single { e.bstore0(NONE); }
    let en_odd = t_big[0];
    {
        let d_lo = &dpool[0..127];
        let dp_rest = &dpool[127..];
        let td = dp_rest[0];
        let dp_u = &dp_rest[1..];
        let mut base_pool: Vec<u16> = Vec::with_capacity(dp_rest.len() + 99 + 98 + 98);
        base_pool.extend_from_slice(dp_rest);
        base_pool.extend_from_slice(&r_reg[0..99]);
        base_pool.extend_from_slice(&t_out[1..99]);
        base_pool.extend_from_slice(&t_big[1..99]);
        let m_top = t_big[127];

        // 5b.1: Park `d_lo[j..127]` <-> `r_reg[j..127]` for `sh = 2..=28` (uses `h0` as tgt, `&[h1]` clean spare).
        let park_d_hi = |e: &mut Emit| {
            for sh in 2..=28usize {
                let j = n - sh;
                let toggle_hi = |e: &mut Emit| {
                    e.xs(&t_big[j..n]);
                    e.mcx_hybrid(&t_big[j - 1..n], h0, &[h1], dp_rest);
                    e.xs(&t_big[j..n]);
                };
                toggle_hi(e);
                for i in j..127usize {
                    e.cswap(&[h0], d_lo[i], r_reg[i], dp_rest);
                }
                toggle_hi(e);
            }
        };
        park_d_hi(e);

        // 5b.2: Reduce `d_lo` into `[0, M)` for `sh >= 1` (`h1 = c_red`, `h1 === 0` for `sh == 0`!).
        e.x(m_top);
        cge_any_m_prefix_n(e, &[m_top], d_lo, &t_big[..127], 127, false, h1, dp_rest);
        e.csub_mod(&[h1], &t_big[..127], d_lo, dp_rest);
        e.x(m_top);

        // Zero-scratch `toggle_c_wrap_0scr(e, dst)`: XORs `en_odd & [D + r_0 >= M]` into `dst` (ZERO extra clean qubit!).
        let toggle_gt_td = |e: &mut Emit| {
            cge_odd_m_prefix_n(e, &[en_odd, m_top, r_reg[127]], &r_reg[..127], &t_big[..127], 127, false, td, dp_u);
        };
        let toggle_not_gt_td = |e: &mut Emit| {
            e.ccx(en_odd, m_top, td);
            toggle_gt_td(e);
        };

        let toggle_c_wrap_0scr = |e: &mut Emit, dst: u16| {
            // Part A (`sh == 0`, `m_top == 1`, `d_reg128 = [d_lo, h1]`): 2-pass dirty `td` on `!gt` & `gt`!
            let mut d_reg128 = Vec::with_capacity(128);
            d_reg128.extend_from_slice(d_lo);
            d_reg128.push(h1);
            let check_sum_td = |e: &mut Emit| {
                cge_odd_m_prefix_n(e, &[en_odd, m_top, td, h1], d_lo, &t_big[..127], 127, false, dst, dp_u);
                e.clt(&[en_odd, m_top, td], &d_reg128, r_reg, dst, dp_u);
            };
            // Case `!gt` (`r_0 = r_reg`): `toggle_not_gt_td` only reads `r_reg`, commutes with `cadd_mod` into `d_reg128`!
            e.cadd_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_u);
            toggle_not_gt_td(e);
            check_sum_td(e);
            toggle_not_gt_td(e);
            check_sum_td(e);
            e.csub_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_u);
            // Case `gt` (`r_0 = r_reg - M`), avoiding overlap between `ctrls = [en_odd=t_big[0], m_top=t_big[127]]` and `t_big`:
            let sub_tbig_sh0 = |e: &mut Emit| {
                e.cdec_dirty(&[en_odd, m_top], r_reg, dp_u);
                csub_asym_dirty_mc(e, &[en_odd, m_top], &t_big[1..127], &r_reg[1..128], dp_u);
                e.ccx(en_odd, m_top, r_reg[127]);
            };
            let eval_sub_pass = |e: &mut Emit| {
                sub_tbig_sh0(e);
                e.cadd_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_u);
                check_sum_td(e);
                e.csub_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_u);
                e.reverse(sub_tbig_sh0);
            };
            toggle_gt_td(e);
            eval_sub_pass(e);
            toggle_gt_td(e);
            eval_sub_pass(e);

            // Part B (`sh >= 1`, `m_top == 0`, `r_reg[0..127] = r_0`): ZERO scratch qubit needed!
            let add_r0_127 = |e: &mut Emit| {
                e.x(m_top);
                cadd_asym_dirty_mc(e, &[en_odd, m_top], &r_reg[0..99], d_lo, dp_rest);
                e.cadd_mod(&[en_odd, m_top], &r_reg[99..127], &d_lo[99..127], dp_rest);
                e.x(m_top);
                for sh in 2..=28usize {
                    let j = n - sh;
                    e.xs(&t_big[j..n]);
                    let mut cc = Vec::with_capacity(sh + 2);
                    cc.push(en_odd);
                    cc.extend_from_slice(&t_big[j - 1..n]);
                    e.csub_mod(&cc, &r_reg[j..127], &d_lo[j..127], dp_rest);
                    e.xs(&t_big[j..n]);
                }
            };
            add_r0_127(e);
            e.x(m_top);
            cge_odd_m_prefix_n(e, &[en_odd, m_top], d_lo, &t_big[..127], 127, false, dst, dp_rest);
            e.x(m_top);
            // At lengths below 127 both reduced inputs fit 126
            // bits. Only the full 127-bit sum can wrap.
            e.x(m_top);
            e.clt(&[en_odd,m_top,t_big[126]],d_lo,&r_reg[..127],dst,dp_rest);
            e.x(m_top);
            e.reverse(add_r0_127);
        };

        // 5b.4: Single-pass 127/128-bit `add_mod_full_2h` using `h0` as scratch and `h1` as `c_red / d[127]`!
        let add_mod_full_2h = |e: &mut Emit| {
            let dp_1 = make_dirty(&base_pool, &[], &[&[h0, h1, m_top], d_lo, t_big]);
            e.reverse(|s|odd_run(s,d_lo,h1,t_big,h0,dp_rest,198));
            // The first product enters at weight 198. Advance the
            // affine constant by 58 places and omit both empty sweeps.
            // On the observed (odd) sector, M[0] supplies a unit digit.
            add_at_58(e,t_big,d_lo,h1,h0,dp_rest);
            e.reverse(|sub| terminal_high_product(sub,r_reg,t_out,t_big,d_lo,h1,h0,dp_rest));
            for p_idx in (0..198usize).rev() {
                if p_idx>128 {continue;}
                if p_idx==128 {odd_run(e,d_lo,h1,t_big,h0,dp_rest,70);}
                else {single_odd(e,d_lo,h1,t_big,h0,dp_rest);}
                if p_idx == 32 || p_idx == 10 || p_idx == 4 || p_idx == 0 {
                    e.reverse(|sub| unit_odd(sub, &[], d_lo, h1, t_big, h0, &dp_1));
                } else if p_idx == 6 {
                    unit_odd(e, &[], d_lo, h1, t_big, h0, &dp_1);
                }
                if (100..=128).contains(&p_idx) {
                    let j=p_idx-1;
                    e.reverse(|s|slice_odd(s,r_reg[j],j,&t_out[1..99],d_lo,h1,t_big,h0,dp_rest));
                }
                if (1..=127).contains(&p_idx) {
                    e.reverse(|s|slice_odd(s,t_out[p_idx],p_idx,&r_reg[..99],d_lo,h1,t_big,h0,dp_rest));
                }
            }
        };

        // 5b.5: Zero-scratch `xor_ctz_parity_2h(e, cwrap_q, dst)` (`sh >= 1` direct, `sh == 0` 2-pass `td`)!
        let mut dp_ctz_u: Vec<u16> = Vec::with_capacity(dp_u.len() + n - 1);
        dp_ctz_u.extend_from_slice(dp_u);
        dp_ctz_u.extend_from_slice(&t_out[1..n]);

        let xor_ctz_parity_2h = |e: &mut Emit, cwrap_q: u16, dst: u16| {
            // Part 1 (`sh >= 1`, `m_top == 0`, `r_reg[0..127] = r_0`):
            e.x(m_top);
            e.x(cwrap_q);
            xor_first_one_dirty(e, &[en_odd, m_top, cwrap_q], &r_reg[..127], d_lo, dst, &dp_ctz_u);
            e.x(cwrap_q);
            for m_i in 0..127usize {
                e.cx(t_big[m_i], r_reg[m_i]);
            }
            xor_first_one_dirty(e, &[en_odd, m_top, cwrap_q], &r_reg[..127], d_lo, dst, &dp_ctz_u);
            for m_i in 0..127usize {
                e.cx(t_big[m_i], r_reg[m_i]);
            }
            e.x(m_top);

            // Part 2 (`sh == 0`, `m_top == 1`): 2-pass dirty `td` on `!gt` & `gt`!
            let mut d128 = d_lo.to_vec();
            d128.push(h1);
            let emit_sh0_body = |e: &mut Emit| {
                e.x(cwrap_q);
                xor_first_one_dirty(e, &[en_odd, m_top, td, cwrap_q], r_reg, &d128, dst, &dp_ctz_u);
                e.x(cwrap_q);

                for m_i in 0..n {
                    e.cx(t_big[m_i], r_reg[m_i]);
                }
                xor_first_one_dirty(e, &[en_odd, m_top, td, cwrap_q], r_reg, &d128, dst, &dp_ctz_u);
                for m_i in 0..n {
                    e.cx(t_big[m_i], r_reg[m_i]);
                }
            };
            // Case `!gt`:
            toggle_not_gt_td(e);
            emit_sh0_body(e);
            toggle_not_gt_td(e);
            emit_sh0_body(e);
            // Case `gt`:
            let sub_tbig_sh0 = |e: &mut Emit| {
                e.cdec_dirty(&[en_odd, m_top], r_reg, dp_u);
                csub_asym_dirty_mc(e, &[en_odd, m_top], &t_big[1..127], &r_reg[1..128], dp_u);
                e.ccx(en_odd, m_top, r_reg[127]);
            };
            let eval_sh0_gt = |e: &mut Emit| {
                sub_tbig_sh0(e);
                emit_sh0_body(e);
                e.reverse(sub_tbig_sh0);
            };
            toggle_gt_td(e);
            eval_sh0_gt(e);
            toggle_gt_td(e);
            eval_sh0_gt(e);
        };

        // Execute the exact 2-helper Step 5b parity sequence (`+1` repaid `b_cwrap`, `0` extra lambda!):
        if single {
            // Parity is affine in the one-bit wrap input. Evaluate at 0, L and L xor wrap.
            let run=|s:&mut Emit,back:bool|{
                s.bstore0(NONE-1);
                if back { s.reverse(add_mod_full_2h); } else { add_mod_full_2h(s); }
                s.bstore0(NONE-1);
            };
            run(e,false);
            xor_ctz_parity_2h(e,h0,t_out[0]);
            xor_ctz_parity_2h(e,loan,t_out[0]);
            run(e,true);
            toggle_c_wrap_0scr(e,loan);
            run(e,false);
            xor_ctz_parity_2h(e,loan,t_out[0]);
            run(e,true);
            toggle_c_wrap_0scr(e,loan);
            toggle_c_wrap_0scr(e,h0);
            xor_ctz_parity_2h(e,h0,t_out[0]);
            toggle_c_wrap_0scr(e,h0);
        } else {
        toggle_c_wrap_0scr(e, t_out[0]);               // `t_out[0] = c_wrap(D_orig)`, `h0 = 0` CLEAN
        add_mod_full_2h(e);                            // `d_lo = D_new`, `h0 = 0` CLEAN
        xor_ctz_parity_2h(e, t_out[0], h0);            // `h0 = c_bit(D_new, c_wrap)`
        e.cswap(&[], t_out[0], h0, dp_rest);           // `t_out[0] = c_bit(D_new)`, `h0 = c_wrap`
        e.hmr(h0, b_cwrap);                            // `h0 = 0` CLEAN (`b_cwrap` temporary Hmr!)
        e.reverse(|sub| add_mod_full_2h(sub));         // `d_lo = D_orig`, `h0 = 0` CLEAN
        toggle_c_wrap_0scr(e, h0);                     // `h0 = c_wrap(D_orig)`
        e.z_c(h0, b_cwrap);                            // Repay & clear `b_cwrap`!
        e.bstore0(b_cwrap);
        xor_ctz_parity_2h(e, h0, t_out[0]);            // `t_out[0] = c_bit(D_new) ^ c_bit(D_orig) == t_final[0]`!
        toggle_c_wrap_0scr(e, h0);                     // `h0 = 0` CLEAN!

        // 5b.7: Restore `d_lo` (`h1 = c_red -> 0`) and unpark `d_lo[j..127]` <-> `r_reg[j..127]`:
        }
        e.x(m_top);
        e.cadd_mod(&[h1], &t_big[..127], d_lo, dp_rest);
        cge_any_m_prefix_n(e, &[m_top], d_lo, &t_big[..127], 127, false, h1, dp_rest);
        e.x(m_top);
        park_d_hi(e);
    }

    // 5a (deferred): `T_final` even (`t_big[0] == 0`) => `t_final[0] == 1`!
    e.x(en_odd);
    e.cx(en_odd, t_out[0]);
    e.x(en_odd);

    // 5c: Repay `b_t0` phase and clear `b_t0` via `BitStore0`!
    if !mutant_drop_repay {
        e.z_c(t_out[0], b_t0);
    }
    e.bstore0(b_t0);

    // Step 6: Unpark `q_top(sh >= 1)` from `r_reg[127]` -> `h0` and reverse `divmod_loop` for `sh = 1..=28`
    // using `h1 = en_sh` and `q_s = t_out[s + j]` directly (strictly 2 helpers, `h0` & `h1` disjoint!).
    e.x(t_big[127]);
    e.cswap(&[t_big[127]], h0, r_reg[127], dpool);
    e.x(t_big[127]);
    // The top sh bits of the remainder are vacant. Move the
    // parked quotient into these slots and restore the division
    // in four normalized bands, retaining low-to-high digit order.
    for sh in 1..=28 {
        let j=n-sh;
        let gate=|s:&mut Emit|{
            s.xs(&t_big[j..]);
            s.mcx_dirty(&t_big[j-1..],h1,dpool);
            s.xs(&t_big[j..]);
        };
        gate(e);
        for i in j..n {e.cswap(&[h1],t_out[i],r_reg[i],dpool);}
        gate(e);
    }
    let x=[r_reg,&[h0]].concat();
    for (lo,hi) in [(6,29),(3,6),(2,3),(1,2)] {
        let gate=|s:&mut Emit|{
            s.zero_test(&[],&t_big[n-lo..],h1,dpool);
            s.zero_test(&[],&t_big[n-hi..],h1,dpool);
        };
        gate(e);
        e.reverse(|s|quotient_window(s,h1,&x,t_big,lo,hi,dpool,false));
        gate(e);
    }
}

#[allow(clippy::too_many_arguments)]
fn final_pair_part2(
    e: &mut Emit,
    r_reg: &[u16],
    t_big: &[u16],
    t_out: &[u16],
    h2: [u16; 2],
    dpool: &[u16],
    b_t0: u16,
    b_cwrap: u16,
    mutant_drop_repay: bool,
) {
    let n = 128usize;
    let single = dpool.len() == 235;
    assert!(single);
    let loan = dpool[234];
    let dpool = &dpool[..234];
    let [h0, h1] = h2;
    let _ = b_cwrap;
    let en_odd = t_big[0];
    {
        let d_lo = &dpool[0..127];
        let dp_rest = &dpool[127..];
        let td = dp_rest[0];
        let dp_u = &dp_rest[1..];
        let mut base_pool: Vec<u16> = Vec::with_capacity(dp_rest.len() + 99 + 98 + 98);
        base_pool.extend_from_slice(dp_rest);
        base_pool.extend_from_slice(&r_reg[0..99]);
        base_pool.extend_from_slice(&t_out[1..99]);
        base_pool.extend_from_slice(&t_big[1..99]);
        let m_top = t_big[127];

        // 5b.1: Park `d_lo[j..127]` <-> `r_reg[j..127]` for `sh = 2..=28` (uses `h0` as tgt, `&[h1]` clean spare).
        let park_d_hi = |e: &mut Emit| {
            for sh in 2..=28usize {
                let j = n - sh;
                let toggle_hi = |e: &mut Emit| {
                    e.xs(&t_big[j..n]);
                    e.mcx_hybrid(&t_big[j - 1..n], h0, &[h1], dp_rest);
                    e.xs(&t_big[j..n]);
                };
                toggle_hi(e);
                for i in j..127usize {
                    e.cswap(&[h0], d_lo[i], r_reg[i], dp_rest);
                }
                toggle_hi(e);
            }
        };
        park_d_hi(e);

        // 5b.2: Reduce `d_lo` into `[0, M)` for `sh >= 1` (`h1 = c_red`, `h1 === 0` for `sh == 0`!).
        e.x(m_top);
        cge_any_m_prefix_n(e, &[m_top], d_lo, &t_big[..127], 127, false, h1, dp_rest);
        e.csub_mod(&[h1], &t_big[..127], d_lo, dp_rest);
        e.x(m_top);

        // Zero-scratch `toggle_c_wrap_0scr(e, dst)`: XORs `en_odd & [D + r_0 >= M]` into `dst` (ZERO extra clean qubit!).
        let toggle_gt_td = |e: &mut Emit| {
            cge_odd_m_prefix_n(e, &[en_odd, m_top, r_reg[127]], &r_reg[..127], &t_big[..127], 127, false, td, dp_u);
        };
        let toggle_not_gt_td = |e: &mut Emit| {
            e.ccx(en_odd, m_top, td);
            toggle_gt_td(e);
        };

        let toggle_c_wrap_0scr = |e: &mut Emit, dst: u16| {
            // Part A (`sh == 0`, `m_top == 1`, `d_reg128 = [d_lo, h1]`): 2-pass dirty `td` on `!gt` & `gt`!
            let mut d_reg128 = Vec::with_capacity(128);
            d_reg128.extend_from_slice(d_lo);
            d_reg128.push(h1);
            let check_sum_td = |e: &mut Emit| {
                cge_odd_m_prefix_n(e, &[en_odd, m_top, td, h1], d_lo, &t_big[..127], 127, false, dst, dp_u);
                e.clt(&[en_odd, m_top, td], &d_reg128, r_reg, dst, dp_u);
            };
            // Case `!gt` (`r_0 = r_reg`): `toggle_not_gt_td` only reads `r_reg`, commutes with `cadd_mod` into `d_reg128`!
            e.cadd_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_u);
            toggle_not_gt_td(e);
            check_sum_td(e);
            toggle_not_gt_td(e);
            check_sum_td(e);
            e.csub_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_u);
            // Case `gt` (`r_0 = r_reg - M`), avoiding overlap between `ctrls = [en_odd=t_big[0], m_top=t_big[127]]` and `t_big`:
            let sub_tbig_sh0 = |e: &mut Emit| {
                e.cdec_dirty(&[en_odd, m_top], r_reg, dp_u);
                csub_asym_dirty_mc(e, &[en_odd, m_top], &t_big[1..127], &r_reg[1..128], dp_u);
                e.ccx(en_odd, m_top, r_reg[127]);
            };
            let eval_sub_pass = |e: &mut Emit| {
                sub_tbig_sh0(e);
                e.cadd_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_u);
                check_sum_td(e);
                e.csub_mod(&[en_odd, m_top], r_reg, &d_reg128, dp_u);
                e.reverse(sub_tbig_sh0);
            };
            toggle_gt_td(e);
            eval_sub_pass(e);
            toggle_gt_td(e);
            eval_sub_pass(e);

            // Part B (`sh >= 1`, `m_top == 0`, `r_reg[0..127] = r_0`): ZERO scratch qubit needed!
            let add_r0_127 = |e: &mut Emit| {
                e.x(m_top);
                cadd_asym_dirty_mc(e, &[en_odd, m_top], &r_reg[0..99], d_lo, dp_rest);
                e.cadd_mod(&[en_odd, m_top], &r_reg[99..127], &d_lo[99..127], dp_rest);
                e.x(m_top);
                for sh in 2..=28usize {
                    let j = n - sh;
                    e.xs(&t_big[j..n]);
                    let mut cc = Vec::with_capacity(sh + 2);
                    cc.push(en_odd);
                    cc.extend_from_slice(&t_big[j - 1..n]);
                    e.csub_mod(&cc, &r_reg[j..127], &d_lo[j..127], dp_rest);
                    e.xs(&t_big[j..n]);
                }
            };
            add_r0_127(e);
            e.x(m_top);
            cge_odd_m_prefix_n(e, &[en_odd, m_top], d_lo, &t_big[..127], 127, false, dst, dp_rest);
            e.x(m_top);
            // At lengths below 127 both reduced inputs fit 126
            // bits. Only the full 127-bit sum can wrap.
            e.x(m_top);
            e.clt(&[en_odd,m_top,t_big[126]],d_lo,&r_reg[..127],dst,dp_rest);
            e.x(m_top);
            e.reverse(add_r0_127);
        };

        // 5b.4: Single-pass 127/128-bit `add_mod_full_2h` using `h0` as scratch and `h1` as `c_red / d[127]`!
        let add_mod_full_2h = |e: &mut Emit| {
            let dp_1 = make_dirty(&base_pool, &[], &[&[h0, h1, m_top], d_lo, t_big]);
            e.reverse(|s|odd_run(s,d_lo,h1,t_big,h0,dp_rest,198));
            // The first product enters at weight 198. Advance the
            // affine constant by 58 places and omit both empty sweeps.
            // On the observed (odd) sector, M[0] supplies a unit digit.
            add_at_58(e,t_big,d_lo,h1,h0,dp_rest);
            e.reverse(|sub| terminal_high_product(sub,r_reg,t_out,t_big,d_lo,h1,h0,dp_rest));
            for p_idx in (0..198usize).rev() {
                if p_idx>128 {continue;}
                if p_idx==128 {odd_run(e,d_lo,h1,t_big,h0,dp_rest,70);}
                else {single_odd(e,d_lo,h1,t_big,h0,dp_rest);}
                if p_idx == 32 || p_idx == 10 || p_idx == 4 || p_idx == 0 {
                    e.reverse(|sub| unit_odd(sub, &[], d_lo, h1, t_big, h0, &dp_1));
                } else if p_idx == 6 {
                    unit_odd(e, &[], d_lo, h1, t_big, h0, &dp_1);
                }
                if (100..=128).contains(&p_idx) {
                    let j=p_idx-1;
                    e.reverse(|s|slice_odd(s,r_reg[j],j,&t_out[1..99],d_lo,h1,t_big,h0,dp_rest));
                }
                if (1..=127).contains(&p_idx) {
                    e.reverse(|s|slice_odd(s,t_out[p_idx],p_idx,&r_reg[..99],d_lo,h1,t_big,h0,dp_rest));
                }
            }
        };

        // 5b.5: Zero-scratch `xor_ctz_parity_2h(e, cwrap_q, dst)` (`sh >= 1` direct, `sh == 0` 2-pass `td`)!
        let mut dp_ctz_u: Vec<u16> = Vec::with_capacity(dp_u.len() + n - 1);
        dp_ctz_u.extend_from_slice(dp_u);
        dp_ctz_u.extend_from_slice(&t_out[1..n]);

        let xor_ctz_parity_2h = |e: &mut Emit, cwrap_q: u16, dst: u16| {
            // Part 1 (`sh >= 1`, `m_top == 0`, `r_reg[0..127] = r_0`):
            e.x(m_top);
            e.x(cwrap_q);
            xor_first_one_dirty(e, &[en_odd, m_top, cwrap_q], &r_reg[..127], d_lo, dst, &dp_ctz_u);
            e.x(cwrap_q);
            for m_i in 0..127usize {
                e.cx(t_big[m_i], r_reg[m_i]);
            }
            xor_first_one_dirty(e, &[en_odd, m_top, cwrap_q], &r_reg[..127], d_lo, dst, &dp_ctz_u);
            for m_i in 0..127usize {
                e.cx(t_big[m_i], r_reg[m_i]);
            }
            e.x(m_top);

            // Part 2 (`sh == 0`, `m_top == 1`): 2-pass dirty `td` on `!gt` & `gt`!
            let mut d128 = d_lo.to_vec();
            d128.push(h1);
            let emit_sh0_body = |e: &mut Emit| {
                e.x(cwrap_q);
                xor_first_one_dirty(e, &[en_odd, m_top, td, cwrap_q], r_reg, &d128, dst, &dp_ctz_u);
                e.x(cwrap_q);

                for m_i in 0..n {
                    e.cx(t_big[m_i], r_reg[m_i]);
                }
                xor_first_one_dirty(e, &[en_odd, m_top, td, cwrap_q], r_reg, &d128, dst, &dp_ctz_u);
                for m_i in 0..n {
                    e.cx(t_big[m_i], r_reg[m_i]);
                }
            };
            // Case `!gt`:
            toggle_not_gt_td(e);
            emit_sh0_body(e);
            toggle_not_gt_td(e);
            emit_sh0_body(e);
            // Case `gt`:
            let sub_tbig_sh0 = |e: &mut Emit| {
                e.cdec_dirty(&[en_odd, m_top], r_reg, dp_u);
                csub_asym_dirty_mc(e, &[en_odd, m_top], &t_big[1..127], &r_reg[1..128], dp_u);
                e.ccx(en_odd, m_top, r_reg[127]);
            };
            let eval_sh0_gt = |e: &mut Emit| {
                sub_tbig_sh0(e);
                emit_sh0_body(e);
                e.reverse(sub_tbig_sh0);
            };
            toggle_gt_td(e);
            eval_sh0_gt(e);
            toggle_gt_td(e);
            eval_sh0_gt(e);
        };

        // Execute the exact 2-helper Step 5b parity sequence (`+1` repaid `b_cwrap`, `0` extra lambda!):
        if single {
            // Parity is affine in the one-bit wrap input. Evaluate at 0, L and L xor wrap.
            let run=|s:&mut Emit,back:bool|{
                s.bstore0(NONE-1);
                if back { s.reverse(add_mod_full_2h); } else { add_mod_full_2h(s); }
                s.bstore0(NONE-1);
            };
            run(e,false);
            xor_ctz_parity_2h(e,h0,t_out[0]);
            xor_ctz_parity_2h(e,loan,t_out[0]);
            run(e,true);
            toggle_c_wrap_0scr(e,loan);
            run(e,false);
            xor_ctz_parity_2h(e,loan,t_out[0]);
            run(e,true);
            toggle_c_wrap_0scr(e,loan);
            toggle_c_wrap_0scr(e,h0);
            xor_ctz_parity_2h(e,h0,t_out[0]);
            toggle_c_wrap_0scr(e,h0);
        } else {
        toggle_c_wrap_0scr(e, t_out[0]);               // `t_out[0] = c_wrap(D_orig)`, `h0 = 0` CLEAN
        add_mod_full_2h(e);                            // `d_lo = D_new`, `h0 = 0` CLEAN
        xor_ctz_parity_2h(e, t_out[0], h0);            // `h0 = c_bit(D_new, c_wrap)`
        e.cswap(&[], t_out[0], h0, dp_rest);           // `t_out[0] = c_bit(D_new)`, `h0 = c_wrap`
        e.hmr(h0, b_cwrap);                            // `h0 = 0` CLEAN (`b_cwrap` temporary Hmr!)
        e.reverse(|sub| add_mod_full_2h(sub));         // `d_lo = D_orig`, `h0 = 0` CLEAN
        toggle_c_wrap_0scr(e, h0);                     // `h0 = c_wrap(D_orig)`
        e.z_c(h0, b_cwrap);                            // Repay & clear `b_cwrap`!
        e.bstore0(b_cwrap);
        xor_ctz_parity_2h(e, h0, t_out[0]);            // `t_out[0] = c_bit(D_new) ^ c_bit(D_orig) == t_final[0]`!
        toggle_c_wrap_0scr(e, h0);                     // `h0 = 0` CLEAN!

        // 5b.7: Restore `d_lo` (`h1 = c_red -> 0`) and unpark `d_lo[j..127]` <-> `r_reg[j..127]`:
        }
        e.x(m_top);
        e.cadd_mod(&[h1], &t_big[..127], d_lo, dp_rest);
        cge_any_m_prefix_n(e, &[m_top], d_lo, &t_big[..127], 127, false, h1, dp_rest);
        e.x(m_top);
        park_d_hi(e);
    }

    // 5a (deferred): `T_final` even (`t_big[0] == 0`) => `t_final[0] == 1`!
    e.x(en_odd);
    e.cx(en_odd, t_out[0]);
    e.x(en_odd);

    // 5c: Repay `b_t0` phase and clear `b_t0` via `BitStore0`!
    if !mutant_drop_repay {
        e.z_c(t_out[0], b_t0);
    }
    e.bstore0(b_t0);

    // Step 6: Unpark `q_top(sh >= 1)` from `r_reg[127]` -> `h0` and reverse `divmod_loop` for `sh = 1..=28`
    // using `h1 = en_sh` and `q_s = t_out[s + j]` directly (strictly 2 helpers, `h0` & `h1` disjoint!).
    e.x(t_big[127]);
    e.cswap(&[t_big[127]], h0, r_reg[127], dpool);
    e.x(t_big[127]);
    // The top sh bits of the remainder are vacant. Move the
    // parked quotient into these slots and restore the division
    // in four normalized bands, retaining low-to-high digit order.
    for sh in 1..=28 {
        let j=n-sh;
        let gate=|s:&mut Emit|{
            s.xs(&t_big[j..]);
            s.mcx_dirty(&t_big[j-1..],h1,dpool);
            s.xs(&t_big[j..]);
        };
        gate(e);
        for i in j..n {e.cswap(&[h1],t_out[i],r_reg[i],dpool);}
        gate(e);
    }
    let x=[r_reg,&[h0]].concat();
    for (lo,hi) in [(6,29),(3,6),(2,3),(1,2)] {
        let gate=|s:&mut Emit|{
            s.zero_test(&[],&t_big[n-lo..],h1,dpool);
            s.zero_test(&[],&t_big[n-hi..],h1,dpool);
        };
        gate(e);
        e.reverse(|s|quotient_window(s,h1,&x,t_big,lo,hi,dpool,false));
        gate(e);
    }
}


/// Option A `Q = 623` (`max_q = 622`) `Sym-(128, 128)` `W2`/`W4` core (`emit_t_final_sym128_2h` + `emit_w2_sym128_walk_body_624`).
pub fn emit_w2_sym128_full_core_624(e: &mut Emit, cfg: WalkConfig) {
    let p127 = sym128_k127_params_624();
    let t_fin = p127.t_reg(128);
    emit_t_final_sym128_2h(
        e,
        &p127.r_lanes[..128],
        &p127.v_lanes,
        &t_fin,
        H2_LANES_624,
        &p127.p_lanes,
        SYM128_TFINAL_T0_BIT,
        p127.scratch_bit,
    );
    emit_w2_sym128_walk_body_624(e, cfg);
}

/// Option A `Q = 623` (`max_q = 622`, `e = 19`, `Sym-(128, 128)`) `W1` right after `Patch(0)` exit.
pub fn emit_w1_k5_e19_624(e: &mut Emit, cfg: WalkConfig) {
    let w256: Vec<u16> = (256..512).collect();
    let carries15: Vec<u16> = (532..547).collect();
    let tmp15: Vec<u16> = (516..531).collect();
    uncompute_patch0_carries_977(e, &w256, &carries15, &tmp15);
    for &(q, b) in &W1_ENTRY_HMR_E19_626 {
        e.hmr(q, b);
    }
    e.x(V_LANES_E19_624[0]);
    emit_w1_sym128_walk_624(e, cfg);
}

/// Option A `Q = 623` (`max_q = 622`) `W2` from pre-erased `(r_1, |v_1|, sig_1, lam[0..237])`.
pub fn emit_w2_k5_e19_624_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_sym128_full_core_624(e, cfg);
    e.x(V_LANES_E19_624[0]);
}

/// Option A `Q = 623` (`max_q = 622`) `W3` from clean `(z_diff, lam[0..237])` (`493..623 == 0`).
pub fn emit_w3_k5_e19_624_from_erased(e: &mut Emit, cfg: WalkConfig) {
    e.x(V_LANES_E19_624[0]);
    emit_w1_sym128_walk_624(e, cfg);
}

/// Option A `Q = 623` (`max_q = 622`) `W4` from pre-erased `(r_3, |v_3|, sig_3, m[0..237])`.
pub fn emit_w4_k5_e19_624_from_erased(e: &mut Emit, cfg: WalkConfig) {
    emit_w2_sym128_full_core_624(e, cfg);
    e.x(V_LANES_E19_624[0]);
}

// XOR data[ctz(r)] when enabled and r != 0. The two ladders differ by
// the seed only. Their tap differences are the enabled zero prefixes.
fn xor_first_one_dirty(
    e: &mut Emit, controls: &[u16], r: &[u16], data: &[u16], dst: u16, dirty: &[u16],
) {
    let n = r.len();
    assert_eq!(data.len(), n);
    let (p, rest) = dirty.split_at(n + 1);
    assert!(rest.len() >= controls.len().saturating_sub(2));
    e.xs(r);
    for seeded in [true, false] {
        if seeded { e.mcx_dirty(controls, p[0], rest); }
        for i in 0..n {
            e.ccx(p[i], r[i], p[i + 1]);
            e.ccx(p[i], data[i], dst);
            e.ccx(p[i + 1], data[i], dst);
        }
        for i in (0..n).rev() {
            e.ccx(p[i], r[i], p[i + 1]);
        }
        if seeded { e.mcx_dirty(controls, p[0], rest); }
    }
    e.xs(r);
}
