//! Whole-circuit `Q = 623` (`max_q <= 622`, Route 3: Walks Option A `H = 1`, `e_walk = 19`,
//! `e_big = 19/19/19/19`, Big-4 `pass = 110`, `C = n + 1 = 129`, ZERO-MBU) integration,
//! all 7 seams, canonical `< 623` wire layouts, streaming builder, and live verification harness.
//!
//! Locked Route-3 `Q = 623` physical wire map (`max_q = 622` exact):
//! - Walk interface (`H = 1`, `e_walk = 19`): `r = 0..256`, `p = 256..493` (`237`), `H = [499]`,
//!   `V[0..6] = 493..499`, `V[6..126] = 503..623`, `V[126] = 500`, `V[127] = 501`, `sig = 502`.
//! - Big-4 / Big-Scan canonical layout (`pass = 110`, `C = 129`, `e_big = 19`):
//!   `r = 0..128` (`128`), `y = 256..512` (`256`), `pass = 512..622` (`p_lo = 512..621` [109] + `sig = 621`),
//!   `clean = 128..256 ++ [622]` (`129`). Big-Scan outputs `out_19 = 128..147` (`q128 = bit 109 .. q146 = bit 127`).

#![allow(dead_code)]

use super::algebra;
use super::cuts::{self, PieceId};
use super::cuts_625_wire::emit_mid_u1_to_zdiff_625;
use super::cuts_626_wire::prepare_patch15_626;
use super::cuts_628_wire::{
    decode_patch0_and_patch15_626, transform_patch0_628, AlgebraSink, PieceStreamMetric,
    StreamCircuitReport,
};
use super::cuts_big4_wire::{
    Big4SliceReceipt, MappedCoreLayout, WireMode, BIT0_ITEM10, BIT0_ITEM12, BIT0_ITEM2, BIT0_ITEM4,
};
use super::{bigscan_e1_fp17_626, bigscan_e5_626, bigscan_f18_626, cuts_walkscans_e19, scan_ip_linear};
use super::div_p0b_628;
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::walkpair_k5::{
    self, W2_ENTRY_HMR_E19_626, W3_ENTRY_HMR_E19_626, W4_ENTRY_HMR_E19_626,
};
use super::ymask;
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_623: usize = 623;
pub const HARD_OP_CAP_623: u64 = 3_999_500_000;
pub const Q623_BIG4_SIGMA: u16 = 621;
pub const H1_LANE_623: u16 = 499;
pub const SIG_LANE_623: u16 = 502;
pub const BITS_YMASK_623: u16 = 259;
pub const BITS_DIV_623: u16 = 132;

/// Route-3 Option-A `V` lanes (`max_q = 622`): identical to `V_LANES_E19_624` with `V[126]: 623 -> 500`.
pub const V_LANES_E19_623: [u16; 128] = [
    493, 494, 495, 496, 497, 498,
    503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518,
    519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534,
    535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550,
    551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566,
    567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582,
    583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598,
    599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614,
    615, 616, 617, 618, 619, 620, 621, 622, 500, // V[126] = q500!
    501, // V[127] = q501
];

/// Locked 19-bit Big-Scan erasure/repay classical bit slices (`bit 109` in `[64032..=64035]` at index `0`,
/// followed by the 18 existing `*_ERASE_BITS_626` bits for `bits 110..128` -> `max_bit <= 65,031`, `hmr = 3,726`).
pub const E1_ERASE_BITS_623: [u16; 19] = [
    64032,
    10870, 10871, 10872, 10873, 10874, 10875, 10876, 10877, 10878,
    10879, 10880, 10881, 10882, 10883, 10884, 10885, 10886, 10887,
];
pub const F18_ERASE_BITS_623: [u16; 19] = [
    64033,
    11138, 11139, 11140, 11141, 11142, 11143, 11144, 11145, 11146,
    11147, 11148, 11149, 11150, 11151, 11152, 11153, 11154, 11155,
];
pub const E5_ERASE_BITS_623: [u16; 19] = [
    64034,
    11354, 11355, 11356, 11357, 11358, 11359, 11360, 11361, 11362,
    11363, 11364, 11365, 11366, 11367, 11368, 11369, 11370, 11371,
];
pub const FP17_ERASE_BITS_623: [u16; 19] = [
    64035,
    11688, 11689, 11690, 11691, 11692, 11693, 11694, 11695, 11696,
    11697, 11698, 11699, 11700, 11701, 11702, 11703, 11704, 11705,
];

/// Canonical `Q = 623` (`pass = 110`, `C = n + 1 = 129`, `max_q <= 622`) Big-4 physical wire layout:
/// `r = 0..128` (128), `y = 256..512` (256), `pass = 512..622` (110: `p_lo = 512..621` + `sig = 621`),
/// `clean = 128..256 ++ [622]` (129).
pub fn layout_canonical_623() -> MappedCoreLayout {
    let r: Vec<u16> = (0..128).collect();
    let y: Vec<u16> = (256..512).collect();
    let pass: Vec<u16> = (512..622).collect();
    let mut clean: Vec<u16> = (128..256).collect();
    clean.push(622);
    assert_eq!(r.len() + y.len() + pass.len() + clean.len(), TARGET_WIDTH_623);
    MappedCoreLayout { width: TARGET_WIDTH_623, r, y, clean, pass }
}

fn to_i32_623(ws: &[u16]) -> Vec<i32> {
    ws.iter().map(|&q| q as i32).collect()
}

fn emit_ymask_canonical_623(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_623();
    let core = ymask::emit_impl_624(
        &to_i32_623(&lay.r),
        &to_i32_623(&lay.y),
        &to_i32_623(&lay.clean),
        &to_i32_623(&lay.pass),
        bit0,
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 623Q ymask core");
    assert!((core_max_q as usize) < TARGET_WIDTH_623, "{name}: max_q={core_max_q} >= 623");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_623,
        mode: WireMode::Compact628Core,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: cs.ops,
        total_ccx: cs.ccx,
        total_hmr: cs.hmr,
        total_max_q: core_max_q,
        entry_swap_cx: 0,
        exit_swap_cx: 0,
        bit_lo: bit0,
        bit_hi_excl: bit0 + BITS_YMASK_623,
        seg9_preserved: 0,
    };
    (core, rec)
}

fn emit_div_canonical_623(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_623();
    let (b, _sc) = div_p0b_628::emit_div_624(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 623Q div core");
    assert!((core_max_q as usize) < TARGET_WIDTH_623, "{name}: max_q={core_max_q} >= 623");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_623,
        mode: WireMode::Compact628Core,
        core_ops: cs.ops,
        core_ccx: cs.ccx,
        core_hmr: cs.hmr,
        core_max_q,
        total_ops: cs.ops,
        total_ccx: cs.ccx,
        total_hmr: cs.hmr,
        total_max_q: core_max_q,
        entry_swap_cx: 0,
        exit_swap_cx: 0,
        bit_lo: bit0,
        bit_hi_excl: bit0 + BITS_DIV_623,
        seg9_preserved: 0,
    };
    (core, rec)
}

pub fn wired_i2_623() -> (Vec<Row>, Big4SliceReceipt) {
    emit_ymask_canonical_623("ITEM 2 623Q (Y_mask n=128 pass=110 C=129)", PieceId::E1Item2, BIT0_ITEM2)
}

pub fn wired_i4_623() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_623("ITEM 4 623Q (P0b DIV n=128 pass=110 C=129)", PieceId::Patch(5), BIT0_ITEM4)
}

pub fn wired_i10_623() -> (Vec<Row>, Big4SliceReceipt) {
    emit_ymask_canonical_623("ITEM 10 623Q (Y_mask n=128 pass=110 C=129)", PieceId::E5Item10, BIT0_ITEM10)
}

pub fn wired_i12_623() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_623("ITEM 12 623Q (P0b DIV n=128 pass=110 C=129)", PieceId::Patch(12), BIT0_ITEM12)
}

/// Exact clean-room conditional negation mod `p_secp256k1` strictly `< 623` (`max_q <= 621`).
pub fn emit_cneg_mod_p_623(
    sigma: u16,
    y: &[u16],
    clean: &[u16],
    dirty: &[u16],
    out: &mut Vec<Row>,
) {
    assert!((sigma as usize) < TARGET_WIDTH_623);
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 35);
    assert!(dirty.len() >= 128);
    let en = clean[0];
    let c33 = &clean[1..34];
    let tmp = clean[34];
    let cm1: u64 = (1u64 << 32) + 976;
    let mut sink = |r| out.push(r);
    let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_623);
    e.cx(sigma, en);
    e.zero_test(&[sigma], y, en, dirty);
    for &q in y {
        e.cx(en, q);
    }
    for i in 0..33 {
        if ((cm1 >> i) & 1) == 1 {
            e.x(c33[i]);
        }
    }
    e.csub_asym(&[en], c33, y, tmp, dirty);
    for i in 0..33 {
        if ((cm1 >> i) & 1) == 1 {
            e.x(c33[i]);
        }
    }
    e.zero_test(&[sigma], y, en, dirty);
    e.cx(sigma, en);
}

/// Clean-room pure-Rust `Q = 623` replacement for legacy `Patch(8)` (`max_q = 612 <= 622`, `0` Hmr).
pub fn emit_mid_u1_to_zdiff_623(out: &mut dyn FnMut(Row)) {
    emit_mid_u1_to_zdiff_625(out);
}

/// Emit exact `3`-CX swap chain reconciling a permutation of `0..623` (`src[i]` -> `dst[i]`).
pub fn emit_lane_permutation_623(src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    let mut loc = [0u16; TARGET_WIDTH_623];
    let mut who = [0u16; TARGET_WIDTH_623];
    for q in 0..TARGET_WIDTH_623 {
        loc[q] = q as u16;
        who[q] = q as u16;
    }
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!((s as usize) < TARGET_WIDTH_623 && (d as usize) < TARGET_WIDTH_623);
        let a = loc[s as usize];
        let b = d;
        if a != b {
            out.push([8, a, b, NONE]);
            out.push([8, b, a, NONE]);
            out.push([8, a, b, NONE]);
            let oa = who[a as usize];
            let ob = who[b as usize];
            who[a as usize] = ob;
            who[b as usize] = oa;
            loc[oa as usize] = b;
            loc[ob as usize] = a;
        }
    }
}

// ===========================================================================
// Canonical Route-3 `Q = 623` Seam Emitters (strictly `max_q <= 622`)
// ===========================================================================

/// Seam `Scan B_623 -> I2_623`: erase `r_1[109..128]` into `E1_ERASE_BITS_623`, permute to `layout_canonical_623()`.
pub fn emit_seam_b_to_i2_623(out: &mut Vec<Row>) {
    for (j, &b) in E1_ERASE_BITS_623.iter().enumerate() {
        out.push([12, 109 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend_from_slice(&V_LANES_E19_623);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    src.extend_from_slice(&cuts_walkscans_e19::B_OUT_LANES_626);
    dst.extend(256..512u16);
    src.extend(0..109u16);
    dst.extend(512..621u16);
    src.push(SIG_LANE_623);
    dst.push(Q623_BIG4_SIGMA);
    emit_lane_permutation_623(&src, &dst, out);
}

/// Seam `E1ScanD_623 -> I4_623`: erase `|v_1|[109..128]` into `F18_ERASE_BITS_623`, permute to `layout_canonical_623()`.
pub fn emit_seam_e1_to_i4_623(out: &mut Vec<Row>) {
    for (j, &b) in F18_ERASE_BITS_623.iter().enumerate() {
        out.push([12, 109 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(512..621u16);
    src.extend(128..147u16);
    dst.extend(0..128u16);
    src.extend(256..512u16);
    dst.extend(256..512u16);
    src.extend(0..109u16);
    dst.extend(512..621u16);
    src.push(Q623_BIG4_SIGMA);
    dst.push(Q623_BIG4_SIGMA);
    emit_lane_permutation_623(&src, &dst, out);
}

/// Seam `F18_623 -> W2_623`: erase `lam[237..256]` into `W2_ENTRY_HMR_E19_626`, permute to `W2_623` Option-A entry.
pub fn emit_seam_f18_to_w2_623(out: &mut Vec<Row>) {
    for &(q, b) in &W2_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(0..128u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    dst.extend(256..493u16);
    src.extend(512..621u16);
    src.extend(128..147u16);
    dst.extend_from_slice(&V_LANES_E19_623);
    src.push(Q623_BIG4_SIGMA);
    dst.push(SIG_LANE_623);
    emit_lane_permutation_623(&src, &dst, out);
}

/// Seam `Mid_623 -> W3_623`: erase `lam[237..256]` into `W3_ENTRY_HMR_E19_626` (identical to `Q=624`).
pub fn emit_seam_mid_to_w3_623(out: &mut Vec<Row>) {
    for &(q, b) in &W3_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
}

/// Seam `Scan B'_623 -> I10_623`: erase `|v_3|[109..128]` into `E5_ERASE_BITS_623`, permute to `layout_canonical_623()`.
pub fn emit_seam_bp_to_i10_623(out: &mut Vec<Row>) {
    for (j, &b) in E5_ERASE_BITS_623.iter().enumerate() {
        out.push([12, V_LANES_E19_623[109 + j], b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(0..128u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    src.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626);
    dst.extend(256..512u16);
    src.extend_from_slice(&V_LANES_E19_623[0..109]);
    dst.extend(512..621u16);
    src.push(SIG_LANE_623);
    dst.push(Q623_BIG4_SIGMA);
    emit_lane_permutation_623(&src, &dst, out);
}

/// Seam `E5ScanDp_623 -> I12_623`: erase `r_3[109..128]` into `FP17_ERASE_BITS_623`, permute to `layout_canonical_623()`.
pub fn emit_seam_e5_to_i12_623(out: &mut Vec<Row>) {
    for (j, &b) in FP17_ERASE_BITS_623.iter().enumerate() {
        out.push([12, 109 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(512..621u16);
    src.extend(128..147u16);
    dst.extend(0..128u16);
    src.extend(256..512u16);
    dst.extend(256..512u16);
    src.extend(0..109u16);
    dst.extend(512..621u16);
    src.push(Q623_BIG4_SIGMA);
    dst.push(Q623_BIG4_SIGMA);
    emit_lane_permutation_623(&src, &dst, out);
}

/// Seam `Fp17_623 -> W4_623`: erase `m[237..256]` into `W4_ENTRY_HMR_E19_626`, permute to `W4_623` Option-A entry.
pub fn emit_seam_fp17_to_w4_623(out: &mut Vec<Row>) {
    for &(q, b) in &W4_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(512..621u16);
    src.extend(128..147u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    dst.extend(256..493u16);
    src.extend(0..128u16);
    dst.extend_from_slice(&V_LANES_E19_623);
    src.push(Q623_BIG4_SIGMA);
    dst.push(SIG_LANE_623);
    emit_lane_permutation_623(&src, &dst, out);
}

// ===========================================================================
// Pluggable Whole-Circuit `Q = 623` Slots, Streaming Builder & Live 3-Sim
// ===========================================================================

pub trait Big4_623Slots {
    fn emit_i2_623(&mut self) -> Vec<Row>;
    fn emit_i4_623(&mut self) -> Vec<Row>;
    fn emit_i10_623(&mut self) -> Vec<Row>;
    fn emit_i12_623(&mut self) -> Vec<Row>;
}

pub struct Prod623Big4Slots;

impl Big4_623Slots for Prod623Big4Slots {
    fn emit_i2_623(&mut self) -> Vec<Row> { wired_i2_623().0 }
    fn emit_i4_623(&mut self) -> Vec<Row> { wired_i4_623().0 }
    fn emit_i10_623(&mut self) -> Vec<Row> { wired_i10_623().0 }
    fn emit_i12_623(&mut self) -> Vec<Row> { wired_i12_623().0 }
}

pub trait Walks623Slots {
    fn emit_w1_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w2_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w3_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w4_623(&mut self, out: &mut dyn FnMut(Row));
}

pub struct Prod623WalksSlots {
    pub cfg: walkpair_k5::WalkConfig,
}

impl Prod623WalksSlots {
    pub fn default_prod() -> Self {
        Self {
            cfg: walkpair_k5::WalkConfig {
                k_fast_w1: 99,
                k_fast_w2: 99,
                k_tail_start: 127,
                ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
            },
        }
    }
}

impl Walks623Slots for Prod623WalksSlots {
    fn emit_w1_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(walkpair_k5::V_LANES_E19_624, V_LANES_E19_623);
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_623);
        walkpair_k5::emit_w1_k5_e19_624(&mut e, self.cfg);
    }
    fn emit_w2_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(walkpair_k5::V_LANES_E19_624, V_LANES_E19_623);
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_623);
        walkpair_k5::emit_w2_k5_e19_624_from_erased(&mut e, self.cfg);
    }
    fn emit_w3_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(walkpair_k5::V_LANES_E19_624, V_LANES_E19_623);
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_623);
        walkpair_k5::emit_w3_k5_e19_624_from_erased(&mut e, self.cfg);
    }
    fn emit_w4_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(walkpair_k5::V_LANES_E19_624, V_LANES_E19_623);
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_623);
        walkpair_k5::emit_w4_k5_e19_624_from_erased(&mut e, self.cfg);
    }
}

pub trait Scans623Slots {
    fn emit_scan_b_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e1_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_f18_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_i_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_bp_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e5_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_fp17_623(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_ip_623(&mut self, out: &mut dyn FnMut(Row));
}

/// Production Route-3 `Q = 623` (`max_q == 622`, ZERO-MBU) Pure-NCT scans (`Q623-RC2` Option B 5-Scan:
/// `ScanB L=512 y32/a46`, `F18 y41/v59/g13 joint@23`, `E5 y41/v63 joint@18`, `E1/Fp17 b43/t35`).
pub struct Prod623ScansSlots;

impl Scans623Slots for Prod623ScansSlots {
    fn emit_scan_b_623(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_b_623_sym128_ex(out, std::env::var("M5_SB_L").ok().and_then(|v| v.parse().ok()).unwrap_or(512), 32, 41, 46, false, false);
    }
    fn emit_e1_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(bigscan_e1_fp17_626::E1_ERASE_BITS_623, E1_ERASE_BITS_623);
        bigscan_e1_fp17_626::emit_e1_scan_d_623_ex(out, true, 42, 56, 12, 43, 35, 24, 16384, 26, 16384);
    }
    fn emit_f18_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(bigscan_f18_626::F18_ERASE_BITS_623, F18_ERASE_BITS_623);
        bigscan_f18_626::emit_f18_623_ex(out, 41, 59, 13, 32, 42, 34, 24, 16384, 26, 16384);
    }
    fn emit_scan_i_623(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_i_623_ex(out, 39, 58, 44, 33, cuts_walkscans_e19::WsExchangeCfg { mcx_mbu_cap: 64, mcx_mbu_slices: 8192, add_gidney_levels: 64, add_mbu_slices: 8192 });
    }
    fn emit_scan_bp_623(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_bp_623_sym128_ex(out, 40, 62, 44, 33, cuts_walkscans_e19::WsExchangeCfg { mcx_mbu_cap: 64, mcx_mbu_slices: 8192, add_gidney_levels: 64, add_mbu_slices: 8192 });
    }
    fn emit_e5_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(bigscan_e5_626::E5_ERASE_BITS_623, E5_ERASE_BITS_623);
        let m = Q623ScanMbu::rc3_knapsack(Q623ScanMbu::RC3_E5_SLICES).e5;
        bigscan_e5_626::emit_e5_scan_dp_623_ex(out, 41, 32, 42, 34, m.0, m.1, m.2, m.3);
    }
    fn emit_fp17_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(bigscan_e1_fp17_626::FP17_ERASE_BITS_623, FP17_ERASE_BITS_623);
        bigscan_e1_fp17_626::emit_fp17_623_ex(out, true, 42, 56, 12, 43, 35, 24, 16384, 26, 16384);
    }
    fn emit_scan_ip_623(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_ip_623_ex_mb(out, 41, 41, 64, 34, cuts_walkscans_e19::WsExchangeCfg::PURE_NCT);
    }
}

/// Post-pass knobs for `Q = 623` (all compile-time; zero env reads).
#[derive(Clone, Copy, Debug)]
pub struct Q623PostCfg {
    pub name: &'static str,
    /// `row_a_post::ROW_A_MBU_CAP` (0 = pure NCT).
    pub row_a_cap: u64,
    /// `row_a_post::ROW_A_LOAN_CAP`.
    pub row_a_loan_cap: u64,
    /// `WholeCleanupSink` measurement cap (0 = off).
    pub whole_cln_cap: u64,
    /// `post_pass` peephole expansion (MBU-friendly).
    pub peep_expand: bool,
    /// `post_pass` / `row_a_post::cleanup` join merge.
    pub join_merge: bool,
}

impl Q623PostCfg {
    /// `Q623-RC2` zero-MBU pipeline (bit-identical to the sealed `34ee5aa8` build).
    pub const PURE_NCT: Self = Self {
        name: "pure_nct",
        row_a_cap: 0,
        row_a_loan_cap: 0,
        whole_cln_cap: 0,
        peep_expand: false,
        join_merge: false,
    };
    /// `Q = 624` `sub1t` pipeline (`b491c44c`): `row_a_post(50M)`, loan cap max, `WholeCleanupSink(u64::MAX)`.
    pub const MBU: Self = Self {
        name: "mbu",
        row_a_cap: 50_000_000,
        row_a_loan_cap: u64::MAX,
        whole_cln_cap: u64::MAX,
        peep_expand: true,
        join_merge: true,
    };
    pub fn is_pure(&self) -> bool {
        self.row_a_cap == 0 && self.row_a_loan_cap == 0 && self.whole_cln_cap == 0
    }
}

/// Per-scan MBU exchange settings for the 7 non-`ScanB` `Q = 623` scans
/// (`ScanB` stays pure NCT, as on `Q = 624` `sub1t`). Big-scan tuples are
/// `(mcx_mbu_cap, mcx_mbu_slices, add_gidney_levels, add_mbu_slices)`; the
/// emitters clamp caps to the clean pool, so `Q = 624` maxima port directly.
/// The `Q623-RC2` precision parameters (Option-B Panel-D buyback) are fixed here.
#[derive(Clone, Copy, Debug)]
pub struct Q623ScanMbu {
    pub si: cuts_walkscans_e19::WsExchangeCfg,
    pub sbp: cuts_walkscans_e19::WsExchangeCfg,
    pub sip: cuts_walkscans_e19::WsExchangeCfg,
    pub e1: (usize, usize, usize, usize),
    pub fp17: (usize, usize, usize, usize),
    pub f18: (usize, usize, usize, usize),
    pub e5: (usize, usize, usize, usize),
}

impl Q623ScanMbu {
    pub const PURE_NCT: Self = Self {
        si: cuts_walkscans_e19::WsExchangeCfg::PURE_NCT,
        sbp: cuts_walkscans_e19::WsExchangeCfg::PURE_NCT,
        sip: cuts_walkscans_e19::WsExchangeCfg::PURE_NCT,
        e1: (0, 0, 0, 0),
        fp17: (0, 0, 0, 0),
        f18: (0, 0, 0, 0),
        e5: (0, 0, 0, 0),
    };
    /// Walk scans (`8192` outer blocks each) at the clamped maxima (`64`), as 64/64-certified by an independent lane on `Q = 623`.
    pub const SI_MAX: cuts_walkscans_e19::WsExchangeCfg =
        cuts_walkscans_e19::WsExchangeCfg { mcx_mbu_cap: 64, mcx_mbu_slices: 8192, add_gidney_levels: 64, add_mbu_slices: 8192 };
    pub const SBP_MAX: cuts_walkscans_e19::WsExchangeCfg =
        cuts_walkscans_e19::WsExchangeCfg { mcx_mbu_cap: 64, mcx_mbu_slices: 8192, add_gidney_levels: 64, add_mbu_slices: 8192 };
    pub const SIP_MAX: cuts_walkscans_e19::WsExchangeCfg =
        cuts_walkscans_e19::WsExchangeCfg { mcx_mbu_cap: 64, mcx_mbu_slices: 8192, add_gidney_levels: 64, add_mbu_slices: 8192 };
    /// Big scans at `e_big = 19` have `2^19 / 32 = 16384` outer blocks. `mcx24 + add26`
    /// (64/64 certified at `mcx24 + add16` by an independent lane; caps clamp `F18` to `add24`, `E5` to `add20`).
    pub const BIG_M24A26: (usize, usize, usize, usize) = (24, 16384, 26, 16384);
    /// All 7 scans at their maxima.
    pub const MAX: Self = Self {
        si: Self::SI_MAX,
        sbp: Self::SBP_MAX,
        sip: Self::SIP_MAX,
        e1: Self::BIG_M24A26,
        fp17: Self::BIG_M24A26,
        f18: Self::BIG_M24A26,
        e5: Self::BIG_M24A26,
    };
    /// `RC3` candidate for `Hmr <= 185M`: big scans `mcx24 + add26` (marginal `1.00 T/Hmr`) + `ScanBp` max
    /// (best walk scan, `0.80 T/Hmr` on `Q = 624`); `ScanI` / `ScanIp` stay pure NCT.
    pub const RC3_BIG_SBP: Self = Self {
        si: cuts_walkscans_e19::WsExchangeCfg::PURE_NCT,
        sbp: Self::SBP_MAX,
        sip: cuts_walkscans_e19::WsExchangeCfg::PURE_NCT,
        e1: Self::BIG_M24A26,
        fp17: Self::BIG_M24A26,
        f18: Self::BIG_M24A26,
        e5: Self::BIG_M24A26,
    };
    /// `RC3` knapsack under `Hmr <= 185M` & `FINAL <= 3.96B`, ranked by 64/64-certified `T/Hmr` on `Q = 623`:
    /// `E1`/`Fp17`/`F18` `mcx24 + add26` (0.820/0.820/0.816), `ScanBp` full (0.788), `ScanI` full (0.774),
    /// `E5` `mcx24 + add26` on `e5_slices` of 16384 blocks (0.769); `ScanIp` (0.704) stays pure NCT.
    pub const fn rc3_knapsack(e5_slices: usize) -> Self {
        Self {
            si: Self::SI_MAX,
            sbp: Self::SBP_MAX,
            sip: cuts_walkscans_e19::WsExchangeCfg::PURE_NCT,
            e1: Self::BIG_M24A26,
            fp17: Self::BIG_M24A26,
            f18: Self::BIG_M24A26,
            e5: (24, e5_slices, 26, e5_slices),
        }
    }
    /// `RC3` `E5` dial (of 16384 outer blocks).
    pub const RC3_E5_SLICES: usize = 7424;
    /// Walk scans only (big scans pure NCT): measures the 3 walk-scan contributions on `Q = 623`.
    pub const WALKS_ONLY: Self = Self {
        si: Self::SI_MAX,
        sbp: Self::SBP_MAX,
        sip: Self::SIP_MAX,
        e1: (0, 0, 0, 0),
        fp17: (0, 0, 0, 0),
        f18: (0, 0, 0, 0),
        e5: (0, 0, 0, 0),
    };
    /// `MAX` with `E5` dialled to `slices` outer blocks (of 16384).
    pub const fn max_with_e5_slices(slices: usize) -> Self {
        let mut p = Self::MAX;
        p.e5 = (24, slices, 26, slices);
        p
    }
}

/// `Q = 623` scans with the `Q623-RC2` precision parameters and a selectable MBU exchange plan.
pub struct Mbu623ScansSlots {
    pub mbu: Q623ScanMbu,
}

impl Scans623Slots for Mbu623ScansSlots {
    fn emit_scan_b_623(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_b_623_sym128_ex(out, std::env::var("M5_SB_L").ok().and_then(|v| v.parse().ok()).unwrap_or(512), 32, 41, 46, false, false);
    }
    fn emit_e1_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(bigscan_e1_fp17_626::E1_ERASE_BITS_623, E1_ERASE_BITS_623);
        let m = self.mbu.e1;
        bigscan_e1_fp17_626::emit_e1_scan_d_623_ex(out, true, 42, 56, 12, 43, 35, m.0, m.1, m.2, m.3);
    }
    fn emit_f18_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(bigscan_f18_626::F18_ERASE_BITS_623, F18_ERASE_BITS_623);
        let m = self.mbu.f18;
        bigscan_f18_626::emit_f18_623_ex(out, 41, 59, 13, 32, 42, 34, m.0, m.1, m.2, m.3);
    }
    fn emit_scan_i_623(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_i_623_ex(out, 39, 58, 44, 33, self.mbu.si);
    }
    fn emit_scan_bp_623(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_bp_623_sym128_ex(out, 40, 62, 44, 33, self.mbu.sbp);
    }
    fn emit_e5_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(bigscan_e5_626::E5_ERASE_BITS_623, E5_ERASE_BITS_623);
        let m = self.mbu.e5;
        bigscan_e5_626::emit_e5_scan_dp_623_ex(out, 41, 32, 42, 34, m.0, m.1, m.2, m.3);
    }
    fn emit_fp17_623(&mut self, out: &mut dyn FnMut(Row)) {
        assert_eq!(bigscan_e1_fp17_626::FP17_ERASE_BITS_623, FP17_ERASE_BITS_623);
        let m = self.mbu.fp17;
        bigscan_e1_fp17_626::emit_fp17_623_ex(out, true, 42, 56, 12, 43, 35, m.0, m.1, m.2, m.3);
    }
    fn emit_scan_ip_623(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_ip_623_ex_mb(out, 41, 41, 64, 34, self.mbu.sip);
    }
}

/// Local `Q = 623` harness wrapper swapping only `seg26_ScanIp_623` to `scan_ip_linear::emit_ip_linear_623`
/// (`max_q <= 621`, `~13.78M` raw ops vs `220.4M` ops -> `-206.6M` ops / `-53M` T).
pub struct LinearIp623ScansSlots {
    pub inner: Mbu623ScansSlots,
}

impl Scans623Slots for LinearIp623ScansSlots {
    fn emit_scan_b_623(&mut self, out: &mut dyn FnMut(Row)) { self.inner.emit_scan_b_623(out); }
    fn emit_e1_623(&mut self, out: &mut dyn FnMut(Row)) { self.inner.emit_e1_623(out); }
    fn emit_f18_623(&mut self, out: &mut dyn FnMut(Row)) { self.inner.emit_f18_623(out); }
    fn emit_scan_i_623(&mut self, out: &mut dyn FnMut(Row)) { self.inner.emit_scan_i_623(out); }
    fn emit_scan_bp_623(&mut self, out: &mut dyn FnMut(Row)) { self.inner.emit_scan_bp_623(out); }
    fn emit_e5_623(&mut self, out: &mut dyn FnMut(Row)) { self.inner.emit_e5_623(out); }
    fn emit_fp17_623(&mut self, out: &mut dyn FnMut(Row)) { self.inner.emit_fp17_623(out); }
    fn emit_scan_ip_623(&mut self, out: &mut dyn FnMut(Row)) {
        scan_ip_linear::emit_ip_linear_623(out);
    }
}

/// Stream the entire `Q = 623` circuit with the zero-MBU `Q623-RC2` post-pass flags.
pub fn stream_circuit_623<W: Walks623Slots, S: Scans623Slots, B: Big4_623Slots, F: FnMut(&[Row])>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    cfg: StreamPostConfig,
    sink: F,
) -> StreamCircuitReport {
    stream_circuit_623_pp(walks, scans, big4, cfg, Q623PostCfg::PURE_NCT, sink)
}

/// Stream the entire `Q = 623` (`max_q <= 622`, ZERO-MBU) 29-segment circuit through `StreamPostPass(width=623)`.
pub fn stream_circuit_623_pp<W: Walks623Slots, S: Scans623Slots, B: Big4_623Slots, F: FnMut(&[Row])>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    cfg: StreamPostConfig,
    pp: Q623PostCfg,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    assert_eq!(cfg.max_width, TARGET_WIDTH_623, "stream_circuit_623 requires max_width==623");

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    post_pass::set_pp_ops_flags(true, true, true, !pp.peep_expand, true, !pp.join_merge, false);

    let lay = layout_canonical_623();
    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(TARGET_WIDTH_623);
            sp.push_slice(&rows);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: TARGET_WIDTH_623 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(TARGET_WIDTH_623);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: TARGET_WIDTH_623 });
        }};
    }

    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    push_stream!("seg01_Walk1_623", |emit: &mut dyn FnMut(Row)| walks.emit_w1_623(emit));
    push_stream!("seg02_ScanB_623", |emit: &mut dyn FnMut(Row)| scans.emit_scan_b_623(emit));
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_b_to_i2_623(&mut g);
        push_vec!("seg03_Seam_B_to_I2_623", g);
    }
    {
        let i2 = big4.emit_i2_623();
        push_vec!("seg04_ITEM2_623", i2);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_623(Q623_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        push_vec!("seg05_CNEG_I2_623", cneg);
    }
    push_stream!("seg06_E1ScanD_623", |emit: &mut dyn FnMut(Row)| scans.emit_e1_623(emit));
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e1_to_i4_623(&mut g);
        push_vec!("seg07_Seam_E1_to_I4_623", g);
    }
    {
        let i4 = big4.emit_i4_623();
        push_vec!("seg08_ITEM4_623", i4);
    }
    push_stream!("seg09_F18_623", |emit: &mut dyn FnMut(Row)| scans.emit_f18_623(emit));
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_f18_to_w2_623(&mut g);
        push_vec!("seg10_Seam_F18_to_W2_623", g);
    }
    push_stream!("seg11_Walk2_623", |emit: &mut dyn FnMut(Row)| walks.emit_w2_623(emit));
    push_stream!("seg12_ScanI_623", |emit: &mut dyn FnMut(Row)| scans.emit_scan_i_623(emit));
    push_stream!("seg13_Mid_u1_to_zdiff_623", |emit: &mut dyn FnMut(Row)| emit_mid_u1_to_zdiff_623(emit));
    {
        let mut g = Vec::with_capacity(32);
        emit_seam_mid_to_w3_623(&mut g);
        push_vec!("seg14_Seam_Mid_to_W3_623", g);
    }
    push_stream!("seg15_Walk3_623", |emit: &mut dyn FnMut(Row)| walks.emit_w3_623(emit));
    push_stream!("seg16_ScanBp_623", |emit: &mut dyn FnMut(Row)| scans.emit_scan_bp_623(emit));
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_bp_to_i10_623(&mut g);
        push_vec!("seg17_Seam_Bp_to_I10_623", g);
    }
    {
        let i10 = big4.emit_i10_623();
        push_vec!("seg18_ITEM10_623", i10);
    }
    push_stream!("seg19_E5ScanDp_623", |emit: &mut dyn FnMut(Row)| scans.emit_e5_623(emit));
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e5_to_i12_623(&mut g);
        push_vec!("seg20_Seam_E5_to_I12_623", g);
    }
    {
        let i12 = big4.emit_i12_623();
        push_vec!("seg21_ITEM12_623", i12);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q623_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_623(Q623_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        cneg.push([6, Q623_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12_623", cneg);
    }
    push_stream!("seg23_Fp17_623", |emit: &mut dyn FnMut(Row)| scans.emit_fp17_623(emit));
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_fp17_to_w4_623(&mut g);
        push_vec!("seg24_Seam_Fp17_to_W4_623", g);
    }
    push_stream!("seg25_Walk4_623", |emit: &mut dyn FnMut(Row)| walks.emit_w4_623(emit));
    push_stream!("seg26_ScanIp_623", |emit: &mut dyn FnMut(Row)| scans.emit_scan_ip_623(emit));
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15_623", p15);
    }

    let post = sp.finish();
    let saved_no_join = crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.load(Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(saved_no_join, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);

    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < TARGET_WIDTH_623 as u16, "stream_circuit_623: post max_q={} >= 623", post.max_q);
    assert!(post.max_bit <= 65534, "stream_circuit_623: post max_bit={} > 65534", post.max_bit);
    StreamCircuitReport { post, pieces, use_r2_spare: false, use_r3_spare: false }
}

/// Streaming `Q = 623` (`max_q == 622`, ZERO-MBU) builder directly to `OpsWriter::create_default()`.
pub fn build_623_streaming_to_ops_writer<W: Walks623Slots, S: Scans623Slots, B: Big4_623Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
) -> (StreamCircuitReport, algebra::Stats) {
    build_623_streaming_pp(walks, scans, big4, Q623PostCfg::PURE_NCT, true)
}

/// Streaming `Q = 623` (`max_q == 622`) builder with a selectable post-pass config.
/// `write_ops = false` drains the op stream (count-only Pareto runs).
pub fn build_623_streaming_pp<W: Walks623Slots, S: Scans623Slots, B: Big4_623Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    pp: Q623PostCfg,
    write_ops: bool,
) -> (StreamCircuitReport, algebra::Stats) {
    use std::sync::{atomic::Ordering, mpsc};
    let t0 = std::time::Instant::now();
    let threads: usize = 4;
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);
    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_623,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: false,
        ..StreamPostConfig::default()
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);

    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new()
            .name("q623-prod-alg".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_623, |rows: &[Row]| {
                    if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
                });
                while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .name("q623-prod-rowa".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_623, |rows: &[Row]| {
                    if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_tail_fold = std::thread::Builder::new()
            .name("q623-prod-tailfold".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (tail_stats, wc_stats, fold_stats) = {
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            tx_ops.send(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536))).expect("tx_ops");
                        }
                    });
                    let (t_st, w_st) = {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_623,
                            post_pass::WHOLE_CLEANUP_SCRATCH,
                            pp.whole_cln_cap,
                            |rows: &[Row]| fold.push_rows(rows),
                        );
                        let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| wc.push_slice(rows));
                        while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                        (tail_sink.finish(), wc.finish())
                    };
                    let f_st = fold.finish();
                    if !op_buf.is_empty() { tx_ops.send(op_buf).expect("tx_ops final"); }
                    (t_st, w_st, f_st)
                };
                drop(tx_ops);
                (tail_stats, wc_stats, fold_stats)
            })
            .expect("spawn h_tail_fold");

        let h_writer = std::thread::Builder::new()
            .name("q623-prod-writer".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                if !write_ops {
                    while rx_ops.recv().is_ok() {}
                    return;
                }
                let mut writer = crate::ops_io::OpsWriter::create_default().expect("OpsWriter::create_default");
                while let Ok(ops) = rx_ops.recv() {
                    for op in &ops { writer.push(op).expect("OpsWriter::push"); }
                }
                for &r in &post_pass::tail_rows() {
                    writer.push(&row_to_op(r)).expect("OpsWriter::push tail");
                }
                writer.finish().expect("OpsWriter::finish");
            })
            .expect("spawn h_writer");

        let report = stream_circuit_623_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
            if !chunk.is_empty() { tx_alg.send(chunk.to_vec()).expect("tx_alg"); }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, wc_stats, fold_stats) = h_tail_fold.join().expect("h_tail_fold");
        h_writer.join().expect("h_writer");
        (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats)
    });
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);

    let tail_len = post_pass::tail_rows().len() as u64;
    let final_total = fold_stats.out_ops + tail_len;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    eprintln!(
        "\n=== BUILD_623_STREAMING COMPLETE ({:.2}s, threads={}, preset={}) ===",
        t0.elapsed().as_secs_f64(), threads, pp.name
    );
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  post_pass : raw={} -> post={} ccx={} hmr={} chunks={} max_q={} max_bit={}",
        report.post.raw_ops, report.post.post_ops, report.post.post_ccx, report.post.post_hmr,
        report.post.chunks, report.post.max_q, report.post.max_bit
    );
    eprintln!(
        "  algebra   : in={} -> out={} (dropped={}) | row_a_post: out={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) | tail_schn: out={} | whole_cln: out={} (meas={} elig={} simp={})",
        alg_stats.in_rows, alg_stats.out_rows, alg_stats.in_rows.saturating_sub(alg_stats.out_rows),
        row_a_stats.out_rows, row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1, wc_stats.simpler_ccx
    );
    eprintln!(
        "  FINAL 623Q: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total, tail_len, static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        623u128 * (static_t as u128),
        fold_stats.out_hmr, fold_stats.max_q + 1, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth
    );
    eprintln!(
        "[M] Q623_BUILD_SUMMARY pp={} FINAL={} T={} hmr={} max_q={} max_bit={} depth={} QxT={}",
        pp.name, final_total, static_t, fold_stats.out_hmr, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth,
        623u128 * (static_t as u128)
    );
    assert_eq!(fold_stats.max_q, 622, "build_623: expected exact max_q==622 (623Q), got {}", fold_stats.max_q);
    assert!(fold_stats.max_bit <= 65534, "build_623: max_bit={} > 65534", fold_stats.max_bit);
    assert_eq!(fold_stats.depth, 0, "build_623: final depth={} != 0", fold_stats.depth);
    assert!(final_total <= HARD_OP_CAP_623, "build_623: final_total={} > {}!", final_total, HARD_OP_CAP_623);
    (report, alg_stats)
}

/// Production entrypoint for `Q = 623` (`max_q == 622`, ZERO-MBU) streaming circuit builder.
pub fn build_623_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats) {
    std::thread::Builder::new()
        .name("q623-prod-main".into())
        .stack_size(32 << 20)
        .spawn(|| {
            let mut walks = Prod623WalksSlots::default_prod();
            let mut scans = Prod623ScansSlots;
            let mut big4 = Prod623Big4Slots;
            build_623_streaming_to_ops_writer(&mut walks, &mut scans, &mut big4)
        })
        .expect("spawn q623-prod-main")
        .join()
        .expect("q623-prod-main panicked")
}

/// Full 29-segment `Q = 623` (`max_q == 622`, ZERO-MBU) live 3-Simulator verification
/// (`SIM A` `b768=all-1s`, `SIM B` `b768=0`, `SIM C` `b768=0xaaaa`), zero env reads.
pub fn verify_whole_circuit_623_3sim<W: Walks623Slots, S: Scans623Slots, B: Big4_623Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
) {
    verify_623_3sim_inner(walks, scans, big4, Q623PostCfg::PURE_NCT, true);
}

/// [`verify_whole_circuit_623_3sim`] with a selectable post-pass config and no `Q623-RC2` pins
/// (`hmr == 3714`, `max_bit <= 65031`), which are replaced by `max_bit <= 65534`; every other
/// assertion is unchanged.
pub fn verify_whole_circuit_623_3sim_pp<W: Walks623Slots, S: Scans623Slots, B: Big4_623Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    pp: Q623PostCfg,
) {
    verify_623_3sim_inner(walks, scans, big4, pp, false);
}

fn verify_623_3sim_inner<W: Walks623Slots, S: Scans623Slots, B: Big4_623Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    pp: Q623PostCfg,
    pin_rc2: bool,
) {
    use crate::circuit::{BitId, OperationType, QubitId};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use quantum_ecc::eval_stream::generate_test_points;
    use sha3::{
        digest::{ExtendableOutput, Update},
        Shake256,
    };
    use std::sync::{atomic::Ordering, mpsc, Arc};
    use std::time::Instant;

    let xof_seeded = |tag: &[u8]| {
        let mut h = Shake256::default();
        h.update(tag);
        h.finalize_xof()
    };

    let t0 = Instant::now();
    let threads: usize = 4;

    let mut xof_pts = xof_seeded(b"q623-whole-circuit-3sim-live-v1");
    let pts = Arc::new(generate_test_points(&mut xof_pts, 64, 4));
    assert!(pts.targets.len() >= 64);

    let tail_rows = Arc::new(post_pass::tail_rows());
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_623,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: false,
        ..StreamPostConfig::default()
    };

    struct SimOut {
        qubits: Vec<u64>,
        bits: Vec<u64>,
        phase: u64,
        reg_q: [Vec<QubitId>; 2],
        snap_q: Vec<u64>,
        snap_ph: u64,
        b768_injected: bool,
    }

    let spawn_sim = |tag: &'static [u8],
                     b768_override: Option<u64>,
                     rx: mpsc::Receiver<Arc<Vec<crate::circuit::Op>>>,
                     pts_c: Arc<quantum_ecc::eval_stream::TestPoints>,
                     tail_c: Arc<Vec<Row>>|
     -> std::thread::JoinHandle<SimOut> {
        std::thread::Builder::new()
            .name(format!("sim623-{}", std::str::from_utf8(tag).unwrap_or("x")))
            .stack_size(16 << 20)
            .spawn(move || {
                let mut h = Shake256::default();
                h.update(tag);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(TARGET_WIDTH_623, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
                let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
                let mut initialized = false;
                let mut b768_injected = false;
                let mut sim_cond_depth = 0usize;
                let mut sim_rows_seen = 0usize;
                let mut snap_q = vec![0u64; TARGET_WIDTH_623];
                let mut snap_ph = 0u64;

                while let Ok(buf) = rx.recv() {
                    if buf.is_empty() { continue; }
                    if !initialized {
                        for op in buf.iter().take(2000) {
                            if op.kind == OperationType::AppendToRegister {
                                let ri = op.r_target.0 as usize;
                                if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target); }
                                if op.c_target.0 != u64::MAX && (2..4).contains(&ri) { reg_c[ri - 2].push(op.c_target); }
                            }
                        }
                        assert_eq!(reg_q[0].len(), 256); assert_eq!(reg_q[1].len(), 256);
                        assert_eq!(reg_c[0].len(), 256); assert_eq!(reg_c[1].len(), 256);
                        for s in 0..64 {
                            let mask = 1u64 << s;
                            for b in 0..256 {
                                if pts_c.targets[s].0.bit(b) { sim.qubits[reg_q[0][b].0 as usize] |= mask; }
                                if pts_c.targets[s].1.bit(b) { sim.qubits[reg_q[1][b].0 as usize] |= mask; }
                                if pts_c.offsets[s].0.bit(b) { sim.bits[reg_c[0][b].0 as usize] |= mask; }
                                if pts_c.offsets[s].1.bit(b) { sim.bits[reg_c[1][b].0 as usize] |= mask; }
                            }
                        }
                        initialized = true;
                    }
                    if !b768_injected {
                        let mut pos_b768: Option<usize> = None;
                        for (i, op) in buf.iter().enumerate() {
                            if op.kind == OperationType::PushCondition {
                                if sim_cond_depth == 0 && sim_rows_seen + i >= 15_000_000 && op.c_condition == BitId(768) {
                                    pos_b768 = Some(i);
                                    sim_cond_depth += 1;
                                    break;
                                }
                                sim_cond_depth += 1;
                            } else if op.kind == OperationType::PopCondition {
                                sim_cond_depth = sim_cond_depth.checked_sub(1).expect("Patch(0) unmatched Pop");
                            }
                        }
                        sim_rows_seen += buf.len();
                        if let Some(pos_push) = pos_b768 {
                            sim.apply_chunk(&mut exec, buf[..pos_push].iter());
                            assert_eq!(sim.bits[768], u64::MAX, "distinct EC inputs should set b768=all-1s");
                            snap_q.copy_from_slice(&sim.qubits);
                            snap_ph = sim.phase;
                            if let Some(ov) = b768_override {
                                sim.bits[768] = ov;
                            }
                            sim.apply_chunk(&mut exec, buf[pos_push..].iter());
                            b768_injected = true;
                        } else {
                            sim.apply_chunk(&mut exec, buf.iter());
                        }
                    } else {
                        sim.apply_chunk(&mut exec, buf.iter());
                    }
                }
                let mut tbuf = Vec::with_capacity(tail_c.len());
                for &r in tail_c.iter() { tbuf.push(row_to_op(r)); }
                sim.apply_chunk(&mut exec, tbuf.iter());
                SimOut {
                    qubits: sim.qubits,
                    bits: sim.bits,
                    phase: sim.phase,
                    reg_q,
                    snap_q,
                    snap_ph,
                    b768_injected,
                }
            })
            .expect("spawn sim623 thread")
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);
    let (tx_sa, rx_sa) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sb, rx_sb) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sc, rx_sc) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);

    let h_sim_a = spawn_sim(b"q623-3sim-a", None, rx_sa, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_b = spawn_sim(b"q623-3sim-b", Some(0u64), rx_sb, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_c = spawn_sim(b"q623-3sim-c", Some(0xaaaa_aaaa_aaaa_aaaa_u64), rx_sc, Arc::clone(&pts), Arc::clone(&tail_rows));

    let mut b65532_touched = 0usize;
    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_623, |rows: &[Row]| {
                    if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
                });
                while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_623, |rows: &[Row]| {
                    if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let h_tail_fold = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let send_all = |buf: Vec<crate::circuit::Op>| {
                    if buf.is_empty() { return; }
                    let arc = Arc::new(buf);
                    tx_sa.send(Arc::clone(&arc)).expect("tx_sa");
                    tx_sb.send(Arc::clone(&arc)).expect("tx_sb");
                    tx_sc.send(arc).expect("tx_sc");
                };
                let (tail_stats, wc_stats, fold_stats) = {
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            let full = std::mem::replace(&mut op_buf, Vec::with_capacity(65_536));
                            send_all(full);
                        }
                    });
                    let (t_st, w_st) = {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_623,
                            post_pass::WHOLE_CLEANUP_SCRATCH,
                            pp.whole_cln_cap,
                            |rows: &[Row]| fold.push_rows(rows),
                        );
                        let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| wc.push_slice(rows));
                        while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                        (tail_sink.finish(), wc.finish())
                    };
                    let f_st = fold.finish();
                    send_all(op_buf);
                    (t_st, w_st, f_st)
                };
                drop(tx_sa);
                drop(tx_sb);
                drop(tx_sc);
                (tail_stats, wc_stats, fold_stats)
            })
            .expect("spawn h_tail_fold");

        let report = stream_circuit_623_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
            for &r in chunk {
                if r.contains(&65532) { b65532_touched += 1; }
            }
            if !chunk.is_empty() { tx_alg.send(chunk.to_vec()).expect("tx_alg"); }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, wc_stats, fold_stats) = h_tail_fold.join().expect("h_tail_fold");
        (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats)
    });
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);

    let sim_a = h_sim_a.join().expect("h_sim_a");
    let sim_b = h_sim_b.join().expect("h_sim_b");
    let sim_c = h_sim_c.join().expect("h_sim_c");
    assert!(sim_a.b768_injected && sim_b.b768_injected && sim_c.b768_injected, "never observed Patch(0) open PushCondition(b768)!");
    let reg_q = &sim_a.reg_q;
    let tail = &*tail_rows;

    let mut is_out_q = [false; TARGET_WIDTH_623];
    for b in 0..256 {
        is_out_q[reg_q[0][b].0 as usize] = true;
        is_out_q[reg_q[1][b].0 as usize] = true;
    }
    let check_ec = |sim: &SimOut| -> u64 {
        let mut pm = 0u64;
        for s in 0..64 {
            let mut gx = U256::ZERO;
            let mut gy = U256::ZERO;
            for b in 0..256 {
                if (sim.qubits[reg_q[0][b].0 as usize] >> s) & 1 != 0 { gx.set_bit(b, true); }
                if (sim.qubits[reg_q[1][b].0 as usize] >> s) & 1 != 0 { gy.set_bit(b, true); }
            }
            if gx == pts.expected[s].0 && gy == pts.expected[s].1 { pm |= 1u64 << s; }
        }
        pm
    };

    let pm_a = check_ec(&sim_a);
    let ph_err_a = (sim_a.phase & pm_a).count_ones();
    let anc_err_a: usize = (0..TARGET_WIDTH_623).filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0).count();
    let dirty_a_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_62550: u64 = sim_a.bits[62_550] | sim_a.bits[62_551];
    let dirty_a_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_65500: u64 = sim_a.bits[65_500] | sim_a.bits[65_501];
    let dirty_a_65532: u64 = sim_a.bits[65_532];
    let dirty_a_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_a.bits[b]);

    let mut leak_b_q = 0u64;
    for q in 0..TARGET_WIDTH_623 { leak_b_q |= sim_b.qubits[q] ^ sim_b.snap_q[q]; }
    let leak_b_ph = sim_b.phase ^ sim_b.snap_ph;
    let dirty_b_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_b.bits[b]);
    let dirty_b_62550: u64 = sim_b.bits[62_550] | sim_b.bits[62_551];
    let dirty_b_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_b.bits[b]);
    let dirty_b_65500: u64 = sim_b.bits[65_500] | sim_b.bits[65_501];
    let dirty_b_65532: u64 = sim_b.bits[65_532];
    let dirty_b_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_b.bits[b]);

    let en_c: u64 = 0xaaaa_aaaa_aaaa_aaaa;
    let dis_c: u64 = !en_c;
    let pm_c = check_ec(&sim_c) & en_c;
    let ph_err_c = (sim_c.phase & pm_c).count_ones();
    let anc_err_c: usize = (0..TARGET_WIDTH_623).filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0).count();
    let mut leak_c_dis_q = 0u64;
    for q in 0..TARGET_WIDTH_623 { leak_c_dis_q |= (sim_c.qubits[q] ^ sim_c.snap_q[q]) & dis_c; }
    let leak_c_dis_ph = (sim_c.phase ^ sim_c.snap_ph) & dis_c;
    let dirty_c_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_62550: u64 = sim_c.bits[62_550] | sim_c.bits[62_551];
    let dirty_c_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_65500: u64 = sim_c.bits[65_500] | sim_c.bits[65_501];
    let dirty_c_65532: u64 = sim_c.bits[65_532];
    let dirty_c_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_c.bits[b]);

    let final_total = fold_stats.out_ops + tail.len() as u64;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    eprintln!("\n=== [M] Q=623 WHOLE-CIRCUIT 3-SIM LIVE VERIFICATION ({:.1}s, preset={}) ===", t0.elapsed().as_secs_f64(), pp.name);
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) -> tail={} -> wc={} (meas={} elig={}) -> FINAL={} (+{} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={} | b65532_up={}",
        report.post.raw_ops, report.post.post_ops, alg_stats.out_rows, row_a_stats.out_rows,
        row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1,
        final_total, tail.len(), static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        623u128 * (static_t as u128),
        fold_stats.out_hmr, fold_stats.max_q + 1, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth, b65532_touched
    );
    eprintln!(
        "  SIM A (b768=all-1s): PASS={}/64 ph_err={} anc_err={} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63999={:#x} cl_65532={:#x} cl_65032_65534={:#x}",
        pm_a.count_ones(), ph_err_a, anc_err_a, dirty_a_b512, dirty_a_62550, dirty_a_walk, dirty_a_65532, dirty_a_hi
    );
    eprintln!(
        "  SIM B (b768=0x0000): q_leak={:#x} ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63999={:#x} cl_65532={:#x} cl_65032_65534={:#x}",
        leak_b_q, leak_b_ph, dirty_b_b512, dirty_b_62550, dirty_b_walk, dirty_b_65532, dirty_b_hi
    );
    eprintln!(
        "  SIM C (b768=0xaaaa): PASS={}/32 ph_err={} anc_err={} | dis_q_leak={:#x} dis_ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63999={:#x} cl_65532={:#x} cl_65032_65534={:#x}",
        pm_c.count_ones(), ph_err_c, anc_err_c, leak_c_dis_q, leak_c_dis_ph, dirty_c_b512, dirty_c_62550, dirty_c_walk, dirty_c_65532, dirty_c_hi
    );

    assert_eq!(fold_stats.max_q, 622, "max_q must be exact 622 (623Q)!");
    assert!(final_total <= 4_000_000_000, "FINAL ops {} > 4,000,000,000!", final_total);
    if pin_rc2 {
        assert_eq!(fold_stats.out_hmr, 3714, "expected exact hmr==3714 (ZERO-MBU Route 3, passenger-independent k=127)!");
        assert!(fold_stats.max_bit <= 65031, "max_bit={} > 65031!", fold_stats.max_bit);
    } else {
        assert!(fold_stats.max_bit <= 65534, "max_bit={} > 65534!", fold_stats.max_bit);
    }
    assert_eq!(fold_stats.depth, 0, "final depth != 0!");
    assert_eq!(b65532_touched, 0, "reserved bit 65532 touched upstream of RowAChainSink!");
    assert!(pm_a.count_ones() >= 62, "Sim A PASS too low: {}/64", pm_a.count_ones());
    assert_eq!(ph_err_a, 0, "Sim A phase error!");
    assert_eq!(anc_err_a, 0, "Sim A ancilla error!");
    assert_eq!(dirty_a_b512, 0, "Sim A dirty b512..=9985!");
    assert_eq!(dirty_a_62550, 0, "Sim A dirty b62550!");
    assert_eq!(dirty_a_walk, 0, "Sim A dirty b62552..=63999!");
    assert_eq!(dirty_a_65500, 0, "Sim A dirty b65500/65501!");
    assert_eq!(dirty_a_65532, 0, "Sim A dirty b65532!");
    assert_eq!(dirty_a_hi, 0, "Sim A dirty b65032..=65534!");
    assert_eq!(leak_b_q, 0, "Sim B qubit leak!");
    assert_eq!(leak_b_ph, 0, "Sim B phase leak!");
    assert_eq!(dirty_b_b512, 0, "Sim B dirty b512..=9985!");
    assert_eq!(dirty_b_62550, 0, "Sim B dirty b62550!");
    assert_eq!(dirty_b_walk, 0, "Sim B dirty b62552..=63999!");
    assert_eq!(dirty_b_65500, 0, "Sim B dirty b65500/65501!");
    assert_eq!(dirty_b_65532, 0, "Sim B dirty b65532!");
    assert_eq!(dirty_b_hi, 0, "Sim B dirty b65032..=65534!");
    assert!(pm_c.count_ones() >= 30, "Sim C enabled PASS too low: {}/32", pm_c.count_ones());
    assert_eq!(ph_err_c, 0, "Sim C phase error!");
    assert_eq!(anc_err_c, 0, "Sim C ancilla error!");
    assert_eq!(leak_c_dis_q, 0, "Sim C disabled qubit leak!");
    assert_eq!(leak_c_dis_ph, 0, "Sim C disabled phase leak!");
    assert_eq!(dirty_c_b512, 0, "Sim C dirty b512..=9985!");
    assert_eq!(dirty_c_62550, 0, "Sim C dirty b62550!");
    assert_eq!(dirty_c_walk, 0, "Sim C dirty b62552..=63999!");
    assert_eq!(dirty_c_65500, 0, "Sim C dirty b65500/65501!");
    assert_eq!(dirty_c_65532, 0, "Sim C dirty b65532!");
    assert_eq!(dirty_c_hi, 0, "Sim C dirty b65032..=65534!");
    eprintln!("WHOLE_CIRCUIT_623_3SIM_PASS");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn secp256k1_p() -> U256 {
        U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
    }

    fn secp256k1_curve() -> WeierstrassEllipticCurve {
        WeierstrassEllipticCurve {
            modulus: secp256k1_p(),
            a: U256::from(0),
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        }
    }

    fn xof_seeded(tag: &[u8]) -> sha3::Shake256Reader {
        let mut h = Shake256::default();
        h.update(tag);
        h.finalize_xof()
    }

    fn sim_rows<R: XofReader>(s: &mut Simulator<'_, R>, st: &mut SimExecState, rows: &[Row]) {
        let mut buf = Vec::with_capacity(65_536);
        for chunk in rows.chunks(65_536) {
            buf.clear();
            for &r in chunk { buf.push(row_to_op(r)); }
            s.apply_chunk(st, buf.iter());
        }
    }

    fn pack_u256(vals: &[U256; 64], lanes: &[u16], dst: &mut [u64]) {
        for (bit_i, &q) in lanes.iter().enumerate() {
            let mut w = 0u64;
            for shot in 0..64 {
                if vals[shot].bit(bit_i) { w |= 1u64 << shot; }
            }
            dst[q as usize] = w;
        }
    }

    fn unpack_u256(lanes: &[u16], src: &[u64]) -> [U256; 64] {
        let mut out = [U256::ZERO; 64];
        for shot in 0..64 {
            let mut limbs = [0u64; 4];
            for (bit_i, &q) in lanes.iter().enumerate() {
                if ((src[q as usize] >> shot) & 1) != 0 {
                    limbs[bit_i / 64] |= 1u64 << (bit_i % 64);
                }
            }
            out[shot] = U256::from_limbs(limbs);
        }
        out
    }

    fn rand_u64(xof: &mut sha3::Shake256Reader) -> u64 {
        let mut b = [0u8; 8];
        xof.read(&mut b);
        u64::from_le_bytes(b)
    }

    /// Live quantum verification of Mid_623, CNEG_623, AND bit-exact 64-shot simulation of ALL 7 Route-3 Q=623 seams!
    #[test]
    #[ignore]
    fn verify_mid_cneg_and_seams_623() {
        // 0. Static bijection check on V_LANES_E19_623 & layout_canonical_623:
        let mut walk_all: Vec<u16> = (0..493).collect();
        walk_all.push(H1_LANE_623);
        walk_all.push(SIG_LANE_623);
        walk_all.extend_from_slice(&V_LANES_E19_623);
        walk_all.sort_unstable();
        assert_eq!(walk_all, (0..623u16).collect::<Vec<_>>(), "Route-3 Walk layout must biject 0..623");
        assert_eq!(V_LANES_E19_623[126], 500);
        assert_eq!(V_LANES_E19_623[127], 501);
        let lay = layout_canonical_623();
        let mut b4_all: Vec<u16> = Vec::with_capacity(623);
        b4_all.extend_from_slice(&lay.r);
        b4_all.extend_from_slice(&lay.y);
        b4_all.extend_from_slice(&lay.pass);
        b4_all.extend_from_slice(&lay.clean);
        b4_all.sort_unstable();
        assert_eq!(b4_all, (0..623u16).collect::<Vec<_>>(), "Big-4 canonical 623 layout must biject 0..623");

        let p = secp256k1_p();
        let c = secp256k1_curve();
        let mut xof = xof_seeded(b"q623-mid-cneg-seams-64");
        let mut u1 = [U256::ZERO; 64];
        let mut lam = [U256::ZERO; 64];
        let mut a_s = [U256::ZERO; 64];
        let mut z_want = [U256::ZERO; 64];
        let mut n = 0usize;
        while n < 64 {
            let mut b1 = [0u8; 32];
            let mut b2 = [0u8; 32];
            xof.read(&mut b1);
            xof.read(&mut b2);
            let k1 = U256::from_le_bytes(b1) % c.order;
            let k2 = U256::from_le_bytes(b2) % c.order;
            if k1.is_zero() || k2.is_zero() { continue; }
            let p1 = c.mul(c.gx, c.gy, k1);
            let p2 = c.mul(c.gx, c.gy, k2);
            if p1.0 == p2.0 { continue; }
            let p3 = c.add(p1.0, p1.1, p2.0, p2.1);
            u1[n] = if p1.0 >= p2.0 { p1.0 - p2.0 } else { p - (p2.0 - p1.0) };
            let w = if p1.1 >= p2.1 { p1.1 - p2.1 } else { p - (p2.1 - p1.1) };
            let exp = p - U256::from(2);
            let mut base = u1[n] % p;
            let mut inv = U256::from(1);
            for i in 0..256 {
                if exp.bit(i) { inv = inv.mul_mod(base, p); }
                base = base.mul_mod(base, p);
            }
            lam[n] = w.mul_mod(inv, p);
            a_s[n] = p2.0;
            z_want[n] = if p3.0 >= p2.0 { p3.0 - p2.0 } else { p - (p2.0 - p3.0) };
            n += 1;
        }

        // 1. Mid_623 (max_q = 612 <= 622):
        let mut mid_rows = Vec::new();
        emit_mid_u1_to_zdiff_623(&mut |r| mid_rows.push(r));
        let ms = cuts::piece_stats(&mid_rows);
        assert!(ms.max_q.unwrap() < 623, "Mid_623 max_q >= 623: {:?}", ms.max_q);
        assert_eq!(ms.hmr, 0);
        let mut sx = xof_seeded(b"q623-mid-sim");
        let mut sim = Simulator::new(623, 65536, &mut sx);
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        pack_u256(&a_s, &q0_256, &mut sim.bits);
        pack_u256(&u1, &q0_256, &mut sim.qubits);
        pack_u256(&lam, &q256_512, &mut sim.qubits);
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &mid_rows);
        assert_eq!(sim.phase, 0);
        assert_eq!(unpack_u256(&q0_256, &sim.qubits), z_want);
        assert_eq!(unpack_u256(&q256_512, &sim.qubits), lam);
        for q in 512..623 { assert_eq!(sim.qubits[q], 0, "Mid_623 dirty q{q}"); }
        for b in 25200..51700 { assert_eq!(sim.bits[b], 0, "Mid_623 dirty bit {b}"); }
        eprintln!("[M] Mid_623 64/64 PASS | ops={} ccx={} max_q={}", ms.ops, ms.ccx, ms.max_q.unwrap());

        // 2. CNEG_623 (sigma=621, max_q <= 621):
        let mut cneg_rows = Vec::new();
        emit_cneg_mod_p_623(Q623_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg_rows);
        let cs = cuts::piece_stats(&cneg_rows);
        assert!(cs.max_q.unwrap() < 623, "CNEG_623 max_q >= 623: {:?}", cs.max_q);
        assert_eq!(cs.hmr, 0);
        let mut sx2 = xof_seeded(b"q623-cneg-sim");
        let mut sim2 = Simulator::new(623, 65536, &mut sx2);
        pack_u256(&lam, &lay.y, &mut sim2.qubits);
        pack_u256(&u1, &lay.r, &mut sim2.qubits);
        let sig_mask = 0x55aa_33cc_f00f_1234u64;
        sim2.qubits[Q623_BIG4_SIGMA as usize] = sig_mask;
        let init_r: Vec<u64> = lay.r.iter().map(|&q| sim2.qubits[q as usize]).collect();
        let mut st2 = SimExecState::new();
        sim_rows(&mut sim2, &mut st2, &cneg_rows);
        assert_eq!(sim2.phase, 0);
        let gy = unpack_u256(&lay.y, &sim2.qubits);
        for s in 0..64 {
            let want = if ((sig_mask >> s) & 1) != 0 && !lam[s].is_zero() { p - lam[s] } else { lam[s] };
            assert_eq!(gy[s], want, "CNEG_623 mismatch shot {s}");
        }
        for (i, &q) in lay.r.iter().enumerate() { assert_eq!(sim2.qubits[q as usize], init_r[i]); }
        for &q in &lay.clean { assert_eq!(sim2.qubits[q as usize], 0); }
        eprintln!("[M] CNEG_623 64/64 PASS | ops={} ccx={} max_q={}", cs.ops, cs.ccx, cs.max_q.unwrap());

        // 3. Bit-exact 64-shot live quantum simulation of ALL 7 Route-3 Q=623 seams (routing + Hmr phase repay!):
        let mut verify_seam = |nm: &str,
                           emit_fn: fn(&mut Vec<Row>),
                           src_groups: &[&[u16]],
                           dst_groups: &[&[u16]],
                           erased_q: &[u16],
                           erased_b: &[u16]| {
            let mut g = Vec::new();
            emit_fn(&mut g);
            let gs = cuts::piece_stats(&g);
            let mq = gs.max_q.unwrap();
            assert!(mq < 623, "seam {nm} max_q={mq} >= 623");
            assert_eq!(gs.hmr as usize, erased_q.len(), "seam {nm} hmr mismatch");

            let mut sx_s = xof_seeded(nm.as_bytes());
            let mut s_val = Simulator::new(623, 65536, &mut sx_s);
            let mut expected_dst = [0u64; 623];
            let mut erased_vals = Vec::with_capacity(erased_q.len());
            let mut src_used = [false; 623];
            for (sg, dg) in src_groups.iter().zip(dst_groups.iter()) {
                assert_eq!(sg.len(), dg.len());
                for (&sq, &dq) in sg.iter().zip(dg.iter()) {
                    assert!(!src_used[sq as usize], "seam {nm} duplicate src q{sq}");
                    src_used[sq as usize] = true;
                    let v = rand_u64(&mut xof);
                    s_val.qubits[sq as usize] = v;
                    expected_dst[dq as usize] = v;
                }
            }
            for &eq in erased_q {
                assert!(!src_used[eq as usize], "seam {nm} erased q{eq} overlaps live src!");
                src_used[eq as usize] = true;
                let v = rand_u64(&mut xof);
                s_val.qubits[eq as usize] = v;
                erased_vals.push(v);
            }
            let mut st_s = SimExecState::new();
            sim_rows(&mut s_val, &mut st_s, &g);
            // Verify every qubit 0..623 matches expected_dst (including ALL clean output lanes == 0!):
            for q in 0..623 {
                assert_eq!(s_val.qubits[q], expected_dst[q], "seam {nm} output mismatch at q{q}");
            }
            // Verify phase repayment identity: phase == XOR_j (erased_val[j] & sim.bits[erased_b[j]])!
            let mut expect_ph = 0u64;
            for (&ev, &eb) in erased_vals.iter().zip(erased_b.iter()) {
                expect_ph ^= ev & s_val.bits[eb as usize];
            }
            assert_eq!(s_val.phase, expect_ph, "seam {nm} Hmr phase mismatch!");
            eprintln!("[M] Seam {nm:<9} 64/64 LIVE PASS | ops={} hmr={} max_q={}", gs.ops, gs.hmr, mq);
        };

        let q0_109: Vec<u16> = (0..109).collect();
        let q0_128: Vec<u16> = (0..128).collect();
        let q109_128: Vec<u16> = (109..128).collect();
        let q256_493: Vec<u16> = (256..493).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let q512_621: Vec<u16> = (512..621).collect();
        let mut q256_493_b = q256_493.clone();
        q256_493_b.extend_from_slice(&cuts_walkscans_e19::B_OUT_LANES_626);
        let mut q256_493_bp = q256_493.clone();
        q256_493_bp.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626);
        let mut q_rebuilt_128: Vec<u16> = (512..621).collect();
        q_rebuilt_128.extend(128..147u16);
        let w2_eq: Vec<u16> = W2_ENTRY_HMR_E19_626.iter().map(|x| x.0).collect();
        let w2_eb: Vec<u16> = W2_ENTRY_HMR_E19_626.iter().map(|x| x.1).collect();
        let w3_eq: Vec<u16> = W3_ENTRY_HMR_E19_626.iter().map(|x| x.0).collect();
        let w3_eb: Vec<u16> = W3_ENTRY_HMR_E19_626.iter().map(|x| x.1).collect();
        let w4_eq: Vec<u16> = W4_ENTRY_HMR_E19_626.iter().map(|x| x.0).collect();
        let w4_eb: Vec<u16> = W4_ENTRY_HMR_E19_626.iter().map(|x| x.1).collect();

        verify_seam("B->I2", emit_seam_b_to_i2_623,
            &[&V_LANES_E19_623, &q256_493_b, &q0_109, &[SIG_LANE_623]],
            &[&q0_128, &q256_512, &q512_621, &[Q623_BIG4_SIGMA]],
            &q109_128, &E1_ERASE_BITS_623);
        verify_seam("E1->I4", emit_seam_e1_to_i4_623,
            &[&q_rebuilt_128, &q256_512, &q0_109, &[Q623_BIG4_SIGMA]],
            &[&q0_128, &q256_512, &q512_621, &[Q623_BIG4_SIGMA]],
            &q109_128, &F18_ERASE_BITS_623);
        verify_seam("F18->W2", emit_seam_f18_to_w2_623,
            &[&q0_128, &q256_493, &q_rebuilt_128, &[Q623_BIG4_SIGMA]],
            &[&q0_128, &q256_493, &V_LANES_E19_623, &[SIG_LANE_623]],
            &w2_eq, &w2_eb);
        verify_seam("Mid->W3", emit_seam_mid_to_w3_623,
            &[&q0_256, &q256_493],
            &[&q0_256, &q256_493],
            &w3_eq, &w3_eb);
        verify_seam("Bp->I10", emit_seam_bp_to_i10_623,
            &[&q0_128, &q256_493_bp, &V_LANES_E19_623[0..109], &[SIG_LANE_623]],
            &[&q0_128, &q256_512, &q512_621, &[Q623_BIG4_SIGMA]],
            &V_LANES_E19_623[109..128], &E5_ERASE_BITS_623);
        verify_seam("E5->I12", emit_seam_e5_to_i12_623,
            &[&q_rebuilt_128, &q256_512, &q0_109, &[Q623_BIG4_SIGMA]],
            &[&q0_128, &q256_512, &q512_621, &[Q623_BIG4_SIGMA]],
            &q109_128, &FP17_ERASE_BITS_623);
        verify_seam("Fp17->W4", emit_seam_fp17_to_w4_623,
            &[&q_rebuilt_128, &q256_493, &q0_128, &[Q623_BIG4_SIGMA]],
            &[&q0_128, &q256_493, &V_LANES_E19_623, &[SIG_LANE_623]],
            &w4_eq, &w4_eb);

        eprintln!("VERIFY_MID_CNEG_AND_SEAMS_623_PASS");
    }

    /// Run full 5-stage stock POST623 (INCLUDING row_a_post::run_pipelined(623)!) + 64/64 live EC cert
    /// on BOTH Big-4 R39 Q=623 cores (`I2_623` / `I10_623` and `I4_623` / `I12_623`, `max_q == 622`).
    #[test]
    #[ignore]
    fn verify_big4_r39_q623_live_post623() {
        use std::sync::{atomic::Ordering, mpsc};
        let p = secp256k1_p();
        let lay = layout_canonical_623();
        let mut xof = xof_seeded(b"q623-big4-r39-live-64");

        // Generate 64 valid Big-4 inputs: r in [8, 2^128), y in [0, p - 3*r) (valid for both I2 & I4!)
        let mut r_in = [U256::ZERO; 64];
        let mut y_in = [U256::ZERO; 64];
        let mut y_i2_want = [U256::ZERO; 64];
        let mut y_i4_want = [U256::ZERO; 64];
        for s in 0..64 {
            let mut br = [0u8; 16];
            let mut by = [0u8; 32];
            xof.read(&mut br);
            xof.read(&mut by);
            let mut rv = U256::from_le_slice(&br);
            if rv < U256::from(8) { rv += U256::from(8); }
            let mut yv = U256::from_le_bytes(by) % p;
            let bound = p - rv * U256::from(3);
            if yv >= bound { yv %= bound; }
            r_in[s] = rv;
            y_in[s] = yv;
            y_i2_want[s] = yv.mul_mod(rv, p);
            let exp = p - U256::from(2);
            let mut base = rv % p;
            let mut inv = U256::from(1);
            for i in 0..256 {
                if exp.bit(i) { inv = inv.mul_mod(base, p); }
                base = base.mul_mod(base, p);
            }
            y_i4_want[s] = yv.mul_mod(inv, p);
        }

        // Prepend 512 AppendToRegister rows covering ALL 494 live qubits (r + y + pass) + 18 clean padding qubits
        // so AlgebraSink & row_a_post::run_pipelined(623) treat every live wire as unknown and clean[18..] as |0>.
        let mut decl_rows: Vec<Row> = Vec::with_capacity(514);
        decl_rows.push([1, 0, NONE, NONE]);
        decl_rows.push([1, 1, NONE, NONE]);
        let mut decl_q: Vec<u16> = Vec::with_capacity(512);
        decl_q.extend_from_slice(&lay.r);
        decl_q.extend_from_slice(&lay.y);
        decl_q.extend_from_slice(&lay.pass);
        decl_q.extend_from_slice(&lay.clean[..18]);
        assert_eq!(decl_q.len(), 512);
        for (idx, &q) in decl_q.iter().enumerate() {
            decl_rows.push([2, (idx / 256) as u16, q, NONE]);
        }

        let run_5stage_post623 = |raw: &[Row]| -> (Vec<crate::circuit::Op>, u64, u64, u64, u16, u16) {
            post_pass::set_pp_ops_flags(true, true, true, true, true, true, false);
            crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
            crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
            crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
            crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(true, Ordering::Relaxed);

            let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(8);
            let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(8);
            let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);

            let (ops, fold_stats) = std::thread::scope(|sc| {
                let h_alg = sc.spawn(move || {
                    let mut alg = AlgebraSink::new(TARGET_WIDTH_623, |rows: &[Row]| {
                        if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
                    });
                    while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                    let _ = alg.finish();
                    drop(tx_rowa);
                });
                let h_rowa = sc.spawn(move || {
                    let _ = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_623, |rows: &[Row]| {
                        if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
                    });
                    drop(tx_tail);
                });
                let h_fold = sc.spawn(move || {
                    let mut out_ops: Vec<crate::circuit::Op> = Vec::with_capacity(raw.len());
                    let f_st = {
                        let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(|op: &crate::circuit::Op| {
                            out_ops.push(*op);
                        });
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_623,
                            post_pass::WHOLE_CLEANUP_SCRATCH,
                            0,
                            |rows: &[Row]| fold.push_rows(rows),
                        );
                        let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| wc.push_slice(rows));
                        while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                        let _ = tail_sink.finish();
                        let _ = wc.finish();
                        fold.finish()
                    };
                    (out_ops, f_st)
                });
                let cfg = StreamPostConfig {
                    max_width: TARGET_WIDTH_623,
                    cut_lo: 10_000_000,
                    cut_hi: 12_000_000,
                    threads: 4,
                    run_pre_peephole: true,
                    tight_chunk_width: true,
                    ..StreamPostConfig::default()
                };
                let mut sp = StreamPostPass::new(cfg, |chunk: &[Row]| {
                    if !chunk.is_empty() { tx_alg.send(chunk.to_vec()).expect("tx_alg"); }
                });
                sp.set_piece_width_cap(TARGET_WIDTH_623);
                sp.push_slice(&decl_rows);
                sp.push_slice(raw);
                let _ = sp.finish();
                drop(tx_alg);
                h_alg.join().unwrap();
                h_rowa.join().unwrap();
                h_fold.join().unwrap()
            });
            crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
            post_pass::set_pp_ops_clean(false);
            (ops, fold_stats.out_ops, fold_stats.out_ccx + fold_stats.out_ccz, fold_stats.out_hmr, fold_stats.max_q, fold_stats.max_bit)
        };

        let mut check_ops = |tag: &str, ops: &[crate::circuit::Op], want_y: &[U256; 64], bit_lo: u16, bit_hi: u16| {
            let mut sx = xof_seeded(tag.as_bytes());
            let mut sim = Simulator::new(623, 65536, &mut sx);
            pack_u256(&r_in, &lay.r, &mut sim.qubits);
            pack_u256(&y_in, &lay.y, &mut sim.qubits);
            let mut pass_init = Vec::with_capacity(lay.pass.len());
            for &pq in &lay.pass {
                let v = rand_u64(&mut xof);
                sim.qubits[pq as usize] = v;
                pass_init.push(v);
            }
            let r_init: Vec<u64> = lay.r.iter().map(|&q| sim.qubits[q as usize]).collect();
            let mut st = SimExecState::new();
            for chunk in ops.chunks(65_536) {
                sim.apply_chunk(&mut st, chunk.iter());
            }
            assert_eq!(sim.phase, 0, "{tag}: nonzero phase {:#x}", sim.phase);
            let got_y = unpack_u256(&lay.y, &sim.qubits);
            assert_eq!(&got_y, want_y, "{tag}: output y mismatch");
            for (i, &q) in lay.r.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], r_init[i], "{tag}: r[{i}] mutated");
            }
            for (i, &q) in lay.pass.iter().enumerate() {
                assert_eq!(sim.qubits[q as usize], pass_init[i], "{tag}: pass[{i}] (q{q}) mutated");
            }
            for &q in &lay.clean {
                assert_eq!(sim.qubits[q as usize], 0, "{tag}: dirty clean q{q}");
            }
            for b in 64_000..65_535u16 {
                if !(bit_lo..bit_hi).contains(&b) {
                    assert_eq!(sim.bits[b as usize], 0, "{tag}: leaked outside private bit range at bit {b}");
                }
            }
        };

        for (tag, (raw, rec), want) in [
            ("I2_623", wired_i2_623(), &y_i2_want),
            ("I4_623", wired_i4_623(), &y_i4_want),
        ] {
            let raw_ops: Vec<crate::circuit::Op> = raw.iter().map(|&r| row_to_op(r)).collect();
            check_ops(&format!("{tag}_RAW"), &raw_ops, want, rec.bit_lo, rec.bit_hi_excl);
            let (post_ops, n_ops, n_t, n_hmr, mq, mb) = run_5stage_post623(&raw);
            assert_eq!(mq, 622, "{tag}: POST623 max_q={mq} != 622");
            assert_eq!(n_hmr, rec.core_hmr as u64, "{tag}: POST623 hmr mismatch");
            check_ops(&format!("{tag}_POST623"), &post_ops, want, rec.bit_lo, rec.bit_hi_excl);
            eprintln!(
                "[M] {tag} RAW + 5-STAGE POST623 64/64 PASS | raw_ops={} raw_ccx={} | post623_ops={} post623_T={} hmr={} max_q={} max_bit={}",
                rec.core_ops, rec.core_ccx, n_ops, n_t, n_hmr, mq, mb
            );
        }
        eprintln!("VERIFY_BIG4_R39_Q623_LIVE_POST623_PASS");
    }

    /// Live quantum verification of R34 Option-A Walks (`H = 1`, `max_q == 622`, `V[126] = 500`, `237` passengers)
    /// across BOTH `kf = (99, 99)` (production!) AND `kf = (103, 103)` (`W3->W4` full coupled pair + Bezout check
    /// + exact classical bit cleanliness on `62552..=63999` + zero collision on `63997` & `64000..=65534`!).
    #[test]
    #[ignore]
    fn verify_walks_r34_q623_both_kf() {
        use std::sync::atomic::Ordering;
        assert_eq!(walkpair_k5::V_LANES_E19_624, V_LANES_E19_623);
        walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);

        let p = secp256k1_p();
        let c = secp256k1_curve();
        let mut xof = xof_seeded(b"q623-walks-r34-both-kf-64");
        let mut u1 = [U256::ZERO; 64];
        let mut p237 = [U256::ZERO; 64];
        let mut n = 0usize;
        while n < 64 {
            let mut b1 = [0u8; 32];
            let mut b2 = [0u8; 32];
            xof.read(&mut b1);
            xof.read(&mut b2);
            let k1 = U256::from_le_bytes(b1) % c.order;
            let k2 = U256::from_le_bytes(b2) % c.order;
            if k1.is_zero() || k2.is_zero() { continue; }
            let p1 = c.mul(c.gx, c.gy, k1);
            let p2 = c.mul(c.gx, c.gy, k2);
            if p1.0 == p2.0 { continue; }
            u1[n] = if p1.0 >= p2.0 { p1.0 - p2.0 } else { p - (p2.0 - p1.0) };
            let mut bp = [0u8; 32];
            xof.read(&mut bp);
            p237[n] = U256::from_le_bytes(bp) & ((U256::from(1) << 237) - U256::from(1));
            n += 1;
        }

        let q0_256: Vec<u16> = (0..256).collect();
        let q0_128: Vec<u16> = (0..128).collect();
        let q256_493: Vec<u16> = (256..493).collect();

        for (tag, kf) in [("kf99", 99usize), ("kf103", 103usize)] {
            let cfg = walkpair_k5::WalkConfig {
                k_fast_w1: kf,
                k_fast_w2: kf,
                ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
            };
            let mut slots = Prod623WalksSlots { cfg };
            let mut w1_rows: Vec<Row> = Vec::new();
            slots.emit_w1_623(&mut |r| w1_rows.push(r));
            let s1 = cuts::piece_stats(&w1_rows);
            assert_eq!(s1.max_q.unwrap(), 622, "{tag}: W1 max_q != 622");
            let mut w3_rows: Vec<Row> = Vec::new();
            slots.emit_w3_623(&mut |r| w3_rows.push(r));
            let mut w4_rows: Vec<Row> = Vec::new();
            slots.emit_w4_623(&mut |r| w4_rows.push(r));

            let s3 = cuts::piece_stats(&w3_rows);
            let s4 = cuts::piece_stats(&w4_rows);
            let mq3 = s3.max_q.unwrap();
            let mq4 = s4.max_q.unwrap();
            assert_eq!(mq3, 622, "{tag}: W3 max_q={mq3} != 622");
            assert_eq!(mq4, 622, "{tag}: W4 max_q={mq4} != 622");

            // Check static classical bit footprint of W3 + W4: must never touch 63997 (WholeCleanup) or >=64000!
            let mut max_walk_bit = 0u16;
            for &r in w3_rows.iter().chain(w4_rows.iter()) {
                let b_opt = match r[0] {
                    12 | 7 => Some(r[2]),
                    4 => Some(r[1]),
                    9 => Some(r[3]),
                    _ => None,
                };
                if let Some(b) = b_opt {
                    if b != NONE {
                        assert_ne!(b, post_pass::WHOLE_CLEANUP_SCRATCH, "{tag}: touched WHOLE_CLEANUP_SCRATCH 63997!");
                        assert!(b >= 62552 && b <= 63999, "{tag}: walk bit {b} outside 62552..=63999 (row={r:?})");
                        if b != 63999 && b > max_walk_bit { max_walk_bit = b; }
                    }
                }
            }

            // Live 64-shot coupled simulation at strict Q = 623 (Simulator::new(623, ...))!
            let mut sx = xof_seeded(format!("q623-walks-r34-{tag}").as_bytes());
            let mut sim = Simulator::new(623, 65536, &mut sx);
            pack_u256(&u1, &q0_256, &mut sim.qubits);
            pack_u256(&p237, &q256_493, &mut sim.qubits);
            let init_q = sim.qubits.clone();
            let mut st = SimExecState::new();

            // 1. Run W3 (forward k=0..=127 + t_final Hmr):
            sim_rows(&mut sim, &mut st, &w3_rows);
            // Verify W3 exit invariants: r[128..256] == 0, H[0] = q499 == 0, passengers 256..493 unchanged,
            // and Bezout identity r_1 == (-1)^sig * |v_1| * u1 (mod p) for all 64 EC shots!
            for q in 128..256 { assert_eq!(sim.qubits[q], 0, "{tag}: W3 exit dirty r_hi q{q}"); }
            assert_eq!(sim.qubits[H1_LANE_623 as usize], 0, "{tag}: W3 exit dirty H0 q499");
            for q in 256..493 { assert_eq!(sim.qubits[q], init_q[q], "{tag}: W3 mutated passenger q{q}"); }
            let r1_got = unpack_u256(&q0_128, &sim.qubits);
            let v1_got = unpack_u256(&V_LANES_E19_623, &sim.qubits);
            let sig_m = sim.qubits[SIG_LANE_623 as usize];
            for s in 0..64 {
                let prod = v1_got[s].mul_mod(u1[s], p);
                let signed_prod = if ((sig_m >> s) & 1) != 0 && !prod.is_zero() { p - prod } else { prod };
                assert_eq!(r1_got[s], signed_prod, "{tag}: W3 Bezout mismatch shot {s}");
            }

            // 2. Run W4 (t_final recovery + k=127..=0 inverse):
            sim_rows(&mut sim, &mut st, &w4_rows);
            assert_eq!(sim.phase, 0, "{tag}: nonzero phase {:#x} after W3->W4", sim.phase);
            for q in 0..623 {
                assert_eq!(sim.qubits[q], init_q[q], "{tag}: W3->W4 qubit mismatch at q{q}");
            }
            for b in 62550..=65534usize {
                assert_eq!(sim.bits[b], 0, "{tag}: W3->W4 dirty classical bit {b}");
            }
            eprintln!(
                "[M] Q623 WALKS R34 ({tag}) 64/64 COUPLED PASS | W1: ops={} hmr={} mq={} | W3: ops={} ccx={} hmr={} mq={} | W4: ops={} ccx={} hmr={} mq={} | 4W_tot: ops={} ccx={} hmr={} | max_priv_bit={} (excl 63999) | phase=0 bits=0",
                s1.ops, s1.hmr, s1.max_q.unwrap(), s3.ops, s3.ccx, s3.hmr, mq3, s4.ops, s4.ccx, s4.hmr, mq4,
                s1.ops + s3.ops + 2 * s4.ops, s1.ccx + s3.ccx + 2 * s4.ccx, s1.hmr + s3.hmr + 2 * s4.hmr, max_walk_bit
            );
        }
        walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
        eprintln!("VERIFY_WALKS_R34_Q623_BOTH_KF_PASS");
    }

    #[test]
    #[ignore]
    fn verify_walks_r34_opt_4seed_parity() {
        use crate::point_add::walkpair_k5::{
            Emit, OPT_OUTER_CTRL_LOAN, Row, WalkConfig,
            emit_w1_k5_e19_624, emit_w2_k5_e19_624_from_erased,
            emit_w3_k5_e19_624_from_erased, emit_w4_k5_e19_624_from_erased,
            sym128_body_params_624, sym128_k127_params_624,
        };
        fn xorshift(s: &mut u64) -> u64 { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; *s }
        const EXPECTED_SHA: &str = "40ef50b5871f1b0fb5f70640f895a7db0c5b796ca1868adccdab384b554956de";

        OPT_OUTER_CTRL_LOAN.store(true, std::sync::atomic::Ordering::Relaxed);
        let width = sym128_body_params_624().width;
        assert_eq!(width, 623);

        for k in [99usize, 103usize] {
            let mut cfg = WalkConfig::n256_q626_tail([24, 20, 20, 20, 20, 20], 123);
            cfg.k_fast_w1 = k;
            cfg.k_fast_w2 = k;
            let mut seeds = [0x5a795aa71b25_u64, 0x274b6ea42525, 0x87ca5d98c315, 0x7a5427e6f19e];
            let mut x = [[0u64; 4]; 624];
            for v in &mut x[..493] {
                *v = std::array::from_fn(|i| xorshift(&mut seeds[i]));
            }
            let start = x;
            let mut bits = vec![[0u64; 4]; 65536];
            let mut phase = [0u64; 4];
            let mut n = 0usize;
            let mut tot = [0u64; 3];
            let mut saved_p = [[0u64; 4]; 237];
            saved_p.copy_from_slice(&start[256..493]);
            for id in [3usize, 2, 1, 4] {
                let mut count = [0u64; 3];
                let mut max = 0usize;
                let mut sink = |r: Row| {
                    let [op, a, b, t] = r.map(usize::from);
                    count[0] += 1;
                    count[1] += u64::from(op == 13);
                    count[2] += u64::from(op == 12);
                    max = max.max(match op {
                        6 | 7 | 12 => a,
                        8 | 9 => a.max(b),
                        13 => a.max(b).max(t),
                        4 => 0,
                        _ => panic!("unexpected op {op}"),
                    });
                    if id == 1 || id == 4 { return; }
                    match op {
                        6 => for j in 0..4 { x[a][j] ^= !0; },
                        8 => for j in 0..4 { x[b][j] ^= x[a][j]; },
                        13 => for j in 0..4 { x[t][j] ^= x[a][j] & x[b][j]; },
                        12 => {
                            assert_eq!(bits[b], [0; 4]);
                            n += 1;
                            for j in 0..4 {
                                bits[b][j] = xorshift(&mut seeds[j]);
                                phase[j] ^= x[a][j] & bits[b][j];
                            }
                            x[a] = [0; 4];
                        }
                        4 => bits[a] = [0; 4],
                        7 => for j in 0..4 { phase[j] ^= x[a][j] & if b == 65535 { !0 } else { bits[b][j] }; },
                        9 => for j in 0..4 { phase[j] ^= x[a][j] & x[b][j] & if t == 65535 { !0 } else { bits[t][j] }; },
                        _ => panic!("unexpected op {op}"),
                    }
                };
                let mut e = Emit::streaming(&mut sink, width);
                match id {
                    1 => emit_w1_k5_e19_624(&mut e, cfg),
                    2 => emit_w2_k5_e19_624_from_erased(&mut e, cfg),
                    3 => emit_w3_k5_e19_624_from_erased(&mut e, cfg),
                    _ => emit_w4_k5_e19_624_from_erased(&mut e, cfg),
                }
                drop(e);
                eprintln!("[M] k{k} w{id} ops_ccx_hmr={count:?} max={max}");
                assert_eq!(max, 622);
                for j in 0..3 { tot[j] += count[j]; }
                assert_eq!(&x[256..493], &saved_p[..]);
                if id == 3 {
                    assert_eq!(x[499], [0; 4]);
                    let p = sym128_k127_params_624();
                    let mut buf = Vec::with_capacity(385 * 32);
                    for &q in p.r_lanes.iter().chain(p.v_lanes.iter()).chain([&p.sig_lane]) {
                        for v in x[q as usize] {
                            buf.extend_from_slice(&v.to_le_bytes());
                        }
                    }
                    // Self-contained FIPS 180-4 SHA-256 (0 external deps, 0 disk I/O):
                    const K: [u32; 64] = [
                        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
                        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
                        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
                        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
                        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
                        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
                        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
                        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2,
                    ];
                    let mut st: [u32; 8] = [
                        0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19,
                    ];
                    let bit_len = (buf.len() as u64) * 8;
                    buf.push(0x80);
                    while buf.len() % 64 != 56 { buf.push(0); }
                    buf.extend_from_slice(&bit_len.to_be_bytes());
                    for chunk in buf.chunks_exact(64) {
                        let mut w = [0u32; 64];
                        for i in 0..16 { w[i] = u32::from_be_bytes(chunk[4*i..4*i+4].try_into().unwrap()); }
                        for i in 16..64 {
                            let s0 = w[i-15].rotate_right(7) ^ w[i-15].rotate_right(18) ^ (w[i-15] >> 3);
                            let s1 = w[i-2].rotate_right(17) ^ w[i-2].rotate_right(19) ^ (w[i-2] >> 10);
                            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
                        }
                        let [mut a, mut b, mut c, mut d, mut e0, mut f, mut g0, mut h0] = st;
                        for i in 0..64 {
                            let s1 = e0.rotate_right(6) ^ e0.rotate_right(11) ^ e0.rotate_right(25);
                            let ch = (e0 & f) ^ ((!e0) & g0);
                            let t1 = h0.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
                            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
                            let maj = (a & b) ^ (a & c) ^ (b & c);
                            let t2 = s0.wrapping_add(maj);
                            h0 = g0; g0 = f; f = e0; e0 = d.wrapping_add(t1);
                            d = c; c = b; b = a; a = t1.wrapping_add(t2);
                        }
                        for (s_i, v_i) in st.iter_mut().zip([a, b, c, d, e0, f, g0, h0]) { *s_i = s_i.wrapping_add(v_i); }
                    }
                    let got: String = st.iter().map(|v| format!("{v:08x}")).collect();
                    eprintln!("[M] k{k} fwd623 4x64 sha256={got}");
                    assert_eq!(got, EXPECTED_SHA, "4x64 logical parity mismatch at k={k}!");
                    // Randomize ALL 237 passengers between W3 and W2 (exact real-circuit y1->lam->m transition!)
                    for idx in 0..237 {
                        let v = std::array::from_fn(|i| xorshift(&mut seeds[i]));
                        x[256 + idx] = v;
                        saved_p[idx] = v;
                    }
                }
                if id == 2 {
                    for j in 0..4 {
                        let bad_r = x[..256].iter().zip(&start[..256]).fold(0u64, |z, (a, b)| z | (a[j] ^ b[j]));
                        let bad_p = x[256..493].iter().zip(&saved_p).fold(0u64, |z, (a, b)| z | (a[j] ^ b[j]));
                        let bad_hi = x[493..623].iter().fold(0u64, |z, a| z | a[j]);
                        let bad = bad_r | bad_p | bad_hi;
                        eprintln!("[M] k{k} seed{j} n={n} phase={:x} bad={bad:x} (rand_237_p)", phase[j]);
                        assert_eq!((n, phase[j], bad), (644, 0, 0));
                    }
                    assert!(bits.iter().all(|&q| q == [0; 4]));
                }
            }
            assert_eq!(tot[2], 1307);
            eprintln!("[M] k{k} TOTAL ops_ccx_hmr={tot:?} PARITY_4X64_IDENTICAL");
        }
        eprintln!("VERIFY_WALKS_R34_OPT_4SEED_PARITY_PASS");
    }

    #[test]
    #[ignore]
    fn verify_whole_circuit_623_3sim_test() {
        std::thread::Builder::new()
            .name("q623-3sim-main".into())
            .stack_size(32 << 20)
            .spawn(|| {
                let mut walks = Prod623WalksSlots::default_prod();
                let mut scans = Prod623ScansSlots;
                let mut big4 = Prod623Big4Slots;
                verify_whole_circuit_623_3sim_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT);
            })
            .expect("spawn q623-3sim-main")
            .join()
            .expect("q623-3sim-main panicked");
    }

    fn run_big_stack<F: FnOnce() + Send + 'static>(name: &str, f: F) {
        std::thread::Builder::new()
            .name(name.into())
            .stack_size(32 << 20)
            .spawn(f)
            .expect("spawn q623 mbu main")
            .join()
            .expect("q623 mbu main panicked");
    }

    fn count_623(tag: &'static str, mbu: Q623ScanMbu, pp: Q623PostCfg) {
        run_big_stack("q623-mbu-count", move || {
            let mut walks = Prod623WalksSlots::default_prod();
            let mut scans = Mbu623ScansSlots { mbu };
            let mut big4 = Prod623Big4Slots;
            eprintln!("[M] Q623_PARETO_POINT tag={tag} mbu={mbu:?}");
            let _ = build_623_streaming_pp(&mut walks, &mut scans, &mut big4, pp, false);
            eprintln!("[M] Q623_PARETO_DONE tag={tag}");
        });
    }

    fn sim3_623(mbu: Q623ScanMbu, pp: Q623PostCfg) {
        run_big_stack("q623-mbu-3sim", move || {
            let mut walks = Prod623WalksSlots::default_prod();
            let mut scans = Mbu623ScansSlots { mbu };
            let mut big4 = Prod623Big4Slots;
            eprintln!("[M] Q623_3SIM_POINT mbu={mbu:?} pp={pp:?}");
            verify_whole_circuit_623_3sim_pp(&mut walks, &mut scans, &mut big4, pp);
        });
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p0_pure() {
        count_623("p0_pure", Q623ScanMbu::PURE_NCT, Q623PostCfg::PURE_NCT);
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p1_max() {
        count_623("p1_max", Q623ScanMbu::MAX, Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p2_max_e5off() {
        count_623("p2_max_e5off", Q623ScanMbu::max_with_e5_slices(0), Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p4_rc3_big_sbp() {
        count_623("p4_rc3_big_sbp", Q623ScanMbu::RC3_BIG_SBP, Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p5_walks_only() {
        count_623("p5_walks_only", Q623ScanMbu::WALKS_ONLY, Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p8_rc3_purepost() {
        count_623("p8_rc3_purepost", Q623ScanMbu::rc3_knapsack(Q623ScanMbu::RC3_E5_SLICES), Q623PostCfg::PURE_NCT);
    }

    #[test]
    #[ignore]
    fn q623_mbu_3sim_p8_rc3_purepost() {
        sim3_623(Q623ScanMbu::rc3_knapsack(Q623ScanMbu::RC3_E5_SLICES), Q623PostCfg::PURE_NCT);
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p7_rc3_final() {
        count_623("p7_rc3_final", Q623ScanMbu::rc3_knapsack(Q623ScanMbu::RC3_E5_SLICES), Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p6_rc3_knapsack() {
        count_623("p6_rc3_knapsack", Q623ScanMbu::rc3_knapsack(Q623ScanMbu::RC3_E5_SLICES), Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_3sim_p6_rc3_knapsack() {
        sim3_623(Q623ScanMbu::rc3_knapsack(Q623ScanMbu::RC3_E5_SLICES), Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_3sim_p4_rc3_big_sbp() {
        sim3_623(Q623ScanMbu::RC3_BIG_SBP, Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_count_p3_postonly() {
        count_623("p3_postonly", Q623ScanMbu::PURE_NCT, Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_mbu_3sim_p1_max() {
        sim3_623(Q623ScanMbu::MAX, Q623PostCfg::MBU);
    }

    #[test]
    #[ignore]
    fn q623_scan_ip_linear_3sim_harness() {
        run_big_stack("q623-scan-ip-linear-3sim", move || {
            let mut walks = Prod623WalksSlots::default_prod();
            let mut scans = LinearIp623ScansSlots {
                inner: Mbu623ScansSlots { mbu: Q623ScanMbu::rc3_knapsack(Q623ScanMbu::RC3_E5_SLICES) },
            };
            let mut big4 = Prod623Big4Slots;
            eprintln!("[M] Q623_HARNESS_SCAN_IP_LINEAR_3SIM_START");
            verify_whole_circuit_623_3sim_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT);
            eprintln!("[M] Q623_HARNESS_SCAN_IP_LINEAR_3SIM_DONE");
        });
    }
}

/// Env-driven pricing harness: counts the full `Q = 623` Route-3 pipeline
/// (no disk write, no sim) for one MBU plan + post-pass config taken from `M5_*` env vars.
#[cfg(test)]
mod m5_pricing {
    use super::*;
    use cuts_walkscans_e19::WsExchangeCfg;

    struct M5Scans { mbu: Q623ScanMbu, sb: (bool, bool) }
    impl Scans623Slots for M5Scans {
        fn emit_scan_b_623(&mut self, out: &mut dyn FnMut(Row)) {
            cuts_walkscans_e19::emit_b_623_sym128_ex(out, std::env::var("M5_SB_L").ok().and_then(|v| v.parse().ok()).unwrap_or(512), 32, 41, 46, self.sb.0, self.sb.1);
        }
        fn emit_e1_623(&mut self, out: &mut dyn FnMut(Row)) {
            let m = self.mbu.e1;
            bigscan_e1_fp17_626::emit_e1_scan_d_623_ex(out, true, 42, 56, 12, 43, 35, m.0, m.1, m.2, m.3);
        }
        fn emit_f18_623(&mut self, out: &mut dyn FnMut(Row)) {
            let m = self.mbu.f18;
            bigscan_f18_626::emit_f18_623_ex(out, 41, 59, 13, 32, 42, 34, m.0, m.1, m.2, m.3);
        }
        fn emit_scan_i_623(&mut self, out: &mut dyn FnMut(Row)) {
            cuts_walkscans_e19::emit_i_623_ex(out, 39, 58, 44, 33, self.mbu.si);
        }
        fn emit_scan_bp_623(&mut self, out: &mut dyn FnMut(Row)) {
            cuts_walkscans_e19::emit_bp_623_sym128_ex(out, 40, 62, 44, 33, self.mbu.sbp);
        }
        fn emit_e5_623(&mut self, out: &mut dyn FnMut(Row)) {
            let m = self.mbu.e5;
            bigscan_e5_626::emit_e5_scan_dp_623_ex(out, 41, 32, 42, 34, m.0, m.1, m.2, m.3);
        }
        fn emit_fp17_623(&mut self, out: &mut dyn FnMut(Row)) {
            let m = self.mbu.fp17;
            bigscan_e1_fp17_626::emit_fp17_623_ex(out, true, 42, 56, 12, 43, 35, m.0, m.1, m.2, m.3);
        }
        fn emit_scan_ip_623(&mut self, out: &mut dyn FnMut(Row)) {
            cuts_walkscans_e19::emit_ip_623_ex_mb(out, 41, 41, 64, 34, self.mbu.sip);
        }
    }

    fn nums(k: &str, n: usize) -> Option<Vec<usize>> {
        let v: Vec<usize> = std::env::var(k).ok()?.split(',').map(|t| t.trim().parse().expect(k)).collect();
        assert_eq!(v.len(), n, "{k} needs {n} fields");
        Some(v)
    }
    fn ws(k: &str, d: WsExchangeCfg) -> WsExchangeCfg {
        match std::env::var(k).ok().as_deref() {
            None => d,
            Some("pure") => WsExchangeCfg::PURE_NCT,
            Some("max") => WsExchangeCfg { mcx_mbu_cap: 64, mcx_mbu_slices: 8192, add_gidney_levels: 64, add_mbu_slices: 8192 },
            Some(_) => { let v = nums(k, 4).unwrap(); WsExchangeCfg { mcx_mbu_cap: v[0], mcx_mbu_slices: v[1], add_gidney_levels: v[2], add_mbu_slices: v[3] } }
        }
    }
    fn big(k: &str, d: (usize, usize, usize, usize)) -> (usize, usize, usize, usize) {
        match nums(k, 4) { None => d, Some(v) => (v[0], v[1], v[2], v[3]) }
    }

    /// `M5_SI|M5_SBP|M5_SIP` = pure|max|a,b,c,d ; `M5_E1|M5_FP17|M5_F18|M5_E5` = a,b,c,d ;
    /// `M5_SB` = bit0,yc4 (0/1) ; `M5_POST` = row_a_cap,loan_cap,whole_cap,peep,join (u64,u64,u64,0/1,0/1).
    /// Defaults = shipped `Q623-RC3a` (`rc3_knapsack(7424)` + `PURE_NCT` post).
    #[test]
    #[ignore]
    fn m5_count_env() {
        let base = Q623ScanMbu::rc3_knapsack(Q623ScanMbu::RC3_E5_SLICES);
        let mbu = Q623ScanMbu {
            si: ws("M5_SI", base.si),
            sbp: ws("M5_SBP", base.sbp),
            sip: ws("M5_SIP", base.sip),
            e1: big("M5_E1", base.e1),
            fp17: big("M5_FP17", base.fp17),
            f18: big("M5_F18", base.f18),
            e5: big("M5_E5", base.e5),
        };
        let sb = match nums("M5_SB", 2) { None => (false, false), Some(v) => (v[0] != 0, v[1] != 0) };
        let pp = match std::env::var("M5_POST").ok() {
            None => Q623PostCfg::PURE_NCT,
            Some(s) => {
                let v: Vec<u64> = s.split(',').map(|t| if t.trim() == "max" { u64::MAX } else { t.trim().parse().expect("M5_POST") }).collect();
                assert_eq!(v.len(), 5);
                Q623PostCfg { name: "m5_env", row_a_cap: v[0], row_a_loan_cap: v[1], whole_cln_cap: v[2], peep_expand: v[3] != 0, join_merge: v[4] != 0 }
            }
        };
        let tag = std::env::var("M5_TAG").unwrap_or_else(|_| "untagged".into());
        eprintln!("[M] M5_POINT tag={tag} mbu={mbu:?} sb={sb:?} pp={pp:?}");
        std::thread::Builder::new()
            .name("m5-count".into())
            .stack_size(64 << 20)
            .spawn(move || {
                let mut walks = Prod623WalksSlots::default_prod();
                let mut scans = M5Scans { mbu, sb };
                let mut big4 = Prod623Big4Slots;
                let _ = build_623_streaming_pp(&mut walks, &mut scans, &mut big4, pp, false);
                eprintln!("[M] M5_DONE tag={tag}");
            })
            .expect("spawn")
            .join()
            .expect("m5-count panicked");
    }
}

// ===========================================================================
// Route-D2 pricing: standalone Big-Scan emission / 64-shot cert at `Q = 623`
// width with `e_big` in {18, 19, 20} (via `M6_E_BIG`), pure NCT or shipped MBU.
// Scratch tree only; never ships.
// ===========================================================================
#[cfg(test)]
mod m6_asym {
    use super::*;
    use crate::point_add::{bigscan_e1_fp17_626 as e1m, bigscan_e5_626 as e5m, bigscan_f18_626 as f18m, cuts, post_pass, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn secp256k1_p() -> U256 {
        U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
    }
    fn mod_add(a: U256, b: U256, p: U256) -> U256 { a.add_mod(b, p) }
    fn mod_sub(a: U256, b: U256, p: U256) -> U256 { a.add_mod(p - b, p) }
    fn mod_mul(a: U256, b: U256, p: U256) -> U256 { a.mul_mod(b, p) }
    fn mod_inv(a: U256, p: U256) -> U256 {
        let mut r = U256::from(1);
        let mut base = a;
        let mut e = p - U256::from(2);
        while !e.is_zero() {
            if e.bit(0) { r = r.mul_mod(base, p); }
            base = base.mul_mod(base, p);
            e >>= 1;
        }
        r
    }
    fn half_gcd_128(x: U256, p: U256) -> (U256, U256, bool) { half_gcd_lim(x, p, 128) }
    fn half_gcd_lim(x: U256, p: U256, lim_bits: usize) -> (U256, U256, bool) {
        let lim = U256::from(1) << lim_bits;
        let (mut r0, mut r1) = (p, x % p);
        let (mut t0, mut t0n) = (U256::ZERO, false);
        let (mut t1, mut t1n) = (U256::from(1), false);
        while r1 >= lim {
            let q = r0 / r1;
            let r2 = r0 - q * r1;
            let (nt, ntn) = if t0n == t1n {
                let qt = q * t1;
                if t0 >= qt { (t0 - qt, t0n) } else { (qt - t0, !t0n) }
            } else {
                (t0 + q * t1, t0n)
            };
            r0 = r1; r1 = r2;
            t0 = t1; t0n = t1n;
            t1 = nt; t1n = ntn;
        }
        (r1, t1, t1n)
    }
    fn xof_seeded(tag: &[u8]) -> sha3::Shake256Reader {
        let mut h = Shake256::default();
        h.update(tag);
        h.finalize_xof()
    }
    fn sim_rows<R: XofReader>(s: &mut Simulator<'_, R>, st: &mut SimExecState, rows: &[Row]) {
        let mut buf = Vec::with_capacity(65_536);
        for chunk in rows.chunks(65_536) {
            buf.clear();
            for &r in chunk { buf.push(row_to_op(r)); }
            s.apply_chunk(st, buf.iter());
        }
    }
    fn pack_u256(vals: &[U256; 64], lanes: &[u16], dst: &mut [u64]) {
        for (bi, &q) in lanes.iter().enumerate() {
            let mut w = 0u64;
            for s in 0..64 { if vals[s].bit(bi) { w |= 1u64 << s; } }
            dst[q as usize] = w;
        }
    }
    fn unpack_u256(lanes: &[u16], src: &[u64]) -> [U256; 64] {
        let mut out = [U256::ZERO; 64];
        for s in 0..64 {
            let mut v = U256::ZERO;
            for (bi, &q) in lanes.iter().enumerate() {
                if (src[q as usize] >> s) & 1 != 0 { v.set_bit(bi, true); }
            }
            out[s] = v;
        }
        out
    }
    fn env(k: &str, d: &str) -> String { std::env::var(k).unwrap_or_else(|_| d.to_string()) }
    fn envn(k: &str, d: usize) -> usize { std::env::var(k).ok().and_then(|v| v.trim().parse().ok()).unwrap_or(d) }

    /// (ops, ccx, ccz, hmr, max_q, max_bit)
    fn stats(rows: &[Row]) -> (usize, usize, usize, usize, u16, u16) {
        let (mut ccx, mut ccz, mut hmr, mut mq, mut mb) = (0usize, 0usize, 0usize, 0u16, 0u16);
        for &r in rows {
            match r[0] { 13 => ccx += 1, 14 => ccz += 1, 12 => hmr += 1, _ => {} }
            if let Some(q) = cuts::row_max_qubit(r) { if q > mq { mq = q; } }
            if let Some(b) = post_pass::row_max_bit(r) { if b > mb { mb = b; } }
        }
        (rows.len(), ccx, ccz, hmr, mq, mb)
    }

    struct Inputs {
        a_s: [U256; 64],
        ds: [U256; 64],
        q0: [U256; 64],
        y: [U256; 64],
        p_full: [U256; 64],
        sig: [bool; 64],
    }

    fn gen_inputs(scan: &str) -> Inputs {
        let p = secp256k1_p();
        let curve = WeierstrassEllipticCurve {
            modulus: p,
            a: U256::ZERO,
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let seed = std::env::var("M6_SEED").unwrap_or_default();
        let mut xof = xof_seeded(format!("q623-m6-asym-bigscans-64-v1{seed}").as_bytes());
        let (mut xs, mut ys, mut a_s, mut ds, mut rxs, mut rys) = ([U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64]);
        let mut n = 0usize;
        while n < 64 {
            let (mut b1, mut b2) = ([0u8; 32], [0u8; 32]);
            xof.read(&mut b1); xof.read(&mut b2);
            let k1 = U256::from_le_bytes(b1) % curve.order;
            let k2 = U256::from_le_bytes(b2) % curve.order;
            if k1.is_zero() || k2.is_zero() { continue; }
            let p1 = curve.mul(curve.gx, curve.gy, k1);
            let p2 = curve.mul(curve.gx, curve.gy, k2);
            if p1.0 == p2.0 { continue; }
            let p3 = curve.add(p1.0, p1.1, p2.0, p2.1);
            xs[n] = p1.0; ys[n] = p1.1; a_s[n] = p2.0; ds[n] = p2.1; rxs[n] = p3.0; rys[n] = p3.1;
            n += 1;
        }
        let (mut q0, mut y, mut p_full, mut sig) = ([U256::ZERO; 64], [U256::ZERO; 64], [U256::ZERO; 64], [false; 64]);
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], ds[s], p);
            let lam = mod_mul(w, mod_inv(u1, p), p);
            let z_diff = mod_sub(rxs[s], a_s[s], p);
            let m_val = mod_add(rys[s], ds[s], p);
            let lim_bits = if e1m::m6b_rw() == 128 { 128 } else { 129 };
            let (r1, v1, s1) = half_gcd_lim(u1, p, lim_bits);
            let v1_signed = if s1 { mod_sub(U256::ZERO, v1, p) } else { v1 };
            let y_e1 = mod_mul(v1_signed, w, p);
            let (r3, v3, s3) = half_gcd_lim(z_diff, p, lim_bits);
            let y10 = mod_mul(lam, r3, p);
            match scan {
                // E1ScanD: r_full slot = |v_1|, y = v_1 * w, erased quantity = r_1
                "e1" => { q0[s] = v1; y[s] = y_e1; p_full[s] = r1; sig[s] = s1; }
                // Fp17: r_full slot = |v_3|, y = m, erased quantity = r_3
                "fp17" => { q0[s] = v3; y[s] = m_val; p_full[s] = r3; sig[s] = s3; }
                // F18: r_full slot = r_1, y = lam, erased quantity = |v_1|
                "f18" => { q0[s] = r1; y[s] = lam; p_full[s] = v1; sig[s] = s1; }
                // E5ScanDp: r_full slot = r_3, y = y_10 = lam * r_3, erased quantity = |v_3|
                "e5" => { q0[s] = r3; y[s] = y10; p_full[s] = v3; sig[s] = s3; }
                _ => panic!("M6_SCAN"),
            }
        }
        Inputs { a_s, ds, q0, y, p_full, sig }
    }

    fn post_tail_623(rows: &[Row], width: usize) -> Vec<Row> {
        post_pass::set_pp_ops_clean(true);
        let mut out = Vec::new();
        let mut tail_sink = post_pass::TailSchnSwpSink::new_default(|sl: &[Row]| { out.extend_from_slice(sl); });
        let mut cur = Vec::with_capacity(16_000_000);
        let mut depth = 0i32;
        for &r in rows {
            if r[0] == 15 { depth += 1; } else if r[0] == 16 { depth -= 1; }
            cur.push(r);
            if cur.len() >= 16_000_000 && depth == 0 {
                let c = post_pass::run_chunk_width(std::mem::take(&mut cur), post_pass::RECIPE, width);
                tail_sink.push_slice(&c);
            }
        }
        if !cur.is_empty() {
            let c = post_pass::run_chunk_width(cur, post_pass::RECIPE, width);
            tail_sink.push_slice(&c);
        }
        let _ = tail_sink.finish();
        post_pass::set_pp_ops_clean(false);
        out
    }

    /// Returns (val_bad, anc_dirty_lanes, ph_err_shots, cl_dirty_bits).
    fn run_sim(tag: &str, rows: &[Row], inp: &Inputs, e_big: usize, erase_bits: &[u16], poison: &str) -> (usize, usize, usize, usize) {
        let r_w = e1m::m6b_rw();
        let lower: u16 = if r_w == 128 { 256 } else { (r_w + e_big + 109) as u16 };
        let n_lo = if r_w == 128 { 128 - e_big } else { 621 - lower as usize - 256 };
        let width = if r_w == 128 { envn("M6_WIDTH", 623) } else { 622 };
        let sig_lane: usize = if width <= 623 { 621 } else { 622 };
        let extra: Vec<usize> = if r_w != 128 { vec![] } else { match width { 623 => vec![622], 624 => vec![623], _ => vec![623, 624, 625] } };
        let rb = r_w as u16;
        let q0_128: Vec<u16> = (0..rb).collect();
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (lower..lower + 256).collect();
        let p_lo: Vec<u16> = (lower + 256..lower + 256 + n_lo as u16).collect();
        let mut sxof = xof_seeded(format!("m6-sim-{tag}").as_bytes());
        let mut sim = Simulator::new(width, 65536, &mut sxof);
        pack_u256(&inp.a_s, &q0_256, &mut sim.bits);
        pack_u256(&inp.ds, &(256..512).collect::<Vec<u16>>(), &mut sim.bits);
        for s in 0..64 { assert!(inp.q0[s] < (U256::from(1) << r_w), "q0 shot {s} exceeds r_full width {r_w}"); assert!(inp.p_full[s] < (U256::from(1) << (n_lo + e_big)), "p_full shot {s} exceeds {} bits", n_lo + e_big); }
        pack_u256(&inp.q0, &q0_128, &mut sim.qubits);
        pack_u256(&inp.y, &q256_512, &mut sim.qubits);
        pack_u256(&inp.p_full, &p_lo, &mut sim.qubits);
        let mut sm = 0u64;
        for s in 0..64 { if inp.sig[s] { sm |= 1u64 << s; } }
        sim.qubits[sig_lane] = sm;
        let mut hmr_prep = Vec::new();
        for (j, &b) in erase_bits.iter().enumerate() {
            let mut m = 0u64;
            for s in 0..64 { if inp.p_full[s].bit(n_lo + j) { m |= 1u64 << s; } }
            sim.qubits[rb as usize + j] = m;
            hmr_prep.push([12, rb + j as u16, b, NONE]);
        }
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &hmr_prep);
        let mut rows_v: Vec<Row>;
        let rows_run: &[Row] = match poison {
            "value" => { sim_rows(&mut sim, &mut st, &[[6, rb, NONE, NONE]]); rows }
            "phase" => {
                rows_v = rows.to_vec();
                let idx = rows_v.iter().rposition(|r| r[0] == 7 && r[2] == erase_bits[0]).expect("Z_c repay row on erase bit 0");
                rows_v.remove(idx);
                &rows_v
            }
            _ => rows,
        };
        sim_rows(&mut sim, &mut st, rows_run);
        let mut p_lanes = p_lo.clone();
        p_lanes.extend(rb..rb + e_big as u16);
        let gp = unpack_u256(&p_lanes, &sim.qubits);
        let gq = unpack_u256(&q0_128, &sim.qubits);
        let gy = unpack_u256(&q256_512, &sim.qubits);
        let mut val_bad = 0usize;
        let (mut b_plo, mut b_hi, mut b_q, mut b_y, mut b_sig) = (0usize, 0usize, 0usize, 0usize, 0usize);
        let gplo = unpack_u256(&p_lo, &sim.qubits);
        let hi_lanes: Vec<u16> = (rb..rb + e_big as u16).collect();
        let ghi = unpack_u256(&hi_lanes, &sim.qubits);
        for s in 0..64 {
            if gp[s] != inp.p_full[s] || gq[s] != inp.q0[s] || gy[s] != inp.y[s] || ((sim.qubits[sig_lane] >> s) & 1 != 0) != inp.sig[s] { val_bad += 1; }
            if gplo[s] != inp.p_full[s] & ((U256::from(1) << n_lo) - U256::from(1)) { b_plo += 1; }
            if ghi[s] != inp.p_full[s] >> n_lo { b_hi += 1; }
            if gq[s] != inp.q0[s] { b_q += 1; }
            if gy[s] != inp.y[s] { b_y += 1; }
            if ((sim.qubits[sig_lane] >> s) & 1 != 0) != inp.sig[s] { b_sig += 1; }
        }
        let dirty: Vec<usize> = (rb as usize + e_big..lower as usize).chain(extra.iter().copied()).filter(|&q| sim.qubits[q] != 0).collect();
        eprintln!("[M] M6 SIM {tag} breakdown: bad p_lo={b_plo} hi(128..128+e)={b_hi} q0={b_q} y={b_y} sig={b_sig} | shot0 hi got={:#x} exp={:#x} | dirty lanes ({}): {:?}", ghi[0], inp.p_full[0] >> n_lo, dirty.len(), &dirty[..dirty.len().min(40)]);
        let anc_dirty = dirty.len();
        let ph_err = sim.phase.count_ones() as usize;
        let mut cl_dirty = 0usize;
        for b in 512..65536 { if sim.bits[b] != 0 { cl_dirty += 1; } }
        eprintln!("[M] M6 SIM {tag} poison={poison} val_bad={val_bad}/64 anc_dirty={anc_dirty} ph_err={ph_err}/64 cl_dirty={cl_dirty} phase={:#x}", sim.phase);
        (val_bad, anc_dirty, ph_err, cl_dirty)
    }

    #[test]
    #[ignore]
    fn m6_bigscan() {
        let child = std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            let scan = env("M6_SCAN", "e1");
            let e_big = e1m::m6_e_big(19);
            let mbu = env("M6_MBU", "0") == "1";
            let cl0 = env("M6_CL0", "0") == "1";
            let do_sim = env("M6_SIM", "0") == "1";
            let do_post = env("M6_POST", "0") == "1";
            let poison = env("M6_POISON", "none");
            let tag = env("M6_TAG", "m6");
            let n_lo = 128 - e_big;
            let r_w = e1m::m6b_rw();
            let width = if r_w == 128 { envn("M6_WIDTH", 623) } else { 623 };
            assert!(width == 623 || width == 624 || width == 626);
            if r_w != 128 { eprintln!("[M] M6B ASYM r_w={r_w} e={e_big} width=622 n_lo={} lower={}", 621 - (r_w + e_big + 109) - 256, r_w + e_big + 109); }
            let sl = envn("M6_SLICES", 16384);
            let sl5 = envn("M6_SLICES", 7424);
            let big = if mbu { (24usize, sl, 26usize, sl) } else { (0, 0, 0, 0) };
            let e5t = if mbu { (24usize, sl5, 26usize, sl5) } else { (0, 0, 0, 0) };
            let erase_bits: Vec<u16> = match scan.as_str() {
                "e1" => e1m::m6_erase_bits_e1(false, e_big),
                "fp17" => e1m::m6_erase_bits_e1(true, e_big),
                "f18" => f18m::m6_erase_bits_f18(e_big),
                "e5" => e5m::m6_erase_bits_e5(e_big),
                _ => panic!("M6_SCAN"),
            };
            eprintln!("[M] M6_POINT tag={tag} width={width} scan={scan} e_big={e_big} n_lo={n_lo} mbu={mbu} slices={sl}/{sl5} cl0={cl0} sim={do_sim} post={do_post} poison={poison} erase_bits={erase_bits:?}");
            let mut rows: Vec<Row> = Vec::with_capacity(1 << 28);
            {
                let mut out = |r: Row| rows.push(r);
                match (scan.as_str(), width) {
                    ("e1", 623) => e1m::emit_e1_scan_d_623_ex(&mut out, cl0, envn("M6_E1_Y", 42), envn("M6_E1_V", 56), envn("M6_E1_G", 12), envn("M6_E1_B", 43), envn("M6_E1_T", 35), big.0, big.1, big.2, big.3),
                    ("e1", _) => e1m::emit_e1_scan_d_624_ex(&mut out, cl0, 42, 56, 12, 43, 35, big.0, big.1, big.2, big.3),
                    ("fp17", 623) => e1m::emit_fp17_623_ex(&mut out, cl0, envn("M6_E1_Y", 42), envn("M6_E1_V", 56), envn("M6_E1_G", 12), envn("M6_E1_B", 43), envn("M6_E1_T", 35), big.0, big.1, big.2, big.3),
                    ("fp17", _) => e1m::emit_fp17_624_ex(&mut out, cl0, 42, 56, 12, 43, 35, big.0, big.1, big.2, big.3),
                    ("f18", 623) => f18m::emit_f18_623_ex(&mut out, envn("M6_F18_Y", 41), envn("M6_F18_V", 59), envn("M6_F18_G", 13), envn("M6_F18_M", 32), envn("M6_F18_B", 42), envn("M6_F18_T", 34), big.0, big.1, big.2, big.3),
                    ("f18", 626) => f18m::emit_f18_626_ex(&mut out, envn("M6_F18_Y", 41), envn("M6_F18_V", 59), envn("M6_F18_G", 13), envn("M6_F18_M", 32), envn("M6_F18_B", 42), envn("M6_F18_T", 34), big.0, big.1, big.2, big.3),
                    ("f18", _) => f18m::emit_f18_624_ex(&mut out, envn("M6_F18_Y", 41), envn("M6_F18_V", 59), envn("M6_F18_G", 13), envn("M6_F18_M", 32), envn("M6_F18_B", 42), envn("M6_F18_T", 34), big.0, big.1, big.2, big.3),
                    ("e5", 623) => e5m::emit_e5_scan_dp_623_cfg(&mut out, envn("M6_E5_Y", 41), envn("M6_E5_V", 63), 32, 42, 34, e5t.0, e5t.1, e5t.2, e5t.3),
                    ("e5", _) => e5m::emit_e5_scan_dp_624_ex(&mut out, envn("M6_E5_Y", 41), 32, 42, 34, e5t.0, e5t.1, e5t.2, e5t.3),
                    _ => unreachable!(),
                }
            }
            let (o, cx, cz, h, mq, mb) = stats(&rows);
            eprintln!("[M] M6 RAW  tag={tag} scan={scan} e={e_big} mbu={mbu} cl0={cl0} ops={o} ccx={cx} ccz={cz} T={} hmr={h} max_q={mq} max_bit={mb}", cx + cz);
            assert!(mq as usize <= (if r_w == 128 { width } else { 622 }) - 1, "max_q {mq} > width-1");
            let inp = if do_sim { Some(gen_inputs(&scan)) } else { None };
            if let Some(inp) = &inp {
                run_sim(&format!("{tag}-RAW"), &rows, inp, e_big, &erase_bits, &poison);
            }
            if do_post {
                let post = post_tail_623(&rows, width);
                drop(rows);
                let (o, cx, cz, h, mq, mb) = stats(&post);
                eprintln!("[M] M6 POST tag={tag} scan={scan} e={e_big} mbu={mbu} cl0={cl0} ops={o} ccx={cx} ccz={cz} T={} hmr={h} max_q={mq} max_bit={mb}", cx + cz);
                if let Some(inp) = &inp {
                    run_sim(&format!("{tag}-POST"), &post, inp, e_big, &erase_bits, &poison);
                }
            }
            eprintln!("[M] M6_DONE tag={tag}");
        }).unwrap();
        child.join().unwrap();
    }
}
