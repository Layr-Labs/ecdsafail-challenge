//! Whole-circuit `Q = 624` (`max_q <= 623`, `Sym-(128, 128)`, `e_walk = 19`, `e_big = 18/18/18/18`,
//! `C = n + 1 = 129` on all 4 Big-4 cores, `H = 2` on `W1..W4`) integration, seam glue, canonical
//! `< 624` wire layouts, streaming builder, and live 3-Simulator whole-circuit certification harness.
//!
//! Shared `Q = 624` physical wire map (`max_q = 623` exact):
//! - Walk interface: `r = 0..256`, `p = 256..493`, `H = [499, 500]`, `V[127] = 501`,
//!   `sigma = 502`, `V[0..127] = 493..499 ++ 503..624`.
//! - Paired `W2` & `Mid` `toggle_carry16_977` on `q532` dropped so `Scan I` reclaims `q532` (`512..624`).
//! - Big-4 canonical layout (`C = 129`): `r = 0..128`, `y = 256..512`, `pass = 512..623` (`sig = 622`),
//!   `clean = 128..256 ++ [623]`.

#![allow(dead_code)]

use super::algebra;
use super::bigscan_e1_fp17_626;
use super::bigscan_e5_626;
use super::bigscan_f18_626;
use super::cuts::{self, PieceId};
use super::cuts_625_wire::emit_mid_u1_to_zdiff_625;
use super::cuts_626_wire::{
    prepare_patch15_626, E1_ERASE_BITS_626, E5_ERASE_BITS_626, F18_ERASE_BITS_626,
    FP17_ERASE_BITS_626,
};
use super::cuts_628_wire::{
    decode_patch0_and_patch15_626, transform_patch0_628, AlgebraSink, PieceStreamMetric,
    StreamCircuitReport,
};
use super::cuts_big4_wire::{
    Big4SliceReceipt, MappedCoreLayout, WireMode, BIT0_ITEM10, BIT0_ITEM12, BIT0_ITEM2, BIT0_ITEM4,
    Q626_BIG4_SIGMA,
};
use super::cuts_walkscans_e19;
use super::div_p0b_628;
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::walkpair_k5::{
    self, emit_w1_k5_e19_624, emit_w2_k5_e19_624_from_erased, emit_w3_k5_e19_624_from_erased,
    emit_w4_k5_e19_624_from_erased, SIG_LANE_624, V_LANES_E19_624, W2_ENTRY_HMR_E19_626,
    W3_ENTRY_HMR_E19_626, W4_ENTRY_HMR_E19_626,
};
use super::ymask;
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_624: usize = 624;
/// Hard inclusive grader cap is 4,000,000,000; working target cap leaves headroom for tail/safety.
pub const HARD_OP_CAP_624: u64 = 3_999_500_000;
pub const Q624_BIG4_SIGMA: u16 = Q626_BIG4_SIGMA; // q622
pub const BITS_YMASK_624: u16 = 259;
pub const BITS_DIV_624: u16 = 132;

/// Canonical `Q = 624` (`C = n + 1 = 129`, `max_q <= 623`) Big-4 physical wire layout:
/// `r = 0..128` (128), `y = 256..512` (256), `pass = 512..623` (111, `sig = 622`), `clean = 128..256 ++ [623]` (129).
pub fn layout_canonical_624() -> MappedCoreLayout {
    let r: Vec<u16> = (0..128).collect();
    let y: Vec<u16> = (256..512).collect();
    let pass: Vec<u16> = (512..623).collect();
    let mut clean: Vec<u16> = (128..256).collect();
    clean.push(623);
    assert_eq!(r.len() + y.len() + pass.len() + clean.len(), TARGET_WIDTH_624);
    MappedCoreLayout { width: TARGET_WIDTH_624, r, y, clean, pass }
}

fn to_i32_624(ws: &[u16]) -> Vec<i32> {
    ws.iter().map(|&q| q as i32).collect()
}

fn emit_ymask_canonical_624(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_624();
    let core = ymask::emit_impl_624(
        &to_i32_624(&lay.r),
        &to_i32_624(&lay.y),
        &to_i32_624(&lay.clean),
        &to_i32_624(&lay.pass),
        bit0,
    );
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 624Q ymask core");
    assert!((core_max_q as usize) < TARGET_WIDTH_624, "{name}: max_q={core_max_q} >= 624");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_624,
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
        bit_hi_excl: bit0 + BITS_YMASK_624,
        seg9_preserved: 0,
    };
    (core, rec)
}

fn emit_div_canonical_624(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_624();
    let (b, _sc) = div_p0b_628::emit_div_624(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 624Q div core");
    assert!((core_max_q as usize) < TARGET_WIDTH_624, "{name}: max_q={core_max_q} >= 624");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_624,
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
        bit_hi_excl: bit0 + BITS_DIV_624,
        seg9_preserved: 0,
    };
    (core, rec)
}

pub fn wired_i2_624() -> (Vec<Row>, Big4SliceReceipt) {
    emit_ymask_canonical_624("ITEM 2 624Q (Y_mask n=128 C=129 exact)", PieceId::E1Item2, BIT0_ITEM2)
}

pub fn wired_i4_624() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_624("ITEM 4 624Q (P0b DIV n=128 C=129 r>=8)", PieceId::Patch(5), BIT0_ITEM4)
}

pub fn wired_i10_624() -> (Vec<Row>, Big4SliceReceipt) {
    emit_ymask_canonical_624("ITEM 10 624Q (Y_mask n=128 C=129 exact)", PieceId::E5Item10, BIT0_ITEM10)
}

pub fn wired_i12_624() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_624("ITEM 12 624Q (P0b DIV n=128 C=129 r>=8)", PieceId::Patch(12), BIT0_ITEM12)
}

/// Exact clean-room conditional negation mod `p_secp256k1` strictly `< 624` (`max_q <= 623`).
pub fn emit_cneg_mod_p_624(
    sigma: u16,
    y: &[u16],
    clean: &[u16],
    dirty: &[u16],
    out: &mut Vec<Row>,
) {
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 35);
    assert!(dirty.len() >= 128);
    let en = clean[0];
    let c33 = &clean[1..34];
    let tmp = clean[34];
    let cm1: u64 = (1u64 << 32) + 976;
    let mut sink = |r| out.push(r);
    let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_624);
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

/// Clean-room pure-Rust `Q = 624` replacement for legacy `Patch(8)` (`max_q = 612 <= 623`, `0` Hmr).
/// Reuses `emit_mid_u1_to_zdiff_625` directly (already `max_q = 612 <= 623`, leaves `q512..624 == |0>`).
pub fn emit_mid_u1_to_zdiff_624(out: &mut dyn FnMut(Row)) {
    emit_mid_u1_to_zdiff_625(out);
}

/// Pluggable Big-4 (`I2_624`, `I4_624`, `I10_624`, `I12_624`) emitter trait at canonical `C = 129` (`max_q <= 623`).
pub trait Big4_624Slots {
    fn emit_i2_624(&mut self) -> Vec<Row>;
    fn emit_i4_624(&mut self) -> Vec<Row>;
    fn emit_i10_624(&mut self) -> Vec<Row>;
    fn emit_i12_624(&mut self) -> Vec<Row>;
}

/// Pluggable `Q = 624` Big-Scan `F18_624` / `E5_624` slot provider (`max_q <= 623`).
pub trait BigScanF18E5_624Slots {
    fn emit_f18_624(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e5_624(&mut self, out: &mut dyn FnMut(Row));
}

/// Emit exact `3`-CX swap chain reconciling a permutation of `0..624` (`src[i]` -> `dst[i]`).
pub fn emit_lane_permutation_624(src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    let mut loc = [0u16; TARGET_WIDTH_624];
    let mut who = [0u16; TARGET_WIDTH_624];
    for q in 0..TARGET_WIDTH_624 {
        loc[q] = q as u16;
        who[q] = q as u16;
    }
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!((s as usize) < TARGET_WIDTH_624 && (d as usize) < TARGET_WIDTH_624);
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
// Canonical `Q = 624` Seam Emitters (strictly `max_q <= 623`)
// ===========================================================================

/// Seam `Scan B_624 -> I2_624`: erase `r_1[110..128]` into `E1_ERASE_BITS_626`, permute to `layout_canonical_624()`.
pub fn emit_seam_b_to_i2_624(out: &mut Vec<Row>) {
    for (j, &b) in E1_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    src.extend_from_slice(&V_LANES_E19_624);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    src.extend_from_slice(&cuts_walkscans_e19::B_OUT_LANES_626);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.push(SIG_LANE_624);
    dst.push(Q624_BIG4_SIGMA);
    emit_lane_permutation_624(&src, &dst, out);
}

/// Seam `E1ScanD_624 -> I4_624`: erase `|v_1|[110..128]` into `F18_ERASE_BITS_626`, permute to `layout_canonical_624()`.
pub fn emit_seam_e1_to_i4_624(out: &mut Vec<Row>) {
    for (j, &b) in F18_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    src.extend(256..512u16);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.push(Q624_BIG4_SIGMA);
    dst.push(Q624_BIG4_SIGMA);
    emit_lane_permutation_624(&src, &dst, out);
}

/// Seam `F18_624 -> W2_624`: erase `lam[237..256]` into `W2_ENTRY_HMR_E19_626`, permute to `W2_624` entry.
pub fn emit_seam_f18_to_w2_624(out: &mut Vec<Row>) {
    for &(q, b) in &W2_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(0..128u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    dst.extend(256..493u16);
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend_from_slice(&V_LANES_E19_624);
    src.push(Q624_BIG4_SIGMA);
    dst.push(SIG_LANE_624);
    emit_lane_permutation_624(&src, &dst, out);
}

/// Seam `Mid_624 -> W3_624`: erase `lam[237..256]` into `W3_ENTRY_HMR_E19_626`.
pub fn emit_seam_mid_to_w3_624(out: &mut Vec<Row>) {
    for &(q, b) in &W3_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
}

/// Seam `Scan B'_624 -> I10_624`: erase `|v_3|[110..128]` into `E5_ERASE_BITS_626`, permute to `layout_canonical_624()`.
pub fn emit_seam_bp_to_i10_624(out: &mut Vec<Row>) {
    for (j, &b) in E5_ERASE_BITS_626.iter().enumerate() {
        out.push([12, V_LANES_E19_624[110 + j], b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    src.extend(0..128u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    src.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626);
    dst.extend(256..512u16);
    src.extend_from_slice(&V_LANES_E19_624[0..110]);
    dst.extend(512..622u16);
    src.push(SIG_LANE_624);
    dst.push(Q624_BIG4_SIGMA);
    emit_lane_permutation_624(&src, &dst, out);
}

/// Seam `E5ScanDp_624 -> I12_624`: erase `r_3[110..128]` into `FP17_ERASE_BITS_626`, permute to `layout_canonical_624()`.
pub fn emit_seam_e5_to_i12_624(out: &mut Vec<Row>) {
    for (j, &b) in FP17_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    src.extend(256..512u16);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.push(Q624_BIG4_SIGMA);
    dst.push(Q624_BIG4_SIGMA);
    emit_lane_permutation_624(&src, &dst, out);
}

/// Seam `Fp17_624 -> W4_624`: erase `m[237..256]` into `W4_ENTRY_HMR_E19_626`, permute to `W4_624` entry.
pub fn emit_seam_fp17_to_w4_624(out: &mut Vec<Row>) {
    for &(q, b) in &W4_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    dst.extend(256..493u16);
    src.extend(0..128u16);
    dst.extend_from_slice(&V_LANES_E19_624);
    src.push(Q624_BIG4_SIGMA);
    dst.push(SIG_LANE_624);
    emit_lane_permutation_624(&src, &dst, out);
}

// ===========================================================================
// Configuration & Env Dials for `Q = 624` (Default: Strict 0-MBU `pure_nct`)
// ===========================================================================

pub const DEFAULT_WS_GCAP0_MASK_624: u8 = 7;

pub fn resolve_ws_gcap0_mask_624() -> u8 {
    std::env::var("Q624_WS_GCAP0_MASK")
        .ok()
        .and_then(|s| s.parse::<u8>().ok())
        .unwrap_or(DEFAULT_WS_GCAP0_MASK_624)
}

pub fn resolve_scan_preset_624() -> String {
    std::env::var("Q624_SCAN_PRESET").unwrap_or_else(|_| "max_mbu".to_string())
}

pub fn resolve_row_a_mbu_cap_624() -> u64 {
    std::env::var("Q624_ROW_A_CAP")
        .ok()
        .and_then(|s| if s.eq_ignore_ascii_case("max") { Some(50_000_000) } else { s.parse::<u64>().ok() })
        .unwrap_or_else(|| match resolve_scan_preset_624().as_str() {
            "pure_nct" => 0,
            _ => 50_000_000,
        })
}

pub fn resolve_row_a_clears_first_624() -> bool {
    std::env::var("Q624_ROW_A_CLEARS_FIRST")
        .ok()
        .map(|s| s != "0" && !s.eq_ignore_ascii_case("false"))
        .unwrap_or(true)
}

pub fn resolve_row_a_loan_cap_624() -> u64 {
    std::env::var("Q624_ROW_A_LOAN_CAP")
        .ok()
        .and_then(|s| if s.eq_ignore_ascii_case("max") { Some(u64::MAX) } else { s.parse::<u64>().ok() })
        .unwrap_or_else(|| if resolve_scan_preset_624() == "pure_nct" { 0 } else { 50_000_000 })
}

pub fn resolve_whole_cln_cap_624() -> u64 {
    std::env::var("Q624_WHOLE_CLN_CAP")
        .ok()
        .and_then(|s| if s.eq_ignore_ascii_case("max") { Some(u64::MAX) } else { s.parse::<u64>().ok() })
        .unwrap_or_else(|| match resolve_scan_preset_624().as_str() {
            "pure_nct" => 0,
            _ => u64::MAX,
        })
}

pub fn resolve_pp_peep_expand_624() -> bool {
    std::env::var("Q624_PP_PEEP_EXPAND")
        .ok()
        .map(|s| s == "1" || s.eq_ignore_ascii_case("true"))
        .unwrap_or_else(|| resolve_scan_preset_624() != "pure_nct")
}

pub fn resolve_pp_join_merge_624() -> bool {
    std::env::var("Q624_PP_JOIN_MERGE")
        .ok()
        .map(|s| s == "1" || s.eq_ignore_ascii_case("true"))
        .unwrap_or(false)
}

fn parse_csv_usize_624(var: &str) -> Option<Vec<usize>> {
    let raw = std::env::var(var).ok()?;
    let mut out = Vec::new();
    for tok in raw.split(',') {
        let t = tok.trim();
        if t.is_empty() {
            return None;
        }
        out.push(t.parse::<usize>().ok()?);
    }
    Some(out)
}

/// Complete strict-`0-lambda` `Q = 624` (`max_q <= 623`) 8-scan plan (default 0-MBU `pure_nct`,
/// plus continuous Tier-1/Tier-3 MBU exchange support via `Q624_SCAN_PRESET` & `Q624_*_EX`).
#[derive(Clone, Copy, Debug)]
pub struct Q624ScanPlan {
    /// Scan B_624 (`l_blk, m_in, b_in, w_dg, use_mbu_bit0, use_mbu_yc4`; 262k winner: `768, 32, 41, 46`).
    pub sb: (usize, usize, usize, usize, bool, bool),
    /// Scan I_624 (`b_in, top_w`, `WsExchangeCfg`; max `13` clean anc / `14` Gidney levels).
    pub si_b: usize,
    pub si_t: usize,
    pub si_ex: cuts_walkscans_e19::WsExchangeCfg,
    /// Scan B'_624 (`b_in, top_w`, `WsExchangeCfg`; max `20` clean anc / `21` Gidney levels).
    pub sbp_b: usize,
    pub sbp_t: usize,
    pub sbp_ex: cuts_walkscans_e19::WsExchangeCfg,
    /// Scan I'_624 (`br, b_in, m_blk, top_w`, `WsExchangeCfg`; TIGHT `41/41/64/34` max `13` TTK-Lo or BASE `40/40/64/33` max `14`).
    pub sip_br: usize,
    pub sip_b: usize,
    pub sip_m: usize,
    pub sip_t: usize,
    pub sip_ex: cuts_walkscans_e19::WsExchangeCfg,
    /// E1ScanD_624 (`y_cl, v_cl, g_diag, b_in, top_w, mcx_cap, mcx_sl, add_lvl, add_sl`; max `25/26`).
    pub e1: (usize, usize, usize, usize, usize, usize, usize, usize, usize),
    /// Fp17_624 (`y_cl, v_cl, g_diag, b_in, top_w, mcx_cap, mcx_sl, add_lvl, add_sl`; max `25/26`).
    pub fp17: (usize, usize, usize, usize, usize, usize, usize, usize, usize),
    /// F18_624 (`y_cl, v_cl, g_diag, m_in, b_in, top_w, mcx_cap, mcx_sl, add_lvl, add_sl`; max `24/25`).
    pub f18: (usize, usize, usize, usize, usize, usize, usize, usize, usize, usize),
    /// E5ScanDp_624 (`y_cl, m_in, b_in, top_w, mcx_cap, mcx_sl, add_lvl, add_sl`; max `19/20`).
    pub e5: (usize, usize, usize, usize, usize, usize, usize, usize),
}

pub fn resolve_scanip_tight_624() -> bool {
    std::env::var("Q624_SCANIP_TIGHT")
        .ok()
        .map(|s| s != "0" && !s.eq_ignore_ascii_case("false"))
        .unwrap_or(true)
}

pub fn resolve_scan_plan_624() -> Q624ScanPlan {
    use cuts_walkscans_e19::WsExchangeCfg;
    let ws_gcap0_mask = resolve_ws_gcap0_mask_624();
    let sip_tight = resolve_scanip_tight_624();
    let (sip_br, sip_b, sip_t, sip_clean) = if sip_tight {
        (41usize, 41usize, 34usize, 14usize)
    } else {
        (40, 40, 33, 15)
    };
    let preset = resolve_scan_preset_624();
    let (sb_mbu, si_ex, sbp_ex, sip_ex, e1_m, fp17_m, f18_m, e5_m) = match preset.as_str() {
        "t1_all" => (
            (true, true),
            WsExchangeCfg { mcx_mbu_cap: 13, mcx_mbu_slices: 8192, add_gidney_levels: 1, add_mbu_slices: 8192 },
            WsExchangeCfg { mcx_mbu_cap: 20, mcx_mbu_slices: 8192, add_gidney_levels: 1, add_mbu_slices: 8192 },
            WsExchangeCfg { mcx_mbu_cap: sip_clean - 1, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0 },
            (25, 8192, 1, 8192),
            (25, 8192, 1, 8192),
            (24, 8192, 1, 8192),
            (19, 8192, 1, 8192),
        ),
        "max_mbu" => (
            (true, true),
            WsExchangeCfg { mcx_mbu_cap: 13, mcx_mbu_slices: 8192, add_gidney_levels: 14, add_mbu_slices: 8192 },
            WsExchangeCfg { mcx_mbu_cap: 20, mcx_mbu_slices: 8192, add_gidney_levels: 21, add_mbu_slices: 8192 },
            WsExchangeCfg::PURE_NCT,
            (25, 8192, 26, 8192),
            (25, 8192, 26, 8192),
            (24, 8192, 25, 8192),
            (19, 8192, 20, 8192),
        ),
        "sub1t" => (
            (true, true),
            WsExchangeCfg { mcx_mbu_cap: 13, mcx_mbu_slices: 8192, add_gidney_levels: 14, add_mbu_slices: 2240 },
            WsExchangeCfg { mcx_mbu_cap: 20, mcx_mbu_slices: 8192, add_gidney_levels: 21, add_mbu_slices: 8192 },
            WsExchangeCfg { mcx_mbu_cap: sip_clean - 1, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0 },
            (25, 8192, 26, 8192),
            (25, 8192, 26, 8192),
            (24, 8192, 25, 8192),
            (19, 8192, 20, 8192),
        ),
        _ => (
            (false, false),
            if (ws_gcap0_mask & 1) != 0 {
                WsExchangeCfg::PURE_NCT
            } else {
                WsExchangeCfg { mcx_mbu_cap: 13, mcx_mbu_slices: 8192, add_gidney_levels: 14, add_mbu_slices: 8192 }
            },
            if (ws_gcap0_mask & 2) != 0 {
                WsExchangeCfg::PURE_NCT
            } else {
                WsExchangeCfg { mcx_mbu_cap: 20, mcx_mbu_slices: 8192, add_gidney_levels: 21, add_mbu_slices: 8192 }
            },
            if (ws_gcap0_mask & 4) != 0 {
                WsExchangeCfg::PURE_NCT
            } else {
                WsExchangeCfg { mcx_mbu_cap: sip_clean - 1, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0 }
            },
            (0, 0, 0, 0),
            (0, 0, 0, 0),
            (0, 0, 0, 0),
            (0, 0, 0, 0),
        ),
    };
    let mut plan = Q624ScanPlan {
        sb: (640, 32, 41, 46, sb_mbu.0, sb_mbu.1),
        si_b: 43,
        si_t: 33,
        si_ex,
        sbp_b: 44,
        sbp_t: 33,
        sbp_ex,
        sip_br,
        sip_b,
        sip_m: 64,
        sip_t,
        sip_ex,
        e1: (42, 56, 12, 42, 34, e1_m.0, e1_m.1, e1_m.2, e1_m.3),
        fp17: (42, 56, 12, 42, 34, fp17_m.0, fp17_m.1, fp17_m.2, fp17_m.3),
        f18: (41, 58, 13, 32, 42, 34, f18_m.0, f18_m.1, f18_m.2, f18_m.3),
        e5: (41, 32, 42, 34, e5_m.0, e5_m.1, e5_m.2, e5_m.3),
    };
    if let Some(v) = parse_csv_usize_624("Q624_SB_EX") {
        if v.len() == 6 {
            plan.sb = (v[0], v[1], v[2], v[3], v[4] != 0, v[5] != 0);
        }
    }
    if let Some(v) = parse_csv_usize_624("Q624_SI_EX") {
        if v.len() == 6 {
            plan.si_b = v[0];
            plan.si_t = v[1];
            plan.si_ex = WsExchangeCfg { mcx_mbu_cap: v[2], mcx_mbu_slices: v[3], add_gidney_levels: v[4], add_mbu_slices: v[5] };
        }
    }
    if let Some(v) = parse_csv_usize_624("Q624_SBP_EX") {
        if v.len() == 6 {
            plan.sbp_b = v[0];
            plan.sbp_t = v[1];
            plan.sbp_ex = WsExchangeCfg { mcx_mbu_cap: v[2], mcx_mbu_slices: v[3], add_gidney_levels: v[4], add_mbu_slices: v[5] };
        }
    }
    if let Some(v) = parse_csv_usize_624("Q624_SIP_EX") {
        if v.len() == 8 {
            plan.sip_br = v[0];
            plan.sip_b = v[1];
            plan.sip_m = v[2];
            plan.sip_t = v[3];
            plan.sip_ex = WsExchangeCfg { mcx_mbu_cap: v[4], mcx_mbu_slices: v[5], add_gidney_levels: v[6], add_mbu_slices: v[7] };
        }
    }
    if let Some(v) = parse_csv_usize_624("Q624_E1_EX") {
        if v.len() == 9 {
            plan.e1 = (v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]);
        }
    }
    if let Some(v) = parse_csv_usize_624("Q624_FP17_EX") {
        if v.len() == 9 {
            plan.fp17 = (v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]);
        }
    }
    if let Some(v) = parse_csv_usize_624("Q624_F18_EX") {
        if v.len() == 10 {
            plan.f18 = (v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9]);
        }
    }
    if let Some(v) = parse_csv_usize_624("Q624_E5_EX") {
        if v.len() == 8 {
            plan.e5 = (v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]);
        }
    }
    plan
}

pub struct Prod624ScanSlots;

impl BigScanF18E5_624Slots for Prod624ScanSlots {
    fn emit_f18_624(&mut self, out: &mut dyn FnMut(Row)) {
        let p = resolve_scan_plan_624().f18;
        bigscan_f18_626::emit_f18_624_ex(out, p.0, p.1, p.2, p.3, p.4, p.5, p.6, p.7, p.8, p.9);
    }
    fn emit_e5_624(&mut self, out: &mut dyn FnMut(Row)) {
        let p = resolve_scan_plan_624().e5;
        bigscan_e5_626::emit_e5_scan_dp_624_ex(out, p.0, p.1, p.2, p.3, p.4, p.5, p.6, p.7);
    }
}

pub struct Prod624Big4Slots;

impl Big4_624Slots for Prod624Big4Slots {
    fn emit_i2_624(&mut self) -> Vec<Row> {
        wired_i2_624().0
    }
    fn emit_i4_624(&mut self) -> Vec<Row> {
        wired_i4_624().0
    }
    fn emit_i10_624(&mut self) -> Vec<Row> {
        wired_i10_624().0
    }
    fn emit_i12_624(&mut self) -> Vec<Row> {
        wired_i12_624().0
    }
}

pub fn resolve_walk_cfg_624() -> walkpair_k5::WalkConfig {
    match std::env::var("Q624_WALK_CFG").ok().as_deref() {
        Some("c16_k123") => walkpair_k5::WalkConfig::n256_q626_tail([16, 16, 16, 16, 16, 16], 123),
        Some("c18_k123") => walkpair_k5::WalkConfig::n256_q626_c18_k123(),
        Some("sel242018") => walkpair_k5::WalkConfig::n256_q626_tail([24, 20, 20, 20, 18, 18], 123),
        Some("sel242020") => walkpair_k5::WalkConfig::n256_q626_tail([24, 20, 20, 20, 16, 16], 123),
        Some("c20_k123_kf103") => walkpair_k5::WalkConfig::n256_q626_c20_k123(),
        _ => walkpair_k5::WalkConfig {
            k_fast_w1: 99,
            k_fast_w2: 99,
            ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
        },
    }
}

/// Stream the entire `Q = 624` (`max_q <= 623`) circuit (`Patch(0)` -> `Patch(15)[1053..]`, excluding 96-row tail)
/// through bounded-RSS `StreamPostPass(width=624)` with `OPT_OUTER_CTRL_LOAN = true` & `WS_GCAP0_MASK = 7`.
pub fn stream_circuit_624<S: BigScanF18E5_624Slots, B: Big4_624Slots, F: FnMut(&[Row])>(
    slots: &mut S,
    big4: &mut B,
    cfg: StreamPostConfig,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    assert_eq!(cfg.max_width, TARGET_WIDTH_624, "stream_circuit_624 requires max_width==624");

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    let pp_peep_expand = resolve_pp_peep_expand_624();
    let pp_join_merge = resolve_pp_join_merge_624();
    post_pass::set_pp_ops_flags(true, true, true, !pp_peep_expand, true, !pp_join_merge, false);

    let walk_cfg = resolve_walk_cfg_624();
    let scan_plan = resolve_scan_plan_624();
    let lay = layout_canonical_624();
    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(TARGET_WIDTH_624);
            sp.push_slice(&rows);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: TARGET_WIDTH_624 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(TARGET_WIDTH_624);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: TARGET_WIDTH_624 });
        }};
    }

    // 1. Patch(0) (<= 559 Q; leaves PushCondition(b768) OPEN)
    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    // 2. Walk 1 (Q=624, Sym-(128,128), k=0..127 2h)
    push_stream!("seg01_Walk1_624", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_624);
        emit_w1_k5_e19_624(&mut e, walk_cfg);
    });
    // 3. Scan B (Q=624 L=768 winner + optional Tier-1 MBU)
    push_stream!("seg02_ScanB_624", |emit: &mut dyn FnMut(Row)| {
        let p = scan_plan.sb;
        cuts_walkscans_e19::emit_b_624_sym128_ex(emit, p.0, p.1, p.2, p.3, p.4, p.5);
    });
    // 4. Seam B -> I2 + I2_624 + CNEG_624
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_b_to_i2_624(&mut g);
        push_vec!("seg03_Seam_B_to_I2_624", g);
    }
    {
        let i2 = big4.emit_i2_624();
        push_vec!("seg04_ITEM2_624", i2);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_624(Q624_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        push_vec!("seg05_CNEG_I2_624", cneg);
    }
    // 5. E1ScanD_624
    push_stream!("seg06_E1ScanD_624", |emit: &mut dyn FnMut(Row)| {
        let p = scan_plan.e1;
        bigscan_e1_fp17_626::emit_e1_scan_d_624_ex(emit, true, p.0, p.1, p.2, p.3, p.4, p.5, p.6, p.7, p.8);
    });
    // 6. Seam E1 -> I4 + I4_624
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e1_to_i4_624(&mut g);
        push_vec!("seg07_Seam_E1_to_I4_624", g);
    }
    {
        let i4 = big4.emit_i4_624();
        push_vec!("seg08_ITEM4_624", i4);
    }
    // 7. F18_624
    push_stream!("seg09_F18_624", |emit: &mut dyn FnMut(Row)| {
        slots.emit_f18_624(emit);
    });
    // 8. Seam F18 -> W2 + W2_624 (H=2 + t_final_2h, no carry16!) + Scan I_624 (reclaims q532!)
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_f18_to_w2_624(&mut g);
        push_vec!("seg10_Seam_F18_to_W2_624", g);
    }
    push_stream!("seg11_Walk2_624", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_624);
        emit_w2_k5_e19_624_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg12_ScanI_624", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_i_624_ex(emit, 39, 58, scan_plan.si_b, scan_plan.si_t, scan_plan.si_ex);
    });
    // 9. Clean-room Mid_624 (max_q=612, no carry16!) + Seam Mid -> W3
    push_stream!("seg13_Mid_u1_to_zdiff_624", |emit: &mut dyn FnMut(Row)| {
        emit_mid_u1_to_zdiff_624(emit);
    });
    {
        let mut g = Vec::with_capacity(32);
        emit_seam_mid_to_w3_624(&mut g);
        push_vec!("seg14_Seam_Mid_to_W3_624", g);
    }
    // 10. Walk 3 + Scan B'_624
    push_stream!("seg15_Walk3_624", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_624);
        emit_w3_k5_e19_624_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg16_ScanBp_624", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_bp_624_sym128_ex(emit, 40, 62, scan_plan.sbp_b, scan_plan.sbp_t, scan_plan.sbp_ex);
    });
    // 11. Seam B' -> I10 + I10_624
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_bp_to_i10_624(&mut g);
        push_vec!("seg17_Seam_Bp_to_I10_624", g);
    }
    {
        let i10 = big4.emit_i10_624();
        push_vec!("seg18_ITEM10_624", i10);
    }
    // 12. E5ScanDp_624
    push_stream!("seg19_E5ScanDp_624", |emit: &mut dyn FnMut(Row)| {
        slots.emit_e5_624(emit);
    });
    // 13. Seam E5 -> I12 + I12_624 + X(622)+CNEG_624+X(622)
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e5_to_i12_624(&mut g);
        push_vec!("seg20_Seam_E5_to_I12_624", g);
    }
    {
        let i12 = big4.emit_i12_624();
        push_vec!("seg21_ITEM12_624", i12);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q624_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_624(Q624_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        cneg.push([6, Q624_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12_624", cneg);
    }
    // 14. Fp17_624
    push_stream!("seg23_Fp17_624", |emit: &mut dyn FnMut(Row)| {
        let p = scan_plan.fp17;
        bigscan_e1_fp17_626::emit_fp17_624_ex(emit, true, p.0, p.1, p.2, p.3, p.4, p.5, p.6, p.7, p.8);
    });
    // 15. Seam Fp17 -> W4 + W4_624 + Scan I'_624
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_fp17_to_w4_624(&mut g);
        push_vec!("seg24_Seam_Fp17_to_W4_624", g);
    }
    push_stream!("seg25_Walk4_624", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_624);
        emit_w4_k5_e19_624_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg26_ScanIp_624", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_ip_624_ex_mb(
            emit, scan_plan.sip_br, scan_plan.sip_b, scan_plan.sip_m, scan_plan.sip_t, scan_plan.sip_ex,
        );
    });
    // 16. Patch(15)[1053..] finish (<= 548 Q, clean q512..624 = |0> entry, closes PushCondition(b768)!)
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15_624", p15);
    }

    let post = sp.finish();
    let saved_no_join = crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.load(Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(saved_no_join, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);

    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < TARGET_WIDTH_624 as u16, "stream_circuit_624: post max_q={} >= 624", post.max_q);
    assert!(post.max_bit <= 65534, "stream_circuit_624: post max_bit={} > 65534", post.max_bit);
    StreamCircuitReport {
        post,
        pieces,
        use_r2_spare: false,
        use_r3_spare: false,
    }
}

/// Streaming `Q = 624` circuit builder directly to `OpsWriter::create_default()`.
pub fn build_624_streaming_to_ops_writer<S: BigScanF18E5_624Slots, B: Big4_624Slots>(
    slots: &mut S,
    big4: &mut B,
) -> (StreamCircuitReport, algebra::Stats) {
    use std::sync::{atomic::Ordering, mpsc};
    let t0 = std::time::Instant::now();
    let threads = std::env::var("POST_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get().min(32)).unwrap_or(8));
    let row_a_cap = resolve_row_a_mbu_cap_624();
    let row_a_clears_first = resolve_row_a_clears_first_624();
    let row_a_loan_cap = resolve_row_a_loan_cap_624();
    let whole_cln_cap = resolve_whole_cln_cap_624();
    let pp_join_merge = resolve_pp_join_merge_624();
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(row_a_clears_first, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp_join_merge, Ordering::Relaxed);
    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_624,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: std::env::var_os("POST_LOG").is_some(),
        ..StreamPostConfig::default()
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);

    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, wc2_stats) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new()
            .name("q624-prod-alg".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_624, |rows: &[Row]| {
                    if !rows.is_empty() {
                        tx_rowa.send(rows.to_vec()).expect("tx_rowa");
                    }
                });
                while let Ok(chunk) = rx_alg.recv() {
                    alg.push_slice(&chunk);
                }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .name("q624-prod-rowa".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_624, |rows: &[Row]| {
                    if !rows.is_empty() {
                        tx_tail.send(rows.to_vec()).expect("tx_tail");
                    }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_tail_fold = std::thread::Builder::new()
            .name("q624-prod-tailfold".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (tail_stats, wc_stats, wc2_stats) = {
                    let mut wc2 = post_pass::WholeCleanupOpSink::new(
                        TARGET_WIDTH_624,
                        post_pass::POST_FOLD_CLEANUP_SCRATCH,
                        whole_cln_cap,
                        |op: &crate::circuit::Op| {
                            op_buf.push(*op);
                            if op_buf.len() >= 65_536 {
                                tx_ops.send(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536))).expect("tx_ops");
                            }
                        },
                    );
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(|op: &crate::circuit::Op| {
                        wc2.push_op(op);
                    });
                    let (t_st, w_st) = {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_624,
                            post_pass::WHOLE_CLEANUP_SCRATCH,
                            whole_cln_cap,
                            |rows: &[Row]| fold.push_rows(rows),
                        );
                        let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| {
                            wc.push_slice(rows);
                        });
                        while let Ok(chunk) = rx_tail.recv() {
                            tail_sink.push_slice(&chunk);
                        }
                        let t_st = tail_sink.finish();
                        let w_st = wc.finish();
                        (t_st, w_st)
                    };
                    let _f_st = fold.finish();
                    let w2_st = wc2.finish();
                    if !op_buf.is_empty() {
                        tx_ops.send(op_buf).expect("tx_ops final");
                    }
                    (t_st, w_st, w2_st)
                };
                drop(tx_ops);
                (tail_stats, wc_stats, wc2_stats)
            })
            .expect("spawn h_tail_fold");

        let h_writer = std::thread::Builder::new()
            .name("q624-prod-writer".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut writer = crate::ops_io::OpsWriter::create_default().expect("OpsWriter::create_default");
                while let Ok(ops) = rx_ops.recv() {
                    for op in &ops {
                        writer.push(op).expect("OpsWriter::push");
                    }
                }
                let tail = post_pass::tail_rows();
                for &r in &tail {
                    writer.push(&row_to_op(r)).expect("OpsWriter::push tail");
                }
                writer.finish().expect("OpsWriter::finish");
            })
            .expect("spawn h_writer");

        let report = stream_circuit_624(slots, big4, cfg, |chunk: &[Row]| {
            if !chunk.is_empty() {
                tx_alg.send(chunk.to_vec()).expect("tx_alg");
            }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, wc_stats, wc2_stats) = h_tail_fold.join().expect("h_tail_fold");
        h_writer.join().expect("h_writer");
        (report, alg_stats, row_a_stats, tail_stats, wc_stats, wc2_stats)
    });
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);

    let tail_len = post_pass::tail_rows().len() as u64;
    let final_total = wc2_stats.out_ops + tail_len;
    let static_t = wc2_stats.out_ccx + wc2_stats.out_ccz;
    eprintln!(
        "\n=== BUILD_624_STREAMING COMPLETE ({:.2}s, threads={}, preset={}, ws_gcap0_mask={}, row_a_cap={}) ===",
        t0.elapsed().as_secs_f64(),
        threads,
        resolve_scan_preset_624(),
        resolve_ws_gcap0_mask_624(),
        row_a_cap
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
        "  algebra   : in={} -> out={} (dropped={}) | row_a_post: out={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) | tail_schn: out={} | whole_cln: out={} (meas={} elig={} simp={}) | wc2_op: out={} (meas={} simp_ccx={} simp_ccz={})",
        alg_stats.in_rows, alg_stats.out_rows, alg_stats.in_rows.saturating_sub(alg_stats.out_rows),
        row_a_stats.out_rows, row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1, wc_stats.simpler_ccx,
        wc2_stats.out_ops, wc2_stats.measurements, wc2_stats.simpler_ccx, wc2_stats.simpler_ccz
    );
    eprintln!(
        "  FINAL 624Q: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total, tail_len, static_t, wc2_stats.out_ccx, wc2_stats.out_ccz,
        624u128 * (static_t as u128),
        wc2_stats.out_hmr, wc2_stats.max_q + 1, wc2_stats.max_q, wc2_stats.max_bit, wc2_stats.depth
    );
    assert_eq!(wc2_stats.max_q, 623, "build_624: expected exact max_q==623 (624Q), got {}", wc2_stats.max_q);
    assert!(wc2_stats.max_bit <= 65534, "build_624: max_bit={} > 65534", wc2_stats.max_bit);
    assert_eq!(wc2_stats.depth, 0, "build_624: final depth={} != 0", wc2_stats.depth);
    assert!(final_total <= HARD_OP_CAP_624, "build_624: final_total={} > {}!", final_total, HARD_OP_CAP_624);
    (report, alg_stats)
}

/// Live 3-Simulator whole-circuit `Q = 624` (`max_q == 623` EXACT!) verification harness:
/// Sim A (`b768=all-1s` 64/64 EC), Sim B (`b768=0` exact identity), Sim C (`b768=0xaaaa` 32/32 mixed).
pub fn run_whole_circuit_624_3sim<S: BigScanF18E5_624Slots, B: Big4_624Slots>(
    slots: &mut S,
    big4: &mut B,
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
    let threads = std::env::var("POST_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get().min(32)).unwrap_or(8));

    let mut xof_pts = xof_seeded(b"q624-whole-circuit-3sim-live-v1");
    let pts = Arc::new(generate_test_points(&mut xof_pts, 64, 4));
    assert!(pts.targets.len() >= 64);

    let tail_rows = Arc::new(post_pass::tail_rows());
    let row_a_cap = resolve_row_a_mbu_cap_624();
    let row_a_clears_first = resolve_row_a_clears_first_624();
    let row_a_loan_cap = resolve_row_a_loan_cap_624();
    let whole_cln_cap = resolve_whole_cln_cap_624();
    let pp_join_merge = resolve_pp_join_merge_624();
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(row_a_clears_first, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp_join_merge, Ordering::Relaxed);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_624,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: std::env::var_os("POST_LOG").is_some(),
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
            .name(format!("sim-{}", std::str::from_utf8(tag).unwrap_or("x")))
            .stack_size(16 << 20)
            .spawn(move || {
                let mut h = Shake256::default();
                h.update(tag);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(TARGET_WIDTH_624, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
                let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
                let mut initialized = false;
                let mut b768_injected = false;
                let mut sim_cond_depth = 0usize;
                let mut sim_rows_seen = 0usize;
                let mut snap_q = vec![0u64; TARGET_WIDTH_624];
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
            .expect("spawn sim thread")
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);
    let (tx_sa, rx_sa) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sb, rx_sb) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sc, rx_sc) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);

    let h_sim_a = spawn_sim(b"q624-3sim-a", None, rx_sa, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_b = spawn_sim(b"q624-3sim-b", Some(0u64), rx_sb, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_c = spawn_sim(b"q624-3sim-c", Some(0xaaaa_aaaa_aaaa_aaaa_u64), rx_sc, Arc::clone(&pts), Arc::clone(&tail_rows));

    let mut b65532_touched = 0usize;
    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, wc2_stats) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_624, |rows: &[Row]| {
                    if !rows.is_empty() {
                        tx_rowa.send(rows.to_vec()).expect("tx_rowa");
                    }
                });
                while let Ok(chunk) = rx_alg.recv() {
                    alg.push_slice(&chunk);
                }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_624, |rows: &[Row]| {
                    if !rows.is_empty() {
                        tx_tail.send(rows.to_vec()).expect("tx_tail");
                    }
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
                let (tail_stats, wc_stats, wc2_stats) = {
                    let mut wc2 = post_pass::WholeCleanupOpSink::new(
                        TARGET_WIDTH_624,
                        post_pass::POST_FOLD_CLEANUP_SCRATCH,
                        whole_cln_cap,
                        |op: &crate::circuit::Op| {
                            op_buf.push(*op);
                            if op_buf.len() >= 65_536 {
                                let full = std::mem::replace(&mut op_buf, Vec::with_capacity(65_536));
                                send_all(full);
                            }
                        },
                    );
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(|op: &crate::circuit::Op| {
                        wc2.push_op(op);
                    });
                    let (t_st, w_st) = {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_624,
                            post_pass::WHOLE_CLEANUP_SCRATCH,
                            whole_cln_cap,
                            |rows: &[Row]| fold.push_rows(rows),
                        );
                        let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| {
                            wc.push_slice(rows);
                        });
                        while let Ok(chunk) = rx_tail.recv() {
                            tail_sink.push_slice(&chunk);
                        }
                        let t_st = tail_sink.finish();
                        let w_st = wc.finish();
                        (t_st, w_st)
                    };
                    let _f_st = fold.finish();
                    let w2_st = wc2.finish();
                    send_all(op_buf);
                    (t_st, w_st, w2_st)
                };
                drop(tx_sa);
                drop(tx_sb);
                drop(tx_sc);
                (tail_stats, wc_stats, wc2_stats)
            })
            .expect("spawn h_tail_fold");

        let report = stream_circuit_624(slots, big4, cfg, |chunk: &[Row]| {
            for &r in chunk {
                if r.contains(&65532) {
                    b65532_touched += 1;
                }
            }
            if !chunk.is_empty() {
                tx_alg.send(chunk.to_vec()).expect("tx_alg");
            }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, wc_stats, wc2_stats) = h_tail_fold.join().expect("h_tail_fold");
        (report, alg_stats, row_a_stats, tail_stats, wc_stats, wc2_stats)
    });
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);

    let sim_a = h_sim_a.join().expect("h_sim_a");
    let sim_b = h_sim_b.join().expect("h_sim_b");
    let sim_c = h_sim_c.join().expect("h_sim_c");
    assert!(sim_a.b768_injected && sim_b.b768_injected && sim_c.b768_injected, "never observed Patch(0) open PushCondition(b768)!");
    let reg_q = &sim_a.reg_q;
    let snap_b_after_p0_q = &sim_b.snap_q;
    let snap_b_after_p0_ph = sim_b.snap_ph;
    let snap_c_after_p0_q = &sim_c.snap_q;
    let snap_c_after_p0_ph = sim_c.snap_ph;
    let tail = &*tail_rows;

    let mut is_out_q = [false; TARGET_WIDTH_624];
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
            if gx == pts.expected[s].0 && gy == pts.expected[s].1 {
                pm |= 1u64 << s;
            }
        }
        pm
    };

    let pm_a = check_ec(&sim_a);
    let ph_err_a = (sim_a.phase & pm_a).count_ones();
    let anc_err_a: usize = (0..TARGET_WIDTH_624)
        .filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0)
        .count();
    let dirty_a_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_62550: u64 = sim_a.bits[62_550] | sim_a.bits[62_551];
    let dirty_a_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_65500: u64 = sim_a.bits[65_500] | sim_a.bits[65_501];
    let dirty_a_65532: u64 = sim_a.bits[65_532];
    let dirty_a_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_a.bits[b]);

    let mut leak_b_q = 0u64;
    for q in 0..TARGET_WIDTH_624 {
        leak_b_q |= sim_b.qubits[q] ^ snap_b_after_p0_q[q];
    }
    let leak_b_ph = sim_b.phase ^ snap_b_after_p0_ph;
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
    let anc_err_c: usize = (0..TARGET_WIDTH_624)
        .filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0)
        .count();
    let mut leak_c_dis_q = 0u64;
    for q in 0..TARGET_WIDTH_624 {
        leak_c_dis_q |= (sim_c.qubits[q] ^ snap_c_after_p0_q[q]) & dis_c;
    }
    let leak_c_dis_ph = (sim_c.phase ^ snap_c_after_p0_ph) & dis_c;
    let dirty_c_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_62550: u64 = sim_c.bits[62_550] | sim_c.bits[62_551];
    let dirty_c_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_65500: u64 = sim_c.bits[65_500] | sim_c.bits[65_501];
    let dirty_c_65532: u64 = sim_c.bits[65_532];
    let dirty_c_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_c.bits[b]);

    let final_total = wc2_stats.out_ops + tail.len() as u64;
    let static_t = wc2_stats.out_ccx + wc2_stats.out_ccz;
    eprintln!(
        "\n=== [M] Q=624 WHOLE-CIRCUIT 3-SIM LIVE VERIFICATION ({:.1}s, preset={}) ===",
        t0.elapsed().as_secs_f64(),
        resolve_scan_preset_624()
    );
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) -> tail={} -> wc={} (meas={} elig={}) -> wc2={} (meas={} ccx={} ccz={}) -> FINAL={} (+{} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={} | b65532_up={}",
        report.post.raw_ops, report.post.post_ops, alg_stats.out_rows, row_a_stats.out_rows,
        row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1,
        wc2_stats.out_ops, wc2_stats.measurements, wc2_stats.simpler_ccx, wc2_stats.simpler_ccz,
        final_total, tail.len(), static_t, wc2_stats.out_ccx, wc2_stats.out_ccz,
        624u128 * (static_t as u128),
        wc2_stats.out_hmr, wc2_stats.max_q + 1, wc2_stats.max_q, wc2_stats.max_bit, wc2_stats.depth, b65532_touched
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

    assert_eq!(wc2_stats.max_q, 623, "max_q must be exact 623 (624Q)!");
    assert!(final_total <= 4_000_000_000, "FINAL ops {} > 4,000,000,000!", final_total);
    assert!(wc2_stats.max_bit <= 65534, "max_bit > 65534!");
    assert_eq!(wc2_stats.depth, 0, "final depth != 0!");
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
    eprintln!("WHOLE_CIRCUIT_624_3SIM_PASS");
}

/// Production entrypoint for `Q = 624` (`max_q == 623`) streaming circuit builder.
pub fn build_624_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats) {
    std::thread::Builder::new()
        .name("q624-prod-main".into())
        .stack_size(32 << 20)
        .spawn(|| {
            let mut scan_slots = Prod624ScanSlots;
            let mut big4_slots = Prod624Big4Slots;
            build_624_streaming_to_ops_writer(&mut scan_slots, &mut big4_slots)
        })
        .expect("spawn q624-prod-main")
        .join()
        .expect("q624-prod-main panicked")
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

    #[test]
    #[ignore]
    fn verify_mid_cneg_and_seams_624() {
        let p = secp256k1_p();
        let c = secp256k1_curve();
        let mut xof = xof_seeded(b"q624-mid-cneg-seams-64");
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

        // 1. Mid_624 (max_q <= 623):
        let mut mid_rows = Vec::new();
        emit_mid_u1_to_zdiff_624(&mut |r| mid_rows.push(r));
        let ms = cuts::piece_stats(&mid_rows);
        assert!(ms.max_q.unwrap() < 624, "Mid_624 max_q >= 624: {:?}", ms.max_q);
        assert_eq!(ms.hmr, 0);
        let mut sx = xof_seeded(b"q624-mid-sim");
        let mut sim = Simulator::new(624, 65536, &mut sx);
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
        for q in 512..624 { assert_eq!(sim.qubits[q], 0, "Mid_624 dirty q{q}"); }
        for b in 25200..51700 { assert_eq!(sim.bits[b], 0, "Mid_624 dirty bit {b}"); }
        eprintln!("[M] Mid_624 64/64 PASS | ops={} ccx={} max_q={}", ms.ops, ms.ccx, ms.max_q.unwrap());

        // 2. CNEG_624 (max_q <= 623):
        let lay = layout_canonical_624();
        let mut cneg_rows = Vec::new();
        emit_cneg_mod_p_624(Q624_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg_rows);
        let cs = cuts::piece_stats(&cneg_rows);
        assert!(cs.max_q.unwrap() < 624);
        assert_eq!(cs.hmr, 0);
        let mut sx2 = xof_seeded(b"q624-cneg-sim");
        let mut sim2 = Simulator::new(624, 65536, &mut sx2);
        pack_u256(&lam, &lay.y, &mut sim2.qubits);
        pack_u256(&u1, &lay.r, &mut sim2.qubits);
        let sig_mask = 0x55aa_33cc_f00f_1234u64;
        sim2.qubits[Q624_BIG4_SIGMA as usize] = sig_mask;
        let init_r: Vec<u64> = lay.r.iter().map(|&q| sim2.qubits[q as usize]).collect();
        let mut st2 = SimExecState::new();
        sim_rows(&mut sim2, &mut st2, &cneg_rows);
        assert_eq!(sim2.phase, 0);
        let gy = unpack_u256(&lay.y, &sim2.qubits);
        for s in 0..64 {
            let want = if ((sig_mask >> s) & 1) != 0 && !lam[s].is_zero() { p - lam[s] } else { lam[s] };
            assert_eq!(gy[s], want, "CNEG_624 mismatch shot {s}");
        }
        for (i, &q) in lay.r.iter().enumerate() { assert_eq!(sim2.qubits[q as usize], init_r[i]); }
        for &q in &lay.clean { assert_eq!(sim2.qubits[q as usize], 0); }
        eprintln!("[M] CNEG_624 64/64 PASS | ops={} ccx={} max_q={}", cs.ops, cs.ccx, cs.max_q.unwrap());

        // 3. All 7 Q=624 seams max_q <= 623:
        for (nm, f) in [
            ("B->I2", emit_seam_b_to_i2_624 as fn(&mut Vec<Row>)),
            ("E1->I4", emit_seam_e1_to_i4_624),
            ("F18->W2", emit_seam_f18_to_w2_624),
            ("Mid->W3", emit_seam_mid_to_w3_624),
            ("Bp->I10", emit_seam_bp_to_i10_624),
            ("E5->I12", emit_seam_e5_to_i12_624),
            ("Fp17->W4", emit_seam_fp17_to_w4_624),
        ] {
            let mut g = Vec::new();
            f(&mut g);
            let gs = cuts::piece_stats(&g);
            assert!(gs.max_q.unwrap() < 624, "seam {nm} max_q >= 624: {:?}", gs.max_q);
            eprintln!("[M] Seam {nm:<9} OK | ops={} hmr={} max_q={}", gs.ops, gs.hmr, gs.max_q.unwrap());
        }
        eprintln!("VERIFY_MID_CNEG_AND_SEAMS_624_PASS");
    }

    /// World's first complete 29-segment `Q = 624` (`max_q == 623` EXACT!) live 3-Simulator verification!
    #[test]
    #[ignore]
    fn verify_whole_circuit_624_3sim() {
        std::thread::Builder::new()
            .name("q624-3sim-main".into())
            .stack_size(32 << 20)
            .spawn(|| {
                let mut scan_slots = Prod624ScanSlots;
                let mut big4_slots = Prod624Big4Slots;
                run_whole_circuit_624_3sim(&mut scan_slots, &mut big4_slots);
            })
            .expect("spawn q624-3sim-main")
            .join()
            .expect("q624-3sim-main panicked");
    }

    /// Fast full 29-segment `Q = 624` (`max_q == 623`) streaming pipeline pricing (NO disk write, NO Sim).
    #[test]
    #[ignore]
    fn bench_q624_full_pipeline_nosim() {
        std::thread::Builder::new()
            .name("q624-nosim-main".into())
            .stack_size(32 << 20)
            .spawn(|| {
                use std::sync::{atomic::Ordering, mpsc};
                let t0 = std::time::Instant::now();
                let threads = std::env::var("POST_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get().min(32)).unwrap_or(8));
                let row_a_cap = resolve_row_a_mbu_cap_624();
                let row_a_clears_first = resolve_row_a_clears_first_624();
                let row_a_loan_cap = resolve_row_a_loan_cap_624();
                let whole_cln_cap = resolve_whole_cln_cap_624();
                let pp_join_merge = resolve_pp_join_merge_624();
                crate::point_add::row_a_post::ROW_A_MBU_CAP.store(row_a_cap, Ordering::Relaxed);
                crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(row_a_clears_first, Ordering::Relaxed);
                crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(row_a_loan_cap, Ordering::Relaxed);
                crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp_join_merge, Ordering::Relaxed);

                let cfg = StreamPostConfig {
                    max_width: TARGET_WIDTH_624, cut_lo: 10_000_000, cut_hi: 12_000_000, threads,
                    run_pre_peephole: true, tight_chunk_width: true, ..StreamPostConfig::default()
                };
                let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
                let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
                let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);

                let mut slots = Prod624ScanSlots;
                let mut big4 = Prod624Big4Slots;
                let (report, alg_stats, row_a_stats, tail_stats, wc_stats, wc2_stats) = std::thread::scope(|sc| {
                    let h_alg = std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(sc, move || {
                        let mut alg = AlgebraSink::new(TARGET_WIDTH_624, |rows: &[Row]| {
                            if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
                        });
                        while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                        let (st, _, _) = alg.finish();
                        drop(tx_rowa);
                        st
                    }).expect("h_alg");

                    let h_rowa = std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(sc, move || {
                        let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_624, |rows: &[Row]| {
                            if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
                        });
                        drop(tx_tail);
                        st
                    }).expect("h_rowa");

                    let h_tail_fold = std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(sc, move || {
                        let mut wc2 = post_pass::WholeCleanupOpSink::new(
                            TARGET_WIDTH_624, post_pass::POST_FOLD_CLEANUP_SCRATCH, whole_cln_cap,
                            |_op: &crate::circuit::Op| {},
                        );
                        let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(|op: &crate::circuit::Op| {
                            wc2.push_op(op);
                        });
                        let (t_st, w_st) = {
                            let mut wc = post_pass::WholeCleanupSink::new(
                                TARGET_WIDTH_624, post_pass::WHOLE_CLEANUP_SCRATCH, whole_cln_cap,
                                |rows: &[Row]| fold.push_rows(rows),
                            );
                            let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| { wc.push_slice(rows); });
                            while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                            (tail_sink.finish(), wc.finish())
                        };
                        let _f_st = fold.finish();
                        (t_st, w_st, wc2.finish())
                    }).expect("h_tail_fold");

                    let report = stream_circuit_624(&mut slots, &mut big4, cfg, |chunk: &[Row]| {
                        if !chunk.is_empty() { tx_alg.send(chunk.to_vec()).expect("tx_alg"); }
                    });
                    drop(tx_alg);
                    let alg_stats = h_alg.join().expect("h_alg");
                    let row_a_stats = h_rowa.join().expect("h_rowa");
                    let (tail_stats, wc_stats, wc2_stats) = h_tail_fold.join().expect("h_tail_fold");
                    (report, alg_stats, row_a_stats, tail_stats, wc_stats, wc2_stats)
                });
                crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
                crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
                crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
                crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);

                let tail_len = post_pass::tail_rows().len() as u64;
                let final_total = wc2_stats.out_ops + tail_len;
                let static_t = wc2_stats.out_ccx + wc2_stats.out_ccz;
                let preset = resolve_scan_preset_624();
                eprintln!("\n=== [M] Q=624 FULL PIPELINE NOSIM ({:.1}s, preset={preset}) ===", t0.elapsed().as_secs_f64());
                for p in &report.pieces {
                    eprintln!("  seg {:<26} raw_ops={:11}", p.name, p.raw_ops);
                }
                eprintln!(
                    "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) -> tail={} -> wc={} (meas={} elig={} simp={}) -> wc2={} (meas={} simp_ccx={} simp_ccz={}) -> FINAL={} (+{} tail)",
                    report.post.raw_ops, report.post.post_ops, alg_stats.out_rows, row_a_stats.out_rows,
                    row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
                    tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1, wc_stats.simpler_ccx,
                    wc2_stats.out_ops, wc2_stats.measurements, wc2_stats.simpler_ccx, wc2_stats.simpler_ccz,
                    final_total, tail_len
                );
                eprintln!(
                    "  FINAL_624Q: ops={} (margin_to_4B={:+}) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
                    final_total, 4_000_000_000i64 - final_total as i64, static_t, wc2_stats.out_ccx, wc2_stats.out_ccz,
                    624u128 * (static_t as u128), wc2_stats.out_hmr, wc2_stats.max_q + 1, wc2_stats.max_q, wc2_stats.max_bit, wc2_stats.depth
                );
                assert_eq!(wc2_stats.max_q, 623, "max_q must be exact 623 (Q=624)!");
                assert!(wc2_stats.max_bit <= 65534, "max_bit > 65534!");
                assert_eq!(wc2_stats.depth, 0, "depth != 0!");
                eprintln!("BENCH_Q624_FULL_PIPELINE_NOSIM_PASS");
            })
            .expect("spawn q624-nosim-main")
            .join()
            .expect("q624-nosim-main panicked");
    }
}
