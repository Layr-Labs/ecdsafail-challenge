//! Whole-circuit `Q = 624 + extra` (`extra = 4 => Q = 628, e_walk = 15, e_big = 14`;
//! `extra = 3 => Q = 627, e_walk = 16, e_big = 15`) `Sym-(128, 128)` integration.
//!
//! All 4 Walks (`W1..W4`) and all 4 Big-4 cores (`I2, I4, I10, I12`) + `Patch0` + `Mid` + `Patch15`
//! execute 100% verbatim on `0..624`, while the `extra` extra kept operand bits are parked untouched
//! on `624..624+extra`. Only the 8 scans run with reduced search exponents (`e_walk = 19 - extra`,
//! `e_big = 18 - extra`), cutting total scan cost by ~10-16x at `Q = 628`.

#![allow(dead_code)]

use super::algebra;
use super::big4;
use super::bigscan_e1_fp17_626;
use super::bigscan_e5_626;
use super::bigscan_f18_626;
use super::cuts_624_wire::{
    emit_cneg_mod_p_624, emit_mid_u1_to_zdiff_624, layout_canonical_624, wired_i10_624,
    wired_i12_624, wired_i2_624, wired_i4_624, Q624_BIG4_SIGMA,
};
use super::cuts_big4_wire::{BIT0_ITEM10, BIT0_ITEM12, BIT0_ITEM2, BIT0_ITEM4};
use super::cuts_626_wire::{
    prepare_patch15_626, E1_ERASE_BITS_626, E5_ERASE_BITS_626, F18_ERASE_BITS_626,
    FP17_ERASE_BITS_626,
};
use super::cuts_628_wire::{
    decode_patch0_and_patch15_626, transform_patch0_628, PieceStreamMetric, StreamCircuitReport,
};
use super::cuts_walkscans_e19::{self, WsExchangeCfg};
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::walkpair_k5::{
    self, emit_w1_sym128_walk_624, emit_w2_k5_e19_624_from_erased, emit_w3_k5_e19_624_from_erased,
    emit_w4_k5_e19_624_from_erased, uncompute_patch0_carries_977, SIG_LANE_624, V_LANES_E19_624,
    W1_ENTRY_HMR_E19_626, W2_ENTRY_HMR_E19_626, W3_ENTRY_HMR_E19_626, W4_ENTRY_HMR_E19_626,
};
use super::{row_to_op, Row, NONE};

pub const DEFAULT_EXTRA_SYM: usize = 11; // Q = 635 (e_walk = 8, e_big = 7)
pub const HARD_OP_CAP_SYM: u64 = 3_999_500_000;

/// Emit exact 3-CX swap chain reconciling a permutation of `0..width` (`src[i] -> dst[i]`).
pub fn emit_lane_permutation_w(width: usize, src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    assert!(width <= 640);
    let mut seen_s = [false; 640];
    let mut seen_d = [false; 640];
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!((s as usize) < width && (d as usize) < width, "perm wire out of bounds");
        assert!(!seen_s[s as usize], "duplicate src wire {s}");
        assert!(!seen_d[d as usize], "duplicate dst wire {d}");
        seen_s[s as usize] = true;
        seen_d[d as usize] = true;
    }
    let mut loc = [0u16; 640];
    let mut who = [0u16; 640];
    for q in 0..width {
        loc[q] = q as u16;
        who[q] = q as u16;
    }
    for (&s, &d) in src.iter().zip(dst.iter()) {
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

fn emit_swap_pair(a: u16, b: u16, out: &mut Vec<Row>) {
    if a != b {
        out.push([8, a, b, NONE]);
        out.push([8, b, a, NONE]);
        out.push([8, a, b, NONE]);
    }
}

// ===========================================================================
// Generalized `Q = 624 + extra` (`extra in 0..=4`) Seam Emitters
// ===========================================================================

/// Walk 1 entry at `Q = 624 + extra`: uncompute Patch(0) carries, park `w[237..237+extra]`
/// onto `624..624+extra`, erase ONLY `w[237+extra..256]` (`e_walk` bits), then run verbatim `W1_624`.
pub fn emit_w1_sym_extra(e: &mut walkpair_k5::Emit, cfg: walkpair_k5::WalkConfig, extra: usize) {
    assert!(extra <= 12);
    let w256: Vec<u16> = (256..512).collect();
    let carries15: Vec<u16> = (532..547).collect();
    let tmp15: Vec<u16> = (516..531).collect();
    uncompute_patch0_carries_977(e, &w256, &carries15, &tmp15);
    for j in 0..extra as u16 {
        let a = 493 + j;
        let b = 624 + j;
        e.cx(a, b);
        e.cx(b, a);
        e.cx(a, b);
    }
    for &(q, b) in &W1_ENTRY_HMR_E19_626[extra..19] {
        e.hmr(q, b);
    }
    e.x(V_LANES_E19_624[0]);
    emit_w1_sym128_walk_624(e, cfg);
}

/// Seam `Scan B -> I2`: erase `r_1[110+extra..128]`, park `r_1[110..110+extra]` on `624..624+extra`.
pub fn emit_seam_b_to_i2_sym(extra: usize, out: &mut Vec<Row>) {
    let width = 624 + extra;
    for (j, &b) in E1_ERASE_BITS_626[extra..18].iter().enumerate() {
        out.push([12, (110 + extra + j) as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495 + extra);
    let mut dst = Vec::with_capacity(495 + extra);
    src.extend_from_slice(&V_LANES_E19_624);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    src.extend(624..624 + extra as u16);
    src.extend_from_slice(&cuts_walkscans_e19::B_OUT_LANES_626[extra..19]);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.extend(110..110 + extra as u16);
    dst.extend(624..624 + extra as u16);
    src.push(SIG_LANE_624);
    dst.push(Q624_BIG4_SIGMA);
    emit_lane_permutation_w(width, &src, &dst, out);
}

/// Seam `E1 -> I4`: erase `|v_1|[110+extra..128]`, park `|v_1|[110..110+extra]` on `624..624+extra`.
pub fn emit_seam_e1_to_i4_sym(extra: usize, out: &mut Vec<Row>) {
    let width = 624 + extra;
    let e_big = 18 - extra;
    for (j, &b) in F18_ERASE_BITS_626[extra..18].iter().enumerate() {
        out.push([12, (110 + extra + j) as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495 + extra);
    let mut dst = Vec::with_capacity(495 + extra);
    src.extend(512..622u16);
    src.extend(624..624 + extra as u16);
    src.extend(128..128 + e_big as u16);
    dst.extend(0..128u16);
    src.extend(256..512u16);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.extend(110..110 + extra as u16);
    dst.extend(624..624 + extra as u16);
    src.push(Q624_BIG4_SIGMA);
    dst.push(Q624_BIG4_SIGMA);
    emit_lane_permutation_w(width, &src, &dst, out);
}

/// Seam `F18 -> W2`: erase `lam[237+extra..256]`, park `lam[237..237+extra]` on `624..624+extra`.
pub fn emit_seam_f18_to_w2_sym(extra: usize, out: &mut Vec<Row>) {
    let width = 624 + extra;
    let e_big = 18 - extra;
    for &(q, b) in &W2_ENTRY_HMR_E19_626[extra..19] {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494 + extra);
    let mut dst = Vec::with_capacity(494 + extra);
    src.extend(0..128u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    dst.extend(256..493u16);
    src.extend(493..493 + extra as u16);
    dst.extend(624..624 + extra as u16);
    src.extend(512..622u16);
    src.extend(624..624 + extra as u16);
    src.extend(128..128 + e_big as u16);
    dst.extend_from_slice(&V_LANES_E19_624);
    src.push(Q624_BIG4_SIGMA);
    dst.push(SIG_LANE_624);
    emit_lane_permutation_w(width, &src, &dst, out);
}

/// Unpark `624..624+extra` back into `493..493+extra` after `Scan I` or `Scan I'`.
pub fn emit_unpark_walk_hi(extra: usize, out: &mut Vec<Row>) {
    for j in 0..extra as u16 {
        emit_swap_pair(624 + j, 493 + j, out);
    }
}

/// Seam `Mid -> W3`: park `lam[237..237+extra]` onto `624..624+extra`, erase `lam[237+extra..256]`.
pub fn emit_seam_mid_to_w3_sym(extra: usize, out: &mut Vec<Row>) {
    for j in 0..extra as u16 {
        emit_swap_pair(493 + j, 624 + j, out);
    }
    for &(q, b) in &W3_ENTRY_HMR_E19_626[extra..19] {
        out.push([12, q, b, NONE]);
    }
}

/// Seam `Scan B' -> I10`: erase `|v_3|[110+extra..128]`, park `|v_3|[110..110+extra]` on `624..624+extra`.
pub fn emit_seam_bp_to_i10_sym(extra: usize, out: &mut Vec<Row>) {
    let width = 624 + extra;
    for (j, &b) in E5_ERASE_BITS_626[extra..18].iter().enumerate() {
        out.push([12, V_LANES_E19_624[110 + extra + j], b, NONE]);
    }
    let mut src = Vec::with_capacity(495 + extra);
    let mut dst = Vec::with_capacity(495 + extra);
    src.extend(0..128u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    src.extend(624..624 + extra as u16);
    src.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626[extra..19]);
    dst.extend(256..512u16);
    src.extend_from_slice(&V_LANES_E19_624[0..110]);
    dst.extend(512..622u16);
    src.extend_from_slice(&V_LANES_E19_624[110..110 + extra]);
    dst.extend(624..624 + extra as u16);
    src.push(SIG_LANE_624);
    dst.push(Q624_BIG4_SIGMA);
    emit_lane_permutation_w(width, &src, &dst, out);
}

/// Seam `E5 -> I12`: erase `r_3[110+extra..128]`, park `r_3[110..110+extra]` on `624..624+extra`.
pub fn emit_seam_e5_to_i12_sym(extra: usize, out: &mut Vec<Row>) {
    let width = 624 + extra;
    let e_big = 18 - extra;
    for (j, &b) in FP17_ERASE_BITS_626[extra..18].iter().enumerate() {
        out.push([12, (110 + extra + j) as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495 + extra);
    let mut dst = Vec::with_capacity(495 + extra);
    src.extend(512..622u16);
    src.extend(624..624 + extra as u16);
    src.extend(128..128 + e_big as u16);
    dst.extend(0..128u16);
    src.extend(256..512u16);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.extend(110..110 + extra as u16);
    dst.extend(624..624 + extra as u16);
    src.push(Q624_BIG4_SIGMA);
    dst.push(Q624_BIG4_SIGMA);
    emit_lane_permutation_w(width, &src, &dst, out);
}

/// Seam `Fp17 -> W4`: erase `m[237+extra..256]`, park `m[237..237+extra]` on `624..624+extra`.
pub fn emit_seam_fp17_to_w4_sym(extra: usize, out: &mut Vec<Row>) {
    let width = 624 + extra;
    let e_big = 18 - extra;
    for &(q, b) in &W4_ENTRY_HMR_E19_626[extra..19] {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494 + extra);
    let mut dst = Vec::with_capacity(494 + extra);
    src.extend(512..622u16);
    src.extend(624..624 + extra as u16);
    src.extend(128..128 + e_big as u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    dst.extend(256..493u16);
    src.extend(493..493 + extra as u16);
    dst.extend(624..624 + extra as u16);
    src.extend(0..128u16);
    dst.extend_from_slice(&V_LANES_E19_624);
    src.push(Q624_BIG4_SIGMA);
    dst.push(SIG_LANE_624);
    emit_lane_permutation_w(width, &src, &dst, out);
}

// ===========================================================================
// Streaming Pipeline (`Q = 624 + extra`, default `Q = 628`)
// ===========================================================================

pub fn resolve_extra_sym() -> usize {
    std::env::var("Q628_EXTRA")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&e| e <= 12)
        .unwrap_or(DEFAULT_EXTRA_SYM)
}

pub fn resolve_scan_mbu_sym() -> bool {
    std::env::var("Q628_SCAN_MBU")
        .ok()
        .map(|s| s == "1" || s.eq_ignore_ascii_case("true"))
        .unwrap_or(true)
}

pub fn resolve_big4_q640_sym() -> bool {
    std::env::var("Q628_BIG4_Q640")
        .ok()
        .map(|s| !(s == "0" || s.eq_ignore_ascii_case("false")))
        .unwrap_or(true)
}

pub fn resolve_walk_cfg_sym() -> walkpair_k5::WalkConfig {
    walkpair_k5::WalkConfig {
        k_fast_w1: 99,
        k_fast_w2: 99,
        ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
    }
}

pub fn stream_circuit_sym<F: FnMut(&[Row])>(
    extra: usize,
    scan_mbu: bool,
    big4_q640: bool,
    cfg: StreamPostConfig,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    let width = 624 + extra;
    let e_walk = 19 - extra;
    let e_big = 18 - extra;
    assert_eq!(cfg.max_width, width);

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    post_pass::set_pp_ops_flags(true, false, false, false, false, false, false);
    post_pass::set_pp_peep_allow_ctrlxx_half(true);

    let walk_cfg = resolve_walk_cfg_sym();
    let lay = layout_canonical_624();
    let walk_clean_130: Vec<u16> = (128..256u16).chain([499u16, 500]).collect();
    let mid_clean: Vec<u16> = (512..width as u16).collect();
    let w2_exit_clean_131: Vec<u16> = (493..624u16).collect();
    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(30);
    let mut raw_seen = 0usize;

    let (si_ex, sbp_ex, sip_ex, e1_m, fp17_m, f18_m, e5_m) = if scan_mbu {
        (
            WsExchangeCfg { mcx_mbu_cap: 13, mcx_mbu_slices: 8192, add_gidney_levels: 14, add_mbu_slices: 8192 },
            WsExchangeCfg { mcx_mbu_cap: 20, mcx_mbu_slices: 8192, add_gidney_levels: 21, add_mbu_slices: 8192 },
            WsExchangeCfg { mcx_mbu_cap: 14, mcx_mbu_slices: 8192, add_gidney_levels: 15, add_mbu_slices: 8192 },
            (25, 8192, 26, 8192),
            (25, 8192, 26, 8192),
            (24, 8192, 25, 8192),
            (19, 8192, 20, 8192),
        )
    } else {
        (
            WsExchangeCfg::PURE_NCT,
            WsExchangeCfg::PURE_NCT,
            WsExchangeCfg::PURE_NCT,
            (0, 0, 0, 0),
            (0, 0, 0, 0),
            (0, 0, 0, 0),
            (0, 0, 0, 0),
        )
    };

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(width);
            sp.push_slice(&rows);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: width });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(width);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: width });
        }};
    }

    // 1. Patch(0)
    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    // 2. Walk 1 (verbatim 0..624 + extra parked on 624..width)
    push_stream!("seg01_Walk1", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, width);
        emit_w1_sym_extra(&mut e, walk_cfg, extra);
    });
    sp.emit_clean_zero_hints(&walk_clean_130);
    // 3. Scan B (e_walk=15 has 16x fewer candidates than e_walk=19: l_blk=768, w_dg=44 keeps joint_b MBU)
    push_stream!("seg02_ScanB", |emit: &mut dyn FnMut(Row)| {
        let (l_blk, w_dg) = if e_walk <= 12 { (512, 46) } else if e_walk <= 16 { (512, 46) } else { (640, 46) };
        cuts_walkscans_e19::emit_b_ewalk_sym128_ex(emit, e_walk, l_blk, 32, 41, w_dg, false, false);
    });
    // 4. Seam B -> I2 + I2 + CNEG
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_b_to_i2_sym(extra, &mut g);
        push_vec!("seg03_Seam_B_to_I2", g);
    }
    sp.emit_clean_zero_hints(&lay.clean);
    {
        let i2 = if big4_q640 {
            big4::emit_mul_624_q640(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM2)
        } else {
            wired_i2_624().0
        };
        push_vec!("seg04_ITEM2", i2);
        sp.emit_clean_zero_hints(&lay.clean);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_624(Q624_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        push_vec!("seg05_CNEG_I2", cneg);
        sp.emit_clean_zero_hints(&lay.clean);
    }
    // 5. E1ScanD (e_big=14 has 16x fewer candidates than e_big=18 -> trim b_in/top_w by 4 bits at equal FP margin)
    let (big_b_in, big_top_w) = (42, 34);
    push_stream!("seg06_E1ScanD", |emit: &mut dyn FnMut(Row)| {
        bigscan_e1_fp17_626::emit_e1_scan_d_ebig_ex(emit, e_big, true, 42, 56, 12, big_b_in, big_top_w, e1_m.0, e1_m.1, e1_m.2, e1_m.3);
    });
    // 6. Seam E1 -> I4 + I4
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e1_to_i4_sym(extra, &mut g);
        push_vec!("seg07_Seam_E1_to_I4", g);
    }
    sp.emit_clean_zero_hints(&lay.clean);
    {
        let i4 = if big4_q640 {
            big4::emit_div_624_q640(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM4)
        } else {
            wired_i4_624().0
        };
        push_vec!("seg08_ITEM4", i4);
        sp.emit_clean_zero_hints(&lay.clean);
    }
    // 7. F18
    push_stream!("seg09_F18", |emit: &mut dyn FnMut(Row)| {
        bigscan_f18_626::emit_f18_ebig_ex(emit, e_big, 41, 58, 13, 32, big_b_in, big_top_w, f18_m.0, f18_m.1, f18_m.2, f18_m.3);
    });
    // 8. Seam F18 -> W2 + W2 + Scan I + unpark
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_f18_to_w2_sym(extra, &mut g);
        push_vec!("seg10_Seam_F18_to_W2", g);
    }
    sp.emit_clean_zero_hints(&walk_clean_130);
    push_stream!("seg11_Walk2", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, width);
        emit_w2_k5_e19_624_from_erased(&mut e, walk_cfg);
    });
    sp.emit_clean_zero_hints(&w2_exit_clean_131);
    push_stream!("seg12_ScanI", |emit: &mut dyn FnMut(Row)| {
        let (b_in, top_w) = (43, 33);
        cuts_walkscans_e19::emit_i_ewalk_ex(emit, e_walk, 39, 58, b_in, top_w, si_ex);
    });
    {
        let mut g = Vec::with_capacity(16);
        emit_unpark_walk_hi(extra, &mut g);
        if !g.is_empty() { push_vec!("seg12b_Unpark_ScanI", g); }
    }
    sp.emit_clean_zero_hints(&mid_clean);
    // 9. Mid + Seam Mid -> W3
    push_stream!("seg13_Mid", |emit: &mut dyn FnMut(Row)| {
        emit_mid_u1_to_zdiff_624(emit);
    });
    sp.emit_clean_zero_hints(&mid_clean);
    {
        let mut g = Vec::with_capacity(48);
        emit_seam_mid_to_w3_sym(extra, &mut g);
        push_vec!("seg14_Seam_Mid_to_W3", g);
    }
    sp.emit_clean_zero_hints(&w2_exit_clean_131);
    // 10. Walk 3 + Scan B'
    push_stream!("seg15_Walk3", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, width);
        emit_w3_k5_e19_624_from_erased(&mut e, walk_cfg);
    });
    sp.emit_clean_zero_hints(&walk_clean_130);
    push_stream!("seg16_ScanBp", |emit: &mut dyn FnMut(Row)| {
        let (b_in, top_w) = (44, 33);
        cuts_walkscans_e19::emit_bp_ewalk_sym128_ex(emit, e_walk, 40, 62, b_in, top_w, sbp_ex);
    });
    // 11. Seam B' -> I10 + I10
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_bp_to_i10_sym(extra, &mut g);
        push_vec!("seg17_Seam_Bp_to_I10", g);
    }
    sp.emit_clean_zero_hints(&lay.clean);
    {
        let i10 = if big4_q640 {
            big4::emit_mul_624_q640(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM10)
        } else {
            wired_i10_624().0
        };
        push_vec!("seg18_ITEM10", i10);
        sp.emit_clean_zero_hints(&lay.clean);
    }
    // 12. E5ScanDp
    push_stream!("seg19_E5ScanDp", |emit: &mut dyn FnMut(Row)| {
        bigscan_e5_626::emit_e5_scan_dp_ebig_ex(emit, e_big, 41, 32, big_b_in, big_top_w, e5_m.0, e5_m.1, e5_m.2, e5_m.3);
    });
    // 13. Seam E5 -> I12 + I12 + X(622)+CNEG+X(622)
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e5_to_i12_sym(extra, &mut g);
        push_vec!("seg20_Seam_E5_to_I12", g);
    }
    sp.emit_clean_zero_hints(&lay.clean);
    {
        let i12 = if big4_q640 {
            big4::emit_div_624_q640(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM12)
        } else {
            wired_i12_624().0
        };
        push_vec!("seg21_ITEM12", i12);
        sp.emit_clean_zero_hints(&lay.clean);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q624_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_624(Q624_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        cneg.push([6, Q624_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12", cneg);
        sp.emit_clean_zero_hints(&lay.clean);
    }
    // 14. Fp17
    push_stream!("seg23_Fp17", |emit: &mut dyn FnMut(Row)| {
        bigscan_e1_fp17_626::emit_fp17_ebig_ex(emit, e_big, true, 42, 56, 12, big_b_in, big_top_w, fp17_m.0, fp17_m.1, fp17_m.2, fp17_m.3);
    });
    // 15. Seam Fp17 -> W4 + W4 + Scan I' + unpark
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_fp17_to_w4_sym(extra, &mut g);
        push_vec!("seg24_Seam_Fp17_to_W4", g);
    }
    sp.emit_clean_zero_hints(&walk_clean_130);
    push_stream!("seg25_Walk4", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, width);
        emit_w4_k5_e19_624_from_erased(&mut e, walk_cfg);
    });
    sp.emit_clean_zero_hints(&w2_exit_clean_131);
    push_stream!("seg26_ScanIp", |emit: &mut dyn FnMut(Row)| {
        let (b_in, top_w) = (41, 34);
        cuts_walkscans_e19::emit_ip_ewalk_ex_mb(emit, e_walk, 41, b_in, 64, top_w, sip_ex);
    });
    {
        let mut g = Vec::with_capacity(16);
        emit_unpark_walk_hi(extra, &mut g);
        if !g.is_empty() { push_vec!("seg26b_Unpark_ScanIp", g); }
    }
    sp.emit_clean_zero_hints(&mid_clean);
    // 16. Patch(15)[1053..]
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15", p15);
    }

    let post = sp.finish();
    let saved_no_join = crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.load(Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    post_pass::set_pp_peep_allow_ctrlxx_half(false);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(saved_no_join, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);

    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < width as u16, "stream_circuit_sym: post max_q={} >= {width}", post.max_q);
    assert!(post.max_bit <= 65534, "stream_circuit_sym: post max_bit={} > 65534", post.max_bit);
    StreamCircuitReport { post, pieces, use_r2_spare: false, use_r3_spare: false }
}

fn configure_post_flags_sym() {
    use std::sync::atomic::Ordering;
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(50_000_000, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(u64::MAX, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_KEEP_ZERO_HINTS.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
    post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::JOIN_MERGE_LIMIT.store(u64::MAX, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_NO_FENCE.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_COMP_CLEAR.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_LIVE_CLEAR.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_SWAP_CLEAR.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_SAME_TARGET_LOAN.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_LOAN_MAX_DEPTH.store(1, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_DAG_EQUAL.store(true, Ordering::Relaxed);
    post_pass::WC_ALLOW_DEEP.store(true, Ordering::Relaxed);
    post_pass::WC_SET_HIST.store(true, Ordering::Relaxed);
    post_pass::WC_COMP_CLEAR.store(true, Ordering::Relaxed);
}

fn reset_post_flags_sym() {
    use std::sync::atomic::Ordering;
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_KEEP_ZERO_HINTS.store(false, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::JOIN_MERGE_LIMIT.store(5_000_000, Ordering::Relaxed);
    post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_NO_FENCE.store(false, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_COMP_CLEAR.store(false, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_LIVE_CLEAR.store(false, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_SWAP_CLEAR.store(false, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_SAME_TARGET_LOAN.store(false, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_LOAN_MAX_DEPTH.store(1, Ordering::Relaxed);
    crate::point_add::row_a_post::TX_DAG_EQUAL.store(false, Ordering::Relaxed);
    post_pass::WC_ALLOW_DEEP.store(false, Ordering::Relaxed);
    post_pass::WC_SET_HIST.store(false, Ordering::Relaxed);
    post_pass::WC_COMP_CLEAR.store(false, Ordering::Relaxed);
}

fn run_algebra_stage_sym<F: FnMut(&[Row])>(
    rx_alg: std::sync::mpsc::Receiver<Vec<Row>>,
    mut sink: F,
) -> algebra::Stats {
    const ALG_BLOCK: usize = 1 << 18;
    let mut reduce: Option<algebra::Reduce> = None;
    let mut buf: Vec<Row> = Vec::with_capacity(ALG_BLOCK);
    let mut out: Vec<Row> = Vec::with_capacity(ALG_BLOCK);
    let flush = |buf: &mut Vec<Row>, out: &mut Vec<Row>, reduce: &mut Option<algebra::Reduce>, sink: &mut F| {
        if buf.is_empty() { return; }
        if reduce.is_none() {
            let mut reg_q = Vec::with_capacity(512);
            for &[k, _r, t, _] in buf.iter().take(2000) {
                if k == 2 { reg_q.push(t as usize); }
            }
            assert_eq!(reg_q.len(), 512);
            *reduce = Some(algebra::Reduce::new(&reg_q));
        }
        reduce.as_mut().unwrap().block(buf, out);
        buf.clear();
        if !out.is_empty() { sink(out); }
    };
    while let Ok(chunk) = rx_alg.recv() {
        if chunk.is_empty() { continue; }
        if chunk[0][0] == 1 && chunk[0][1] >= 0xF000 {
            flush(&mut buf, &mut out, &mut reduce, &mut sink);
            sink(&chunk);
            continue;
        }
        let mut off = 0usize;
        while off < chunk.len() {
            let take = (ALG_BLOCK - buf.len()).min(chunk.len() - off);
            buf.extend_from_slice(&chunk[off..off + take]);
            off += take;
            if buf.len() == ALG_BLOCK { flush(&mut buf, &mut out, &mut reduce, &mut sink); }
        }
    }
    flush(&mut buf, &mut out, &mut reduce, &mut sink);
    let r = reduce.expect("run_algebra_stage_sym: empty stream");
    r.finish();
    r.stats
}

fn run_post_fold_mbu_stage_sym<F: FnMut(&crate::circuit::Op)>(
    width: usize,
    rx_rows: std::sync::mpsc::Receiver<Vec<Row>>,
    mut sink: F,
) -> crate::point_add::row_a_post::almond_post::Stats {
    use crate::point_add::row_a_post::{almond_post::OpFoldSink, cleanup, ROW_A_BLOCK};
    use std::sync::mpsc;
    let mut buf: Vec<Row> = Vec::with_capacity(ROW_A_BLOCK);
    let mut declared: Option<Vec<usize>> = None;
    let mut first_blocks: Vec<Vec<Row>> = Vec::new();
    let extract_dec = |rows: &[Row]| -> Vec<usize> {
        let mut dec = Vec::with_capacity(512);
        for &[k, _, t, _] in rows.iter().take(2000) {
            if k == 2 { dec.push(t as usize); }
        }
        dec.sort_unstable();
        dec.dedup();
        assert_eq!(dec.len(), 512);
        dec
    };
    while let Ok(chunk) = rx_rows.recv() {
        let mut off = 0usize;
        while off < chunk.len() {
            let take = (ROW_A_BLOCK - buf.len()).min(chunk.len() - off);
            buf.extend_from_slice(&chunk[off..off + take]);
            off += take;
            if buf.len() == ROW_A_BLOCK {
                let blk = std::mem::replace(&mut buf, Vec::with_capacity(ROW_A_BLOCK));
                if declared.is_none() { declared = Some(extract_dec(&blk)); }
                first_blocks.push(blk);
            }
        }
        if declared.is_some() { break; }
    }
    if declared.is_none() {
        declared = Some(extract_dec(&buf));
        first_blocks.push(std::mem::take(&mut buf));
    }
    let dec = declared.unwrap();
    let (tx_b, rx_b) = mpsc::sync_channel::<Vec<Row>>(16);
    let mut cas = OpFoldSink::new_cascade_only(
        |op: &crate::circuit::Op| {
            assert!(op.kind != crate::circuit::OperationType::Register || op.r_target.0 < 0xF000);
            sink(op);
        },
        true,
    );
    let mut wc = post_pass::WholeCleanupSink::new(
        width,
        post_pass::POST_FOLD_WC_SCRATCH,
        u64::MAX,
        |rs: &[Row]| cas.push_rows(rs),
    )
    .with_strip_zero_hints(true);

    let _ = std::thread::scope(|sc| {
        let h_feed = std::thread::Builder::new()
            .name("sym-post-feed".into())
            .stack_size(8 << 20)
            .spawn_scoped(sc, move || {
                for blk in first_blocks { tx_b.send(blk).expect("tx_b"); }
                while let Ok(chunk) = rx_rows.recv() {
                    let mut off = 0usize;
                    while off < chunk.len() {
                        let take = (ROW_A_BLOCK - buf.len()).min(chunk.len() - off);
                        buf.extend_from_slice(&chunk[off..off + take]);
                        off += take;
                        if buf.len() == ROW_A_BLOCK {
                            tx_b.send(std::mem::replace(&mut buf, Vec::with_capacity(ROW_A_BLOCK))).expect("tx_b");
                        }
                    }
                }
                if !buf.is_empty() { tx_b.send(buf).expect("tx_b final"); }
                drop(tx_b);
            })
            .expect("spawn sym-post-feed");
        let res = cleanup::run_cleanup_pipelined(
            rx_b, &dec, 50_000_000, width, 4_200_000_000, post_pass::POST_FOLD_CLN1_SCRATCH, true,
            |rs: &[Row]| wc.push_slice(rs),
        );
        h_feed.join().expect("h_feed");
        res
    });
    let _ = wc.finish();
    cas.finish()
}

pub struct SymPipelineOut {
    pub report: StreamCircuitReport,
    pub alg: algebra::Stats,
    pub row_a: crate::point_add::row_a_post::RowAChainStats,
    pub fold: crate::point_add::row_a_post::almond_post::Stats,
    pub width: usize,
    pub b65532_touched: usize,
}

pub fn run_sym_pipeline_to_ops<FOps>(
    extra: usize,
    scan_mbu: bool,
    big4_q640: bool,
    check_b65532: bool,
    mut on_ops_batch: FOps,
) -> SymPipelineOut
where
    FOps: FnMut(Vec<crate::circuit::Op>) + Send,
{
    use std::sync::mpsc;
    let width = 624 + extra;
    let threads = std::env::var("POST_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or_else(|| std::thread::available_parallelism().map(|n| n.get().clamp(4, 8)).unwrap_or(4));
    configure_post_flags_sym();
    let cfg = StreamPostConfig {
        max_width: width,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: std::env::var_os("POST_LOG").is_some(),
        ..StreamPostConfig::default()
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(32);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(32);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(32);
    let (tx_fold, rx_fold) = mpsc::sync_channel::<Vec<Row>>(64);
    let (tx_post, rx_post) = mpsc::sync_channel::<Vec<Row>>(256);
    let mut b65532_touched = 0usize;

    let (report, alg, row_a, fold) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new().name("sym-alg".into()).stack_size(16 << 20).spawn_scoped(sc, move || {
            let st = run_algebra_stage_sym(rx_alg, |rows: &[Row]| {
                if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
            });
            drop(tx_rowa);
            st
        }).expect("h_alg");

        let h_rowa = std::thread::Builder::new().name("sym-rowa".into()).stack_size(16 << 20).spawn_scoped(sc, move || {
            let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, width, |rows: &[Row]| {
                if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
            });
            drop(tx_tail);
            st
        }).expect("h_rowa");

        let h_tail = std::thread::Builder::new().name("sym-tail".into()).stack_size(16 << 20).spawn_scoped(sc, move || {
            let mut tail_sink = TailSchnSwpSink::new(4_000_000, 12, |rows: &[Row]| {
                for sub in rows.chunks(262_144) { tx_fold.send(sub.to_vec()).expect("tx_fold"); }
            });
            while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
            let _ = tail_sink.finish();
            drop(tx_fold);
        }).expect("h_tail");

        let h_fold = std::thread::Builder::new().name("sym-fold".into()).stack_size(16 << 20).spawn_scoped(sc, move || {
            let mut row_buf: Vec<Row> = Vec::with_capacity(65_536);
            {
                let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_custom(
                    |op: &crate::circuit::Op| {
                        row_buf.push(super::op_to_row(op));
                        if row_buf.len() >= 65_536 {
                            tx_post.send(std::mem::replace(&mut row_buf, Vec::with_capacity(65_536))).expect("tx_post");
                        }
                    },
                    false, true, true, true,
                );
                let mut wc = post_pass::WholeCleanupSink::new(
                    width, post_pass::WHOLE_CLEANUP_SCRATCH, u64::MAX,
                    |rows: &[Row]| fold.push_rows(rows),
                );
                while let Ok(chunk) = rx_fold.recv() { wc.push_slice(&chunk); }
                let _ = wc.finish();
                let _ = fold.finish();
                if !row_buf.is_empty() { tx_post.send(row_buf).expect("tx_post final"); }
            }
            drop(tx_post);
        }).expect("h_fold");

        let h_post = std::thread::Builder::new().name("sym-post".into()).stack_size(16 << 20).spawn_scoped(sc, move || {
            let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
            let fst = run_post_fold_mbu_stage_sym(width, rx_post, |op: &crate::circuit::Op| {
                op_buf.push(*op);
                if op_buf.len() >= 65_536 {
                    on_ops_batch(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536)));
                }
            });
            if !op_buf.is_empty() { on_ops_batch(op_buf); }
            fst
        }).expect("h_post");

        let report = stream_circuit_sym(extra, scan_mbu, big4_q640, cfg, |chunk: &[Row]| {
            if check_b65532 {
                for &r in chunk { if r.contains(&65532) { b65532_touched += 1; } }
            }
            if !chunk.is_empty() { tx_alg.send(chunk.to_vec()).expect("tx_alg"); }
        });
        drop(tx_alg);
        let alg = h_alg.join().expect("h_alg");
        let row_a = h_rowa.join().expect("h_rowa");
        h_tail.join().expect("h_tail");
        h_fold.join().expect("h_fold");
        let fold = h_post.join().expect("h_post");
        (report, alg, row_a, fold)
    });
    reset_post_flags_sym();
    SymPipelineOut { report, alg, row_a, fold, width, b65532_touched }
}

pub fn build_sym_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats) {
    let extra = resolve_extra_sym();
    let scan_mbu = resolve_scan_mbu_sym();
    let big4_q640 = resolve_big4_q640_sym();
    std::thread::Builder::new()
        .name("sym-prod-main".into())
        .stack_size(32 << 20)
        .spawn(move || {
            use std::sync::mpsc;
            let t0 = std::time::Instant::now();
            let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(16);
            let out = std::thread::scope(|sc| {
                let h_writer = std::thread::Builder::new()
                    .name("sym-prod-writer".into())
                    .stack_size(16 << 20)
                    .spawn_scoped(sc, move || {
                        let mut writer = crate::ops_io::OpsWriter::create_default().expect("OpsWriter::create_default");
                        while let Ok(ops) = rx_ops.recv() {
                            for op in &ops { writer.push(op).expect("OpsWriter::push"); }
                        }
                        for &r in &post_pass::tail_rows() {
                            writer.push(&row_to_op(r)).expect("OpsWriter::push tail");
                        }
                        writer.finish().expect("OpsWriter::finish");
                    })
                    .expect("h_writer");
                let out = run_sym_pipeline_to_ops(extra, scan_mbu, big4_q640, false, move |batch| {
                    tx_ops.send(batch).expect("tx_ops");
                });
                h_writer.join().expect("h_writer");
                out
            });
            let tail_len = post_pass::tail_rows().len() as u64;
            let final_total = out.fold.out_ops + tail_len;
            let static_t = out.fold.out_ccx + out.fold.out_ccz;
            eprintln!(
                "\n=== BUILD_Q{}_SYM COMPLETE ({:.2}s, extra={}, scan_mbu={}, big4_q640={}) ===",
                out.width, t0.elapsed().as_secs_f64(), extra, scan_mbu, big4_q640
            );
            for p in &out.report.pieces {
                eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
            }
            eprintln!(
                "  FINAL Q={}: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | max_q={} | max_bit={} | depth={}",
                out.width, final_total, tail_len, static_t, out.fold.out_ccx, out.fold.out_ccz,
                (out.width as u128) * (static_t as u128),
                out.fold.out_hmr, out.fold.max_q, out.fold.max_bit, out.fold.depth
            );
            assert!(out.fold.max_q < out.width as u16, "max_q={} >= {}", out.fold.max_q, out.width);
            assert!(out.fold.max_bit <= 65534);
            assert_eq!(out.fold.depth, 0);
            assert!(final_total <= HARD_OP_CAP_SYM);
            (out.report, out.alg)
        })
        .expect("spawn sym-prod-main")
        .join()
        .expect("sym-prod-main panicked")
}

/// Live 3-Simulator whole-circuit verification (`Sim A` 64/64 EC, `Sim B` b768=0 identity,
/// `Sim C` b768=0xaaaa mixed) + 1-bit phase-poison negative control (`Sim P` drops one Z_c repay!).
pub fn run_whole_circuit_sym_3sim(extra: usize, scan_mbu: bool, big4_q640: bool) {
    use crate::circuit::{BitId, OperationType, QubitId};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use quantum_ecc::eval_stream::generate_test_points;
    use sha3::{digest::{ExtendableOutput, Update}, Shake256};
    use std::sync::{mpsc, Arc};
    use std::time::Instant;

    let width = 624 + extra;
    let t0 = Instant::now();
    let mut h0 = Shake256::default();
    h0.update(b"q628-sym-whole-circuit-3sim-v1");
    let mut xof_pts = h0.finalize_xof();
    let pts = Arc::new(generate_test_points(&mut xof_pts, 64, 4));
    let tail_rows = Arc::new(post_pass::tail_rows());

    struct SimOut {
        qubits: Vec<u64>,
        bits: Vec<u64>,
        phase: u64,
        reg_q: [Vec<QubitId>; 2],
        snap_q: Vec<u64>,
        snap_ph: u64,
        b768_injected: bool,
        toffoli_gates: u64,
        poison_dropped: bool,
    }

    let spawn_sim = |tag: &'static [u8],
                     b768_override: Option<u64>,
                     drop_one_zc: bool,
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
                let mut sim = Simulator::new(width, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
                let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
                let mut initialized = false;
                let mut b768_injected = false;
                let mut sim_cond_depth = 0usize;
                let mut sim_rows_seen = 0usize;
                let mut snap_q = vec![0u64; width];
                let mut snap_ph = 0u64;
                let mut poison_dropped = false;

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
                                sim_cond_depth = sim_cond_depth.checked_sub(1).expect("unmatched Pop");
                            }
                        }
                        sim_rows_seen += buf.len();
                        if let Some(pos_push) = pos_b768 {
                            sim.apply_chunk(&mut exec, buf[..pos_push].iter());
                            assert_eq!(sim.bits[768], u64::MAX);
                            snap_q.copy_from_slice(&sim.qubits);
                            snap_ph = sim.phase;
                            if let Some(ov) = b768_override { sim.bits[768] = ov; }
                            sim.apply_chunk(&mut exec, buf[pos_push..].iter());
                            b768_injected = true;
                        } else {
                            sim.apply_chunk(&mut exec, buf.iter());
                        }
                    } else if drop_one_zc && !poison_dropped {
                        if let Some(idx) = buf.iter().position(|op| op.kind == OperationType::Z && op.c_condition != crate::circuit::NO_BIT) {
                            sim.apply_chunk(&mut exec, buf[..idx].iter());
                            sim.apply_chunk(&mut exec, buf[idx + 1..].iter());
                            poison_dropped = true;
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
                    toffoli_gates: sim.stats.toffoli_gates,
                    poison_dropped,
                }
            })
            .expect("spawn sim thread")
    };

    let (tx_sa, rx_sa) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sb, rx_sb) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sc, rx_sc) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sp, rx_sp) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);

    let h_sim_a = spawn_sim(b"q628-3sim-a", None, false, rx_sa, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_b = spawn_sim(b"q628-3sim-b", Some(0u64), false, rx_sb, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_c = spawn_sim(b"q628-3sim-c", Some(0xaaaa_aaaa_aaaa_aaaa_u64), false, rx_sc, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_p = spawn_sim(b"q628-3sim-p", None, true, rx_sp, Arc::clone(&pts), Arc::clone(&tail_rows));

    let out = run_sym_pipeline_to_ops(extra, scan_mbu, big4_q640, true, move |batch| {
        let arc = Arc::new(batch);
        tx_sa.send(Arc::clone(&arc)).expect("tx_sa");
        tx_sb.send(Arc::clone(&arc)).expect("tx_sb");
        tx_sc.send(Arc::clone(&arc)).expect("tx_sc");
        tx_sp.send(arc).expect("tx_sp");
    });

    let sim_a = h_sim_a.join().expect("h_sim_a");
    let sim_b = h_sim_b.join().expect("h_sim_b");
    let sim_c = h_sim_c.join().expect("h_sim_c");
    let sim_p = h_sim_p.join().expect("h_sim_p");
    assert!(sim_a.b768_injected && sim_b.b768_injected && sim_c.b768_injected && sim_p.b768_injected);
    assert!(sim_p.poison_dropped, "poison simulator did not find a Z_c gate to drop!");

    let reg_q = &sim_a.reg_q;
    let mut is_out_q = vec![false; width];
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
    let dirty_bits = |bits: &[u64]| -> [u64; 6] {
        [
            (512..=9_985).fold(0u64, |a, b| a | bits[b]),
            bits[62_550] | bits[62_551],
            (62_552..=63_999).fold(0u64, |a, b| a | bits[b]),
            bits[65_500] | bits[65_501],
            bits[65_532],
            (65_032..=65_534).fold(0u64, |a, b| a | bits[b]),
        ]
    };

    let pm_a = check_ec(&sim_a);
    let ph_err_a = (sim_a.phase & pm_a).count_ones();
    let anc_err_a = (0..width).filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0).count();
    let da = dirty_bits(&sim_a.bits);

    let leak_b_q = (0..width).fold(0u64, |a, q| a | (sim_b.qubits[q] ^ sim_b.snap_q[q]));
    let leak_b_ph = sim_b.phase ^ sim_b.snap_ph;
    let db = dirty_bits(&sim_b.bits);

    let en_c: u64 = 0xaaaa_aaaa_aaaa_aaaa;
    let dis_c: u64 = !en_c;
    let pm_c = check_ec(&sim_c) & en_c;
    let ph_err_c = (sim_c.phase & pm_c).count_ones();
    let anc_err_c = (0..width).filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0).count();
    let leak_c_dis_q = (0..width).fold(0u64, |a, q| a | ((sim_c.qubits[q] ^ sim_c.snap_q[q]) & dis_c));
    let leak_c_dis_ph = (sim_c.phase ^ sim_c.snap_ph) & dis_c;
    let dc = dirty_bits(&sim_c.bits);

    let pm_p = check_ec(&sim_p);
    let ph_err_p = (sim_p.phase & pm_p).count_ones();

    let final_total = out.fold.out_ops + tail_rows.len() as u64;
    let static_t = out.fold.out_ccx + out.fold.out_ccz;
    let exec_t_a = sim_a.toffoli_gates as f64 / 64.0;
    eprintln!(
        "\n=== [M] Q={width} SYM-(128,128) WHOLE-CIRCUIT 3-SIM + POISON ({:.1}s, extra={extra}, scan_mbu={scan_mbu}, big4_q640={big4_q640}) ===",
        t0.elapsed().as_secs_f64()
    );
    for p in &out.report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  FINAL Q={width}: ops={final_total} | execT={exec_t_a:.1} | statT={static_t} (ccx={} ccz={}) | hmr={} | max_q={} | max_bit={} | depth={} | b65532_up={}",
        out.fold.out_ccx, out.fold.out_ccz, out.fold.out_hmr, out.fold.max_q, out.fold.max_bit, out.fold.depth, out.b65532_touched
    );
    eprintln!("  SIM A (b768=all-1s): PASS={}/64 ph_err={ph_err_a} anc_err={anc_err_a} dirty_b={da:#x?}", pm_a.count_ones());
    eprintln!("  SIM B (b768=0x0000): q_leak={leak_b_q:#x} ph_leak={leak_b_ph:#x} dirty_b={db:#x?}");
    eprintln!("  SIM C (b768=0xaaaa): PASS={}/32 ph_err={ph_err_c} anc_err={anc_err_c} dis_q={leak_c_dis_q:#x} dis_ph={leak_c_dis_ph:#x} dirty_b={dc:#x?}", pm_c.count_ones());
    eprintln!("  SIM P (1-bit Z_c poison): PASS={}/64 ph_err_caught={ph_err_p}/64", pm_p.count_ones());

    assert!(out.fold.max_q < width as u16);
    assert!(final_total <= 4_000_000_000);
    assert_eq!(out.fold.depth, 0);
    assert_eq!(out.b65532_touched, 0);
    assert!(pm_a.count_ones() >= 63 && ph_err_a == 0 && anc_err_a == 0, "Sim A fail");
    assert!(leak_b_q == 0 && leak_b_ph == 0, "Sim B leak");
    assert!(pm_c.count_ones() >= 31 && ph_err_c == 0 && anc_err_c == 0 && leak_c_dis_q == 0 && leak_c_dis_ph == 0, "Sim C fail");
    assert!(ph_err_p > 0, "1-bit Z_c phase poison was NOT caught!");
    assert_eq!(da, [0; 6]);
    assert_eq!(db, [0; 6]);
    assert_eq!(dc, [0; 6]);
    eprintln!("WHOLE_CIRCUIT_Q{width}_3SIM_AND_POISON_PASS");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_whole_circuit_628_3sim() {
        run_whole_circuit_sym_3sim(4, false, false);
    }

    #[test]
    fn verify_whole_circuit_628_3sim_mbu() {
        run_whole_circuit_sym_3sim(4, true, false);
    }

    #[test]
    fn verify_whole_circuit_628_big4q640_3sim() {
        run_whole_circuit_sym_3sim(4, true, true);
    }

    #[test]
    fn verify_whole_circuit_627_big4q640_3sim() {
        run_whole_circuit_sym_3sim(3, true, true);
    }

    #[test]
    fn verify_whole_circuit_635_big4q640_3sim() {
        run_whole_circuit_sym_3sim(11, true, true);
    }

    #[test]
    fn verify_whole_circuit_631_big4q640_3sim() {
        run_whole_circuit_sym_3sim(7, true, true);
    }
}
