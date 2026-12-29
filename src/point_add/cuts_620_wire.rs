//! Family 3 Asym-(125, 131) `Q = 620` (`max_q <= 619`, `e_walk = 18`, `H = 0`) seam layer and integration.
//!
//! Parameters:
//! - **Big-Scan `e` tuple**: `(e_E1, e_F18, e_E5, e_Fp17) = (17, 20, 20, 17)` (`SCAN_POOL_620 = 107`, `sig = 619`).
//! - **Big-4 `n` per item**: `I2`/`I12` at `n = 125` (`C = 124 = n - 1`, `pass = 115`),
//!   `I4`/`I10` at `n = 131` (`C = 127 = n - 4`, `pass = 106`).
//! - **Walk (`H = 0`, `e_walk = 18`)**: `r(256) + p(238) + v(125) + sig(1) = 620`.
//!
//! Width identities, all exactly 620 (`max_q = 619`):
//! ```text
//!   Big-4 n=125 (I2/I12):  r(125) + clean(124) + y(256) + pass(115) = 620
//!   Big-4 n=131 (I4/I10):  r(131) + clean(127) + y(256) + pass(106) = 620
//!   Scan  r_w=125/e=17:    125 + 17 + 107 + 256 + 114 + 1(sig)      = 620
//!   Scan  r_w=131/e=20:    131 + 20 + 107 + 256 + 105 + 1(sig)      = 620
//!   Walk  (e_walk=18 H=0): r(256) + p(238) + v(125) + sig(1)        = 620
//! ```

#![allow(dead_code)]

use super::algebra;
use super::cuts::{self, PieceId};
use super::cuts_623_wire::Q623PostCfg;
use super::cuts_625_wire::emit_mid_u1_to_zdiff_625;
use super::cuts_626_wire::prepare_patch15_626;
use super::cuts_628_wire::{
    compress_patch0_cl_620, decode_patch0_and_patch15_626, transform_patch0_628, AlgebraSink, PieceStreamMetric,
    StreamCircuitReport,
};
use super::cuts_big4_wire::{Big4SliceReceipt, MappedCoreLayout, WireMode};
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::{
    bigscan_e1_fp17_626, bigscan_e5_626, bigscan_f18_626, cuts_walkscans_e19, div_p0b_628,
    scan_ip_linear, walkpair_k5,
};
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_620: usize = 620;
pub const HARD_OP_CAP_620: u64 = 4_000_000_000;
/// Passenger `sigma` lane, shared by every Big-4 item, Walk, and Big-Scan at `Q = 620`.
pub const Q620_BIG4_SIGMA: u16 = 619;
/// Fixed clean-ancilla pool width in the `Q = 620` Big-Scan layout.
pub const SCAN_POOL_620: usize = 107;

/// `(r_w, e, n_lo)` per Big-Scan, in segment order `E1, F18, E5, Fp17`.
pub const SCAN_GEOM_620: [(usize, usize, usize); 4] =
    [(125, 17, 114), (131, 20, 105), (131, 20, 105), (125, 17, 114)];

/// Big-4 numerator/denominator width `n` per item, in order `I2, I4, I10, I12`.
pub const BIG4_N_620: [usize; 4] = [125, 131, 131, 125];

/// Private classical bit bases for `Q = 620` Big-4 items (all strictly inside `64_100..65_032`,
/// above scan erasures `<= 64_040` and strictly below `post_pass` `65_032..=65_534`,
/// each item BitStore0-cleared before exit):
/// - `I2`  (`MUL n=125`): `64_100..64_351` (`251` bits)
/// - `I4`  (`DIV n=131`): `64_360..64_880` (`520` bits; disjoint from `I2` and `I12`)
/// - `I10` (`MUL n=131`): `64_100..64_736` (`636` bits; runs after `I2`/`I4` cleared, disjoint from `I12`)
/// - `I12` (`DIV n=125`): `64_880..65_017` (`137` bits; disjoint from all three)
pub const BIT0_ITEM2_620: u16 = 64_100;
pub const BIT0_ITEM4_620: u16 = 64_360;
pub const BIT0_ITEM10_620: u16 = 64_100;
pub const BIT0_ITEM12_620: u16 = 64_880;

/// `r_lim` at the `H = 0` seam level (`r[131..256] == 0` at W1/W3 exit).
pub const WALK_R_LIM_620: usize = 131;
/// Walk-bit-scan output window inside the walk's `r` region (`e_walk = 18`).
pub const WALK_E_620: usize = 18;
/// Output lanes of `ScanB_620` and `ScanBp_620` (`238..256`, 18 wires).
pub const B_OUT_LANES_620: [u16; 18] = [
    238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255,
];
pub const BP_OUT_LANES_620: [u16; 18] = B_OUT_LANES_620;

// ===========================================================================
// Layouts
// ===========================================================================

/// Canonical `Q = 620` Big-4 layout for `n in {125, 131}`:
/// - `n = 125`: `r = 0..125 (125)`, `clean = 125..249 (124 = n - 1)`, `y = 249..505 (256)`, `pass = 505..620 (115)`
/// - `n = 131`: `r = 0..131 (131)`, `clean = 131..258 (127 = n - 4)`, `y = 258..514 (256)`, `pass = 514..620 (106)`
/// Last lane of `pass` is always `sigma = 619`.
pub fn layout_canonical_620(n: usize) -> MappedCoreLayout {
    let c_len: usize = match n {
        125 => 124,
        131 => 127,
        _ => panic!("Q=620 Big-4 n must be 125 or 131, got {n}"),
    };
    let nn = n as u16;
    let cc = c_len as u16;
    let r: Vec<u16> = (0..nn).collect();
    let clean: Vec<u16> = (nn..nn + cc).collect();
    let y: Vec<u16> = (nn + cc..nn + cc + 256).collect();
    let pass: Vec<u16> = (nn + cc + 256..TARGET_WIDTH_620 as u16).collect();
    assert_eq!(clean.len(), c_len);
    assert_eq!(pass.len(), TARGET_WIDTH_620 - n - c_len - 256);
    assert_eq!(*pass.last().unwrap(), Q620_BIG4_SIGMA);
    assert_eq!(r.len() + clean.len() + y.len() + pass.len(), TARGET_WIDTH_620);
    MappedCoreLayout { width: TARGET_WIDTH_620, r, y, clean, pass }
}

/// One Big-Scan's exit layout at `Q = 620` (`SCAN_POOL_620 = 107`, `sig = 619`).
#[derive(Debug, Clone)]
pub struct ScanExit620 {
    pub r_full: Vec<u16>,
    pub out: Vec<u16>,
    pub pool: Vec<u16>,
    pub y_full: Vec<u16>,
    pub p_lo: Vec<u16>,
    pub sig: u16,
}

pub fn scan_exit_620(r_w: usize, e: usize) -> ScanExit620 {
    let lower = r_w + e + SCAN_POOL_620;
    let n_lo = Q620_BIG4_SIGMA as usize - (lower + 256);
    let l = lower as u16;
    let x = ScanExit620 {
        r_full: (0..r_w as u16).collect(),
        out: (r_w as u16..(r_w + e) as u16).collect(),
        pool: ((r_w + e) as u16..l).collect(),
        y_full: (l..l + 256).collect(),
        p_lo: (l + 256..Q620_BIG4_SIGMA).collect(),
        sig: Q620_BIG4_SIGMA,
    };
    assert_eq!(x.pool.len(), SCAN_POOL_620);
    assert_eq!(x.p_lo.len(), n_lo);
    assert_eq!(
        x.r_full.len() + x.out.len() + x.pool.len() + x.y_full.len() + x.p_lo.len() + 1,
        TARGET_WIDTH_620
    );
    x
}

/// Emit a width-`<= 620` lane permutation `src[i] -> dst[i]` using 3-CX swaps on cycle decomposition.
/// Unlisted lanes (clean pools + erased lanes) are paired arbitrarily so the whole permutation is bijective on `0..620`.
pub fn emit_lane_permutation_620(src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    let mut used_src = [false; TARGET_WIDTH_620];
    let mut used_dst = [false; TARGET_WIDTH_620];
    let mut perm = [NONE; TARGET_WIDTH_620];
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!((s as usize) < TARGET_WIDTH_620 && (d as usize) < TARGET_WIDTH_620);
        assert!(!used_src[s as usize], "duplicate source lane {s}");
        assert!(!used_dst[d as usize], "duplicate destination lane {d}");
        used_src[s as usize] = true;
        used_dst[d as usize] = true;
        perm[s as usize] = d;
    }
    let rem_src: Vec<u16> = (0..TARGET_WIDTH_620 as u16).filter(|&q| !used_src[q as usize]).collect();
    let rem_dst: Vec<u16> = (0..TARGET_WIDTH_620 as u16).filter(|&q| !used_dst[q as usize]).collect();
    assert_eq!(rem_src.len(), rem_dst.len());
    for (&s, &d) in rem_src.iter().zip(rem_dst.iter()) {
        perm[s as usize] = d;
    }
    let mut cur_val = [0u16; TARGET_WIDTH_620];
    let mut pos_of = [0u16; TARGET_WIDTH_620];
    for q in 0..TARGET_WIDTH_620 {
        cur_val[q] = q as u16;
        pos_of[q] = q as u16;
    }
    for orig in 0..TARGET_WIDTH_620 {
        let tgt = perm[orig] as usize;
        let cur = pos_of[orig] as usize;
        if cur != tgt {
            let other = cur_val[tgt] as usize;
            let a = cur as u16;
            let b = tgt as u16;
            out.push([8, a, b, NONE]);
            out.push([8, b, a, NONE]);
            out.push([8, a, b, NONE]);
            cur_val.swap(cur, tgt);
            pos_of[orig] = b;
            pos_of[other] = a;
        }
    }
}

fn assembled_r_620(x: &ScanExit620, n: usize) -> Vec<u16> {
    let mut v = Vec::with_capacity(n);
    v.extend_from_slice(&x.p_lo);
    v.extend_from_slice(&x.out);
    assert_eq!(v.len(), n);
    v
}

// ===========================================================================
// Seams: Big-Scan -> Big-4
// ===========================================================================

/// Seam `E1ScanD_620 -> I4_620` (`r_w = 125, e = 17` -> `n = 131`, erases 20 = `e_F18`).
pub fn emit_seam_e1_to_i4_620(out: &mut Vec<Row>) {
    let eb = bigscan_f18_626::m6_erase_bits_f18(20);
    emit_seam_scan_to_big4_620(125, 17, 131, &eb, out);
}

/// Seam `E5ScanDp_620 -> I12_620` (`r_w = 131, e = 20` -> `n = 125`, erases 17 = `e_Fp17`).
pub fn emit_seam_e5_to_i12_620(out: &mut Vec<Row>) {
    let eb = bigscan_e1_fp17_626::m6_erase_bits_e1(true, 17);
    emit_seam_scan_to_big4_620(131, 20, 125, &eb, out);
}

pub fn emit_seam_scan_to_big4_620(
    r_w: usize,
    e: usize,
    n: usize,
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let x = scan_exit_620(r_w, e);
    let lay = layout_canonical_620(n);
    let r_src = assembled_r_620(&x, n);

    let p_data = lay.pass.len() - 1;
    assert!(p_data <= r_w, "pass wants {p_data} riders but r_full is only {r_w} wires");
    let n_erase = r_w - p_data;
    assert_eq!(
        n_erase,
        erase_bits.len(),
        "seam must erase {n_erase} wires of r_full but was given {} erase bits",
        erase_bits.len()
    );
    assert_eq!(x.pool.len() + n_erase, lay.clean.len(), "clean block must close at C(n)");

    for (j, &b) in erase_bits.iter().enumerate() {
        out.push([12, x.r_full[p_data + j], b, NONE]);
    }

    let mut src: Vec<u16> = Vec::new();
    let mut dst: Vec<u16> = Vec::new();
    src.extend_from_slice(&r_src);
    dst.extend_from_slice(&lay.r);
    src.extend_from_slice(&x.y_full);
    dst.extend_from_slice(&lay.y);
    src.extend_from_slice(&x.r_full[..p_data]);
    dst.extend_from_slice(&lay.pass[..p_data]);
    src.push(x.sig);
    dst.push(*lay.pass.last().unwrap());
    emit_lane_permutation_620(&src, &dst, out);
}

// ===========================================================================
// Seams: walk-facing (`H = 0`, `e_walk = 18`, `max_q <= 619`)
// ===========================================================================

/// Family 3 `H = 0` walk interface at `Q = 620`:
/// `r(256) + p(238) + v(125) + sig(1) = 620` (contiguous `0..=619`, NO `h_lane`).
#[derive(Debug, Clone)]
pub struct WalkIface620 {
    pub r_lanes: Vec<u16>,
    pub p_lanes: Vec<u16>,
    pub v_lanes: Vec<u16>,
    pub sig_lane: u16,
}

pub fn walk_iface_620() -> WalkIface620 {
    let p = walkpair_k5::asym125_level_params_620(0);
    let w = WalkIface620 {
        r_lanes: p.r_lanes,
        p_lanes: p.p_lanes,
        v_lanes: p.v_lanes,
        sig_lane: p.sig_lane,
    };
    w.assert_fits_620();
    w
}

impl WalkIface620 {
    pub fn assert_fits_620(&self) {
        assert_eq!(self.r_lanes.len(), 256, "walk r must be 256");
        assert_eq!(self.p_lanes.len(), 238, "walk p must be 238 at Q=620 (e_walk=18)");
        assert_eq!(self.v_lanes.len(), 125, "Asym-(125,131) walk v must be 125");
        assert_eq!(self.sig_lane, Q620_BIG4_SIGMA, "walk sig must be 619");
        let mut all: Vec<u16> = Vec::with_capacity(TARGET_WIDTH_620);
        all.extend_from_slice(&self.r_lanes);
        all.extend_from_slice(&self.p_lanes);
        all.extend_from_slice(&self.v_lanes);
        all.push(self.sig_lane);
        all.sort_unstable();
        assert!(
            all.iter().copied().eq(0..TARGET_WIDTH_620 as u16),
            "walk interface must be an exact bijection on 0..620"
        );
    }
}

fn entry_bits(tbl: &[(u16, u16)]) -> Vec<u16> {
    tbl.iter().map(|&(_, b)| b).collect()
}

/// Seam `ScanB_620 -> I2_620` (walk exit -> `n = 125, C = 124` item, erases 17 = `e_E1`).
pub fn emit_seam_b_to_i2_620(out: &mut Vec<Row>) {
    let eb = bigscan_e1_fp17_626::m6_erase_bits_e1(false, 17);
    emit_seam_scanwalk_to_big4_620(125, &B_OUT_LANES_620, &eb, out);
}

/// Seam `ScanBp_620 -> I10_620` (walk exit -> `n = 131, C = 127` item, erases 20 = `e_E5`).
pub fn emit_seam_bp_to_i10_620(out: &mut Vec<Row>) {
    let eb = bigscan_e5_626::m6_erase_bits_e5(20);
    emit_seam_scanwalk_to_big4_620(131, &BP_OUT_LANES_620, &eb, out);
}

pub fn emit_seam_scanwalk_to_big4_620(
    n: usize,
    out_lanes: &[u16],
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let w = walk_iface_620();
    let lay = layout_canonical_620(n);
    assert_eq!(out_lanes.len(), WALK_E_620);
    let riders = lay.pass.len() - 1;

    let (r_src, split): (Vec<u16>, Vec<u16>) = if n == 125 {
        (w.v_lanes.clone(), w.r_lanes[..WALK_R_LIM_620].to_vec())
    } else {
        (w.r_lanes[..WALK_R_LIM_620].to_vec(), w.v_lanes.clone())
    };
    assert_eq!(r_src.len(), n);
    let n_erase = split.len() - riders;
    assert_eq!(n_erase, erase_bits.len(), "scanwalk->big4 erase count mismatch");
    assert_eq!(SCAN_POOL_620 + n_erase, lay.clean.len(), "scanwalk->big4 clean block mismatch");

    for (j, &b) in erase_bits.iter().enumerate() {
        out.push([12, split[riders + j], b, NONE]);
    }

    let mut src: Vec<u16> = Vec::new();
    let mut dst: Vec<u16> = Vec::new();
    src.extend_from_slice(&r_src);
    dst.extend_from_slice(&lay.r);
    src.extend_from_slice(&w.p_lanes);
    src.extend_from_slice(out_lanes);
    dst.extend_from_slice(&lay.y);
    src.extend_from_slice(&split[..riders]);
    dst.extend_from_slice(&lay.pass[..riders]);
    src.push(w.sig_lane);
    dst.push(*lay.pass.last().unwrap());
    emit_lane_permutation_620(&src, &dst, out);
}

/// Seam `F18_620 -> W2_620` (`r_w = 131, e = 20` scan exit -> `H = 0` walk entry, erases 18).
pub fn emit_seam_f18_to_w2_620(out: &mut Vec<Row>) {
    let eb = entry_bits(&walkpair_k5::W2_ENTRY_HMR_E18_620);
    emit_seam_scan_to_walk_620(131, 20, &eb, out);
}

/// Seam `Fp17_620 -> W4_620` (`r_w = 125, e = 17` scan exit -> `H = 0` walk entry, erases 18).
pub fn emit_seam_fp17_to_w4_620(out: &mut Vec<Row>) {
    let eb = entry_bits(&walkpair_k5::W4_ENTRY_HMR_E18_620);
    emit_seam_scan_to_walk_620(125, 17, &eb, out);
}

pub fn emit_seam_scan_to_walk_620(r_w: usize, e: usize, erase_bits: &[u16], out: &mut Vec<Row>) {
    let x = scan_exit_620(r_w, e);
    let w = walk_iface_620();
    assert_eq!(erase_bits.len(), WALK_E_620);

    for (j, &b) in erase_bits.iter().enumerate() {
        out.push([12, x.y_full[w.p_lanes.len() + j], b, NONE]);
    }

    let assembled: Vec<u16> = x.p_lo.iter().chain(x.out.iter()).copied().collect();
    let mut src: Vec<u16> = Vec::new();
    let mut dst: Vec<u16> = Vec::new();
    if r_w == 131 {
        src.extend_from_slice(&x.r_full);
        dst.extend_from_slice(&w.r_lanes[..WALK_R_LIM_620]);
        src.extend_from_slice(&assembled);
        dst.extend_from_slice(&w.v_lanes);
    } else {
        src.extend_from_slice(&assembled);
        dst.extend_from_slice(&w.r_lanes[..WALK_R_LIM_620]);
        src.extend_from_slice(&x.r_full);
        dst.extend_from_slice(&w.v_lanes);
    }
    src.extend_from_slice(&x.y_full[..w.p_lanes.len()]);
    dst.extend_from_slice(&w.p_lanes);
    src.push(x.sig);
    dst.push(w.sig_lane);
    emit_lane_permutation_620(&src, &dst, out);
}

/// Seam `Mid_620 -> W3_620`: entry-Hmr only on `y_base + 238..256` (`494..512`, `max_q = 511 <= 619`).
pub fn emit_seam_mid_to_w3_620(y_base: u16, out: &mut Vec<Row>) {
    let eb = entry_bits(&walkpair_k5::W3_ENTRY_HMR_E18_620);
    assert_eq!(eb.len(), WALK_E_620);
    for (j, &b) in eb.iter().enumerate() {
        out.push([12, y_base + 238 + j as u16, b, NONE]);
    }
}

pub fn assert_seam_legal_620(name: &str, piece: PieceId, rows: &[Row]) {
    let cs = cuts::piece_stats(rows);
    if let Some(mq) = cs.max_q {
        assert!(mq <= Q620_BIG4_SIGMA, "{name}: max_q={mq} > {}", Q620_BIG4_SIGMA);
    }
    assert!(cs.hmr > 0, "{name}: this seam must Hmr-erase top bits");
    cuts::assert_no_cl0_clobber(piece, rows, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
}

/// Exact conditional negation mod `p_secp256k1` strictly `< 620` (`max_q <= 619`).
pub fn emit_cneg_mod_p_620(
    sigma: u16,
    y: &[u16],
    clean: &[u16],
    dirty: &[u16],
    out: &mut Vec<Row>,
) {
    assert!((sigma as usize) < TARGET_WIDTH_620);
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 35);
    assert!(dirty.len() >= 128);
    let en = clean[0];
    let c33 = &clean[1..34];
    let tmp = clean[34];
    let cm1: u64 = (1u64 << 32) + 976;
    let mut sink = |r| out.push(r);
    let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_620);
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

// ===========================================================================
// Production Big-4 `Q = 620` (4,096/4,096 certified, max_q <= 619)
// ===========================================================================

fn emit_mul_n125_620(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let n = 125usize;
    let lay = layout_canonical_620(n);
    let (b, _sc) = div_p0b_628::mul_621::emit_mul_621_n(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 620Q mul125 core");
    assert!((core_max_q as usize) < TARGET_WIDTH_620, "{name}: max_q={core_max_q} >= 620");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let n_bits = (2 * n + 1) as u16;
    assert!(bit0 + n_bits <= 65_032, "{name}: bit_hi={} > 65032", bit0 + n_bits);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_620,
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
        bit_hi_excl: bit0 + n_bits,
        seg9_preserved: 0,
    };
    (core, rec)
}

fn emit_div_n125_620(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let n = 125usize;
    let lay = layout_canonical_620(n);
    let (b, _sc) = div_p0b_628::div_621::emit_div_621_n(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 620Q div125 core");
    assert!((core_max_q as usize) < TARGET_WIDTH_620, "{name}: max_q={core_max_q} >= 620");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let n_bits = (n + 12) as u16;
    assert!(bit0 + n_bits <= 65_032, "{name}: bit_hi={} > 65032", bit0 + n_bits);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_620,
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
        bit_hi_excl: bit0 + n_bits,
        seg9_preserved: 0,
    };
    (core, rec)
}

fn emit_div_n131_620(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_620(131);
    let (b, _sc, bit_end) =
        div_p0b_628::div_620::emit_div_620_n131(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 620Q div131 core");
    assert!((core_max_q as usize) < TARGET_WIDTH_620, "{name}: max_q={core_max_q} >= 620");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    assert!(bit_end <= 65_032, "{name}: bit_hi={bit_end} > 65032");
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_620,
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
        bit_hi_excl: bit_end,
        seg9_preserved: 0,
    };
    (core, rec)
}

fn emit_mul_n131_620(
    name: &'static str,
    piece: PieceId,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_620(131);
    let (b, _sc, bit_end) =
        div_p0b_628::div_620::emit_mul_620_n131(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 620Q mul131 core");
    assert!((core_max_q as usize) < TARGET_WIDTH_620, "{name}: max_q={core_max_q} >= 620");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    assert!(bit_end <= 65_032, "{name}: bit_hi={bit_end} > 65032");
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_620,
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
        bit_hi_excl: bit_end,
        seg9_preserved: 0,
    };
    (core, rec)
}

pub fn wired_i2_620() -> (Vec<Row>, Big4SliceReceipt) {
    emit_mul_n125_620("ITEM 2 620Q (MUL n=125 C=124 pass=115)", PieceId::E1Item2, BIT0_ITEM2_620)
}

pub fn wired_i4_620() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_n131_620("ITEM 4 620Q (DIV n=131 C=127 pass=106)", PieceId::Patch(5), BIT0_ITEM4_620)
}

pub fn wired_i10_620() -> (Vec<Row>, Big4SliceReceipt) {
    emit_mul_n131_620("ITEM 10 620Q (MUL n=131 C=127 pass=106)", PieceId::E5Item10, BIT0_ITEM10_620)
}

pub fn wired_i12_620() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_n125_620("ITEM 12 620Q (DIV n=125 C=124 pass=115)", PieceId::Patch(12), BIT0_ITEM12_620)
}

// ===========================================================================
// Slots: Big-4, Walks (`H = 0, e_walk = 18`), Scans (`pool = 107`)
// ===========================================================================

pub trait Big4_620Slots {
    fn emit_i2_620(&mut self) -> Vec<Row>;
    fn emit_i4_620(&mut self) -> Vec<Row>;
    fn emit_i10_620(&mut self) -> Vec<Row>;
    fn emit_i12_620(&mut self) -> Vec<Row>;
}

pub struct Prod620Big4Slots;

impl Big4_620Slots for Prod620Big4Slots {
    fn emit_i2_620(&mut self) -> Vec<Row> { wired_i2_620().0 }
    fn emit_i4_620(&mut self) -> Vec<Row> { wired_i4_620().0 }
    fn emit_i10_620(&mut self) -> Vec<Row> { wired_i10_620().0 }
    fn emit_i12_620(&mut self) -> Vec<Row> { wired_i12_620().0 }
}

pub trait Walks620Slots {
    fn emit_w1_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w2_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w3_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w4_620(&mut self, out: &mut dyn FnMut(Row));
}

pub struct Prod620WalksSlots {
    pub cfg: walkpair_k5::WalkConfig,
}

/// Pillar A5.4 compile-time default-on switch: `Walk1_620` `k_fast_w1 = 106` (`-5.18M` RAW across W1+W3, exact 0.000 lambda).
pub const LEVER_WALK1_620_KF106: bool = false;
/// Inert in empty env (`0` = default, `1` = force OFF k_fast_w1=99 parent, `2` = force ON k_fast_w1=106).
pub static WALK1_620_KF106_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// Wave 3 (`W3.1`) compile-time default-on switch: exact `plain_conj` (`U; M_g; U^dag`) bracketing across
/// `t_final_620_0h` (`2A/1B/2B`), `walkpair_k5::final_pair_part2`, `route_inverse` (`k=123`), and `walk_620_0h` (`k=124`).
pub const LEVER_WALK_W3_PLAIN_CONJ: bool = true;
/// Inert in empty env (`0` = default, `1` = force OFF parent, `2` = force ON).
pub static WALK_W3_PLAIN_CONJ_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn walk_w3_plain_conj_enabled() -> bool {
    match WALK_W3_PLAIN_CONJ_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => match std::env::var_os("DEV_W3_PLAIN_CONJ") {
            Some(v) if v == "0" => false,
            Some(v) if v == "1" => true,
            _ => LEVER_WALK_W3_PLAIN_CONJ,
        },
    }
}

/// Wave 3 numbered break controls (`DEV_W3_BREAK=1..3`), strictly inert in empty env (`0` = off).
/// Wave 3 (`W3.2a`) compile-time default-on switch: enable `overlay` + `narrow` in `ymask/relay.rs`
/// for signed cached coprime (`!all_gcd && has_cache && !scaled`, i.e., `t_final_620_0h` x24 calls).
pub const LEVER_RELAY_W3_OVERLAY: bool = true;

#[inline]
pub fn relay_w3_overlay_enabled() -> bool {
    match std::env::var_os("DEV_W3_RELAY_OVERLAY") {
        Some(v) if v == "0" => false,
        Some(v) if v == "1" => true,
        _ => LEVER_RELAY_W3_OVERLAY,
    }
}

/// Wave 4 (`W4.1`) compile-time default-on switch: exact Phase C algebraic fusions in
/// `final_pair_part2` (`2B_R1_PhaseC`), `3A2_R2_2divV`, and `3B2_R2_odd_b0` (`A+B` shared `d`-side).
pub const LEVER_WALK_W4_PHASEC_FUSE: bool = true;

#[inline]
pub fn walk_w4_phasec_fuse_enabled() -> bool {
    match std::env::var_os("DEV_W4_PHASEC_FUSE") {
        Some(v) if v == "0" => false,
        Some(v) if v == "1" => true,
        _ => LEVER_WALK_W4_PHASEC_FUSE,
    }
}

#[inline]
pub fn walk_w4_break_code() -> u8 {
    match std::env::var_os("DEV_W4_BREAK") {
        Some(v) => v.to_string_lossy().parse::<u8>().unwrap_or(0),
        None => 0,
    }
}

/// Wave 4 (`W4.2`) compile-time default-on switch: fuse sectors `(1,2,1)+(3,1..=2,*) -> (1,3..=4,2)`
/// in `ymask/relay.rs` using 2-bit `fourth` tag machine (`addr=[p1, 899]`, `tag=r_sub[1]`, `count >= 1`).
pub const LEVER_RELAY_W3_FUSE1: bool = true;

#[inline]
pub fn relay_w3_fuse1_enabled() -> bool {
    match std::env::var_os("DEV_W3_RELAY_FUSE1") {
        Some(v) if v == "0" => false,
        Some(v) if v == "1" => true,
        _ => LEVER_RELAY_W3_FUSE1,
    }
}

/// Wave 4 (`W4.2b`) compile-time default-on switch: extend `overlay` floor from `b >= 6` to `b >= 5`
/// when `!compact && fuse1` (`m1 = 14..=21` unlocked for `overlay + narrow + fourth`).
pub const LEVER_RELAY_W3_B5: bool = true;

#[inline]
pub fn relay_w3_b5_enabled() -> bool {
    match std::env::var_os("DEV_W3_RELAY_B5") {
        Some(v) if v == "0" => false,
        Some(v) if v == "1" => true,
        _ => LEVER_RELAY_W3_B5,
    }
}

#[inline]
pub fn relay_w3_break_code() -> u8 {
    match std::env::var_os("DEV_W3_RELAY_BREAK") {
        Some(v) => v.to_string_lossy().parse::<u8>().unwrap_or(0),
        None => 0,
    }
}

/// Wave 4 (`W4.3`) compile-time default-on switch: run `I4_620` `S4B_Walk2` unconditionally
/// (mirroring `I12_620` `S4B_Walk2_Uncond`, cutting ~4.4M RAW / ~8.2M CCX).
pub const LEVER_I4_S4B_UNCOND: bool = true;

#[inline]
pub fn i4_s4b_uncond_enabled() -> bool {
    match std::env::var_os("DEV_I4_S4B_UNCOND") {
        Some(v) if v == "0" => false,
        Some(v) if v == "1" => true,
        _ => LEVER_I4_S4B_UNCOND,
    }
}

#[inline]
pub fn i4_s4b_break_code() -> u8 {
    match std::env::var_os("DEV_I4_S4B_BREAK") {
        Some(v) => v.to_string_lossy().parse::<u8>().unwrap_or(0),
        None => 0,
    }
}


#[inline]
pub fn walk_w3_break_code() -> u8 {
    match std::env::var_os("DEV_W3_BREAK") {
        Some(v) => v.to_string_lossy().parse::<u8>().unwrap_or(0),
        None => 0,
    }
}

#[inline]
pub fn walk1_620_kf106_enabled() -> bool {
    match WALK1_620_KF106_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => match std::env::var_os("DEV_WALK1_620_KF106") {
            Some(v) if v == "0" => false,
            Some(v) if v == "1" => true,
            _ => LEVER_WALK1_620_KF106,
        },
    }
}

impl Prod620WalksSlots {
    pub fn default_prod() -> Self {
        Self {
            cfg: walkpair_k5::WalkConfig {
                k_fast_w1: if walk1_620_kf106_enabled() { 106 } else { 99 },
                k_fast_w2: 99,
                k_tail_start: 123,
                ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
            },
        }
    }
}

impl Walks620Slots for Prod620WalksSlots {
    fn emit_w1_620(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_620);
        walkpair_k5::emit_w1_asym125_e18_620(&mut e, self.cfg);
    }
    fn emit_w2_620(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_620);
        walkpair_k5::emit_w2_asym125_e18_620_from_erased(&mut e, self.cfg);
    }
    fn emit_w3_620(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_620);
        walkpair_k5::emit_w3_asym125_e18_620_from_erased(&mut e, self.cfg);
    }
    fn emit_w4_620(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_620);
        walkpair_k5::emit_w4_asym125_e18_620_from_erased(&mut e, self.cfg);
    }
}

pub trait Scans620Slots {
    fn emit_scan_b_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e1_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_f18_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_i_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_bp_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e5_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_fp17_620(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_ip_620(&mut self, out: &mut dyn FnMut(Row));
}

pub struct Prod620ScansSlots {
    pub f18_y: usize,
    pub f18_v: usize,
    pub f18_m: usize,
    pub f18_b: usize,
    pub f18_t: usize,
    pub e5_y: usize,
    pub e5_v: usize,
    pub e5_m: usize,
    pub e5_b: usize,
    pub e5_t: usize,
    pub e1_v: usize,
    pub e1_b: usize,
    pub e1_t: usize,
    pub fp17_v: usize,
    pub fp17_b: usize,
    pub fp17_t: usize,
    pub bp_y: usize,
    pub bp_v: usize,
    pub bp_b: usize,
    pub bp_t: usize,
    pub bp_bm: usize,
    pub si_v: usize,
    pub si_b: usize,
    pub si_t: usize,
}

impl Prod620ScansSlots {
    /// Certified 9,024-shot `Q = 620` production scan configuration (`max_q <= 619`, 0 anc/phase dirt across all 8 scans).
    pub fn default_prod() -> Self {
        Self {
            f18_y: 39, f18_v: 57, f18_m: 64, f18_b: 42, f18_t: 32,
            e5_y: 39, e5_v: 61, e5_m: 64, e5_b: 42, e5_t: 32,
            e1_v: 54, e1_b: 40, e1_t: 32,
            fp17_v: 54, fp17_b: 40, fp17_t: 32,
            bp_y: 38, bp_v: 57, bp_b: 42, bp_t: 32, bp_bm: 6,
            si_v: 56, si_b: 42, si_t: 32,
        }
    }
}

fn with_m6b_overrides<R>(rw: usize, e_big: usize, f18_ctr: usize, f: impl FnOnce() -> R) -> R {
    bigscan_e1_fp17_626::set_m6b_tls_overrides(rw, e_big);
    bigscan_f18_626::set_m6_f18_ctr_tls(f18_ctr);
    let r = f();
    bigscan_e1_fp17_626::set_m6b_tls_overrides(0, 0);
    bigscan_f18_626::set_m6_f18_ctr_tls(0);
    r
}

impl Scans620Slots for Prod620ScansSlots {
    fn emit_scan_b_620(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_b_620_630blk(out);
    }
    fn emit_e1_620(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(125, 17, 0, || {
            bigscan_e1_fp17_626::emit_e1_scan_d_620_ex(out, true, 39, self.e1_v, 12, self.e1_b, self.e1_t, 0, 0, 0, 0);
        });
    }
    fn emit_f18_620(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(131, 20, 4, || {
            bigscan_f18_626::emit_f18_620_ex(out, self.f18_y, self.f18_v, 13, self.f18_m, self.f18_b, self.f18_t, 0, 0, 0, 0);
        });
    }
    fn emit_scan_i_620(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_i_620(out, 40, self.si_v, self.si_b, self.si_t, 6);
    }
    fn emit_scan_bp_620(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_bp_620(out, self.bp_y, self.bp_v, self.bp_b, self.bp_t, self.bp_bm, 2);
    }
    fn emit_e5_620(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(131, 20, 0, || {
            bigscan_e5_626::emit_e5_scan_dp_620_cfg(out, self.e5_y, self.e5_v, self.e5_m, self.e5_b, self.e5_t, 0, 0, 0, 0);
        });
    }
    fn emit_fp17_620(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(125, 17, 0, || {
            bigscan_e1_fp17_626::emit_fp17_620_ex(out, true, 39, self.fp17_v, 12, self.fp17_b, self.fp17_t, 0, 0, 0, 0);
        });
    }
    fn emit_scan_ip_620(&mut self, out: &mut dyn FnMut(Row)) {
        scan_ip_linear::emit_ip_linear_620(out);
    }
}

/// Turnkey pure-NCT (`Hmr <= 4,830`, `mcx_mbu` **OFF** by default) low-`LAM` `Q = 620` Super-Merge scan presets
/// (Wave 9 Patch #21, certified `anc=ph=cl=0`, `max_q <= 619` across all 7 scans).
///
/// Leaves `Prod620ScansSlots` 100% struct-layout-identical & bit-identical to Patch #20 (`c0d5133`).
/// Every `emit_*_620` method saves and restores global lever atomics so presets never leak state.
#[derive(Clone, Debug)]
pub struct SuperMerge620ScansSlots {
    pub scanb_mode: u8,
    pub f18_y: usize,
    pub f18_v: usize,
    pub f18_m: usize,
    pub f18_b: usize,
    pub f18_t: usize,
    pub e5_y: usize,
    pub e5_v: usize,
    pub e5_m: usize,
    pub e5_b: usize,
    pub e5_t: usize,
    pub si_y: usize,
    pub si_v: usize,
    pub si_b: usize,
    pub si_t: usize,
    pub si_bm: usize,
    pub bp_y: usize,
    pub bp_v: usize,
    pub bp_b: usize,
    pub bp_t: usize,
    pub bp_bm: usize,
    pub e1_y: usize,
    pub e1_v: usize,
    pub e1_b: usize,
    pub e1_t: usize,
    pub e1_asym_mode: u8,
    pub fp17_y: usize,
    pub fp17_v: usize,
    pub fp17_b: usize,
    pub fp17_t: usize,
    /// Experimental Space-Time opt-in (`mcx_clean_hybrid` Hmr+cCZ): **default `false` (OFF)**!
    /// Keeping `false` preserves `Hmr <= 4,830` across the whole `Q = 620` circuit.
    pub experimental_mcx_mbu: bool,
}

impl SuperMerge620ScansSlots {
    /// **WAVE 10 PRIMARY RECOMMENDED PRESET (`QT_FORTRESS_75`, pure-NCT `Hmr <= 4,213`, Patch #23!):**
    /// Eliminates the double-paid `m=64 -> m=32` reload penalty via exact `+1`-bit scale-invariant `m=64, b_in=43, t33`
    /// (`0 / 24,576` directly measured across `F18 + E5 + ScanI`, `anc=ph=cl=0`, `mq=619`, `Hmr=0`!) paired with the
    /// undefeated `16,384`-shot `ScanB` champion `M0_630_ALLt29`:
    /// - `ScanB_620`: **`M0_630_ALLt29`** (`mode=0`, `13/16,384 = 7.16/9k` [`even=7, odd=6`, `estFN~0.55`, `salts=[2,3,4,4]`],
    ///   `FINAL=250.39M, ccx=94.65M, hmr=4`; beats all `L_max > 512` schedules on the 8-way `16,384`-shot paired panel!)
    /// - `F18_620`: **`y40/v58/m64/b43/t33`** (`f18_ctr=4`, **`0/8,192`**, `FINAL=591.58M, ccx=241.53M, hmr=0`; `-26.43M` FIN & `-5.33B Q*T` vs P22!)
    /// - `E5_620`: **`y40/v62/m64/b43/t33`** (**`0/8,192`**, `FINAL=610.13M, ccx=242.00M, hmr=0`; `-45.13M` FIN & `-9.63B Q*T` vs P22!)
    /// - `ScanI_620`: **`y41/v57/m64/b43/t33`** (`si_bm=6`, **`0/8,192`**, `FINAL=154.62M, ccx=60.92M, hmr=0`; `-7.34M` FIN & `-1.57B Q*T` vs P22!)
    /// - `ScanBp_620`: stock `y38/v57/m64/b42/t32` (`0/4,096`, `FP=0.55`, `hmr=0`)
    /// - `E1_620`: stock `y39/v54/m64/b40/t32` (`0/4,096`, `FP=0.28`, `hmr=0`)
    /// - `Fp17_620`: proven `y39/v54/m64/b41/t33` (`V2=2`, **`0/16,384`** in W7, `FP=0.14`, `hmr=0`)
    /// Exact `[M]` delta vs Patch #20: `dFINAL = +84.12M`, `dCCX = +31.11M` (`dQ*T = +19.29B`, th. 7-scan `FP = 7.86`).
    /// Strictly beats P22 `MID_QT` by **`-54.13M` FINAL, `-10.11B` `Q*T`, AND lower `LAM`** (`-99.92M` FINAL & `-21.37B Q*T` vs P22 `ULTRA_CPU`!).
    /// **MEGA-v2 CERTIFIED LOW-LAM CHAMPION (`megav2_lowlam`, pure-NCT `Hmr <= 4,213`, 16,384-shot paired!):**
    /// Directly `[M]`-measured on `16,384` paired real-EC shots with `ROLLV4=1` + `kc=1` (`anc=ph=cl=0, mq=619`):
    /// - `ScanB_620`: `M30_742_dv3_y32v48_t29` (`mode=30`, `6/16,384 = 3.30/9k`, `CCX=100.26M`, `hmr=4`; kills `L_max=512` FN tail!)
    /// - `F18_620`: `y40/v58/m64/b44/t33` (`kc=1`, `3/16,384 = 1.65/9k`, `fn0=1`, `CCX=239.90M`, `hmr=0`)
    /// - `E5_620`: `y40/v62/m64/b44/t33` (`kc=1`, `4/16,384 = 2.20/9k`, `fn0=1`, `CCX=240.85M`, `hmr=0`)
    /// - `ScanI_620`: `y41/v57/m64/b43/t33` (`0/18,048`, `hmr=0`)
    /// - `ScanBp_620`: `y38/v57/m64/b42/t32` (`1/16,384 = 0.55/9k`, `CCX=60.70M`, `hmr=0`)
    /// - `E1_620`: `y39/v54/m64/b40/t32` (`0/16,384 = 0.00/9k`, `CCX=30.91M`, `hmr=0`)
    /// - `Fp17_620`: `y39/v54/m64/b42/t33` (`0/16,384 = 0.00/9k`, `CCX=32.53M`, `hmr=0`)
    /// 7-scan `[M]` total = `14/16,384 = 7.71/9k <= 8.5` with `Q*T ~ 830-835B` (`< b69fa09 839.32B`!).
    pub fn megav2_lowlam_purenct() -> Self {
        Self {
            scanb_mode: 30,
            f18_y: 40, f18_v: 58, f18_m: 64, f18_b: 44, f18_t: 33,
            e5_y: 40, e5_v: 62, e5_m: 64, e5_b: 44, e5_t: 33,
            si_y: 41, si_v: 57, si_b: 43, si_t: 33, si_bm: 6,
            bp_y: 38, bp_v: 57, bp_b: 42, bp_t: 32, bp_bm: 6,
            e1_y: 39, e1_v: 54, e1_b: 40, e1_t: 32, e1_asym_mode: 2,
            fp17_y: 39, fp17_v: 54, fp17_b: 42, fp17_t: 33,
            experimental_mcx_mbu: false,
        }
    }

    pub fn qt_fortress_75_purenct() -> Self {
        Self {
            scanb_mode: 0,
            f18_y: 40, f18_v: 58, f18_m: 64, f18_b: 43, f18_t: 33,
            e5_y: 40, e5_v: 62, e5_m: 64, e5_b: 43, e5_t: 33,
            si_y: 41, si_v: 57, si_b: 43, si_t: 33, si_bm: 6,
            bp_y: 38, bp_v: 57, bp_b: 42, bp_t: 32, bp_bm: 6,
            e1_y: 39, e1_v: 54, e1_b: 40, e1_t: 32, e1_asym_mode: 2,
            fp17_y: 39, fp17_v: 54, fp17_b: 41, fp17_t: 33,
            experimental_mcx_mbu: false,
        }
    }

    /// **UPGRADED `MID_QT` (`QT_FORTRESS_M14`, pure-NCT `Hmr <= 4,213`, Patch #23!):**
    /// Keeps `scanb_mode = 14` (`M14_448_L512`, `16/16,384 = 8.81/9k`, `even=9, odd=7`, `FINAL=225.62M, ccx=84.28M`)
    /// while upgrading `F18 / E5 / ScanI` to the exact `+1`-bit scale-invariant `m=64, b_in=43, t33` stack (`0 / 24,576`!).
    /// Exact `[M]` delta vs Patch #20: `dFINAL = +59.35M`, `dCCX = +20.74M` (`dQ*T = +12.86B`).
    /// Saves **`-78.90M` FINAL & `-16.54B` `Q*T`** directly over Patch #22 `mid_qt_purenct()`!
    pub fn mid_qt_purenct() -> Self {
        Self::qt_fortress_75_purenct().with_scanb_mode(14)
    }

    /// **LOWEST-`Q*T` VARIANT (`MID_QT_TIGHT`, pure-NCT `Hmr <= 4,213`, Patch #23!):**
    /// Identical to `mid_qt_purenct()` (`M14_448_L512` + `F18/E5 m64 b43 t33`) with `ScanI_620` on `0/28,672`-certified
    /// stock `y40/v56/m64/b42/t32` (`-5.18M` FINAL, `-1.65M` CCX = `-1.02B Q*T`).
    /// Exact `[M]` delta vs Patch #20: `dFINAL = +54.17M`, `dCCX = +19.09M` (`dQ*T = +11.84B`, `-17.56B Q*T` vs P22 `MID_QT`!).
    pub fn mid_qt_tight_purenct() -> Self {
        let mut s = Self::mid_qt_purenct();
        s.si_y = 40; s.si_v = 56; s.si_b = 42; s.si_t = 32; s.si_bm = 6;
        s
    }

    /// **1-LINE FALLBACK (`ULTRA_CPU`, pure-NCT `Hmr <= 4,213`, Patch #23 corrected `[M]` accounting!):**
    /// `ScanB_620 = M0_630_ALLt29` (`mode=0`, `13/16,384 = 7.16/9k`, `FINAL=250.39M, ccx=94.65M, hmr=4`),
    /// `F18_620 = y40/v58/m32/b44/t34` (`1/8,192`; W10 proved `b43` leaks `5/8,192`!),
    /// `E5_620 = y40/v62/m32/b44/t34` (`0/8,192`; W10 proved `b43` leaks `4/8,192`!),
    /// `ScanI_620 = y41/v57/m32/b43/t34` (`0/8,192`), `E1_620 = y40/v55/m32/b42/t33` (`0/4,096`),
    /// `Fp17_620 = y39/v54/m64/b41/t33` (`0/16,384`).
    /// Exact `[M]` delta vs Patch #20: `dFINAL = +184.04M`, `dCCX = +65.58M` (`dQ*T = +40.66B`), th. 7-scan `FP = 6.48`.
    pub fn ultra_cpu_purenct() -> Self {
        Self {
            scanb_mode: 0,
            f18_y: 40, f18_v: 58, f18_m: 32, f18_b: 44, f18_t: 34,
            e5_y: 40, e5_v: 62, e5_m: 32, e5_b: 44, e5_t: 34,
            si_y: 41, si_v: 57, si_b: 43, si_t: 34, si_bm: 5,
            bp_y: 38, bp_v: 57, bp_b: 42, bp_t: 32, bp_bm: 6,
            e1_y: 40, e1_v: 55, e1_b: 42, e1_t: 33, e1_asym_mode: 5,
            fp17_y: 39, fp17_v: 54, fp17_b: 41, fp17_t: 33,
            experimental_mcx_mbu: false,
        }
    }

    /// Override `ScanB_620` block schedule (`0` = M0_630_ALLt29, `6` = M5_346, `13` = M13_L640, `14` = M14_L512, `18` = M18_1366_ALLt30).
    pub fn with_scanb_mode(mut self, mode: u8) -> Self {
        self.scanb_mode = mode;
        self
    }

    /// Opt-in Space-Time research flag (**default `false` = OFF**; DO NOT enable for CPU `eval_circuit` production builds).
    pub fn with_experimental_mcx_mbu(mut self, enabled: bool) -> Self {
        self.experimental_mcx_mbu = enabled;
        self
    }
}

impl Scans620Slots for SuperMerge620ScansSlots {
    fn emit_scan_b_620(&mut self, out: &mut dyn FnMut(Row)) {
        use std::sync::atomic::Ordering;
        let prev = cuts_walkscans_e19::DEV_SCANB_W3_MODE.swap(self.scanb_mode, Ordering::Relaxed);
        cuts_walkscans_e19::emit_b_620_630blk(out);
        cuts_walkscans_e19::DEV_SCANB_W3_MODE.store(prev, Ordering::Relaxed);
    }
    fn emit_e1_620(&mut self, out: &mut dyn FnMut(Row)) {
        use std::sync::atomic::Ordering;
        let prev_m = bigscan_e1_fp17_626::DEV_E1_FP17_ASYM_MODE.swap(self.e1_asym_mode, Ordering::Relaxed);
        let prev_v2 = super::scan_compress_lab::DEV_SCAN_ASYM_V2.swap(2, Ordering::Relaxed);
        let (mbu_cap, mbu_sl) = if self.experimental_mcx_mbu { (19usize, 4096usize) } else { (0, 0) };
        with_m6b_overrides(125, 17, 0, || {
            bigscan_e1_fp17_626::emit_e1_scan_d_620_ex(
                out, true, self.e1_y, self.e1_v, 12, self.e1_b, self.e1_t, mbu_cap, mbu_sl, 0, 0,
            );
        });
        super::scan_compress_lab::DEV_SCAN_ASYM_V2.store(prev_v2, Ordering::Relaxed);
        bigscan_e1_fp17_626::DEV_E1_FP17_ASYM_MODE.store(prev_m, Ordering::Relaxed);
    }
    fn emit_f18_620(&mut self, out: &mut dyn FnMut(Row)) {
        use std::sync::atomic::Ordering;
        let prev_v2 = super::scan_compress_lab::DEV_SCAN_ASYM_V2.swap(6, Ordering::Relaxed);
        let (mbu_cap, mbu_sl) = if self.experimental_mcx_mbu { (18usize, 32768usize) } else { (0, 0) };
        with_m6b_overrides(131, 20, 4, || {
            bigscan_f18_626::emit_f18_620_ex(
                out, self.f18_y, self.f18_v, 13, self.f18_m, self.f18_b, self.f18_t, mbu_cap, mbu_sl, 0, 0,
            );
        });
        super::scan_compress_lab::DEV_SCAN_ASYM_V2.store(prev_v2, Ordering::Relaxed);
    }
    fn emit_scan_i_620(&mut self, out: &mut dyn FnMut(Row)) {
        use std::sync::atomic::Ordering;
        let prev_v2 = super::scan_compress_lab::DEV_SCAN_ASYM_V2.swap(6, Ordering::Relaxed);
        let prev_mbu = cuts_walkscans_e19::DEV_WS_MCX_MBU_CAP.swap(
            if self.experimental_mcx_mbu { 19 } else { 0 }, Ordering::Relaxed,
        );
        cuts_walkscans_e19::emit_i_620(out, self.si_y, self.si_v, self.si_b, self.si_t, self.si_bm);
        cuts_walkscans_e19::DEV_WS_MCX_MBU_CAP.store(prev_mbu, Ordering::Relaxed);
        super::scan_compress_lab::DEV_SCAN_ASYM_V2.store(prev_v2, Ordering::Relaxed);
    }
    fn emit_scan_bp_620(&mut self, out: &mut dyn FnMut(Row)) {
        use std::sync::atomic::Ordering;
        let prev_v2 = super::scan_compress_lab::DEV_SCAN_ASYM_V2.swap(2, Ordering::Relaxed);
        let prev_mbu = cuts_walkscans_e19::DEV_WS_MCX_MBU_CAP.swap(
            if self.experimental_mcx_mbu { 17 } else { 0 }, Ordering::Relaxed,
        );
        cuts_walkscans_e19::emit_bp_620(out, self.bp_y, self.bp_v, self.bp_b, self.bp_t, self.bp_bm, 2);
        cuts_walkscans_e19::DEV_WS_MCX_MBU_CAP.store(prev_mbu, Ordering::Relaxed);
        super::scan_compress_lab::DEV_SCAN_ASYM_V2.store(prev_v2, Ordering::Relaxed);
    }
    fn emit_e5_620(&mut self, out: &mut dyn FnMut(Row)) {
        use std::sync::atomic::Ordering;
        let prev_v2 = super::scan_compress_lab::DEV_SCAN_ASYM_V2.swap(6, Ordering::Relaxed);
        let (mbu_cap, mbu_sl) = if self.experimental_mcx_mbu { (16usize, 32768usize) } else { (0, 0) };
        with_m6b_overrides(131, 20, 0, || {
            bigscan_e5_626::emit_e5_scan_dp_620_cfg(
                out, self.e5_y, self.e5_v, self.e5_m, self.e5_b, self.e5_t, mbu_cap, mbu_sl, 0, 0,
            );
        });
        super::scan_compress_lab::DEV_SCAN_ASYM_V2.store(prev_v2, Ordering::Relaxed);
    }
    fn emit_fp17_620(&mut self, out: &mut dyn FnMut(Row)) {
        use std::sync::atomic::Ordering;
        // Strictly keep `Fp17` on proven `y_cl = 39` + `V2 = 2` (`0 / 16,384` in W7-FP-4S)!
        let prev_m = bigscan_e1_fp17_626::DEV_E1_FP17_ASYM_MODE.swap(2, Ordering::Relaxed);
        let prev_v2 = super::scan_compress_lab::DEV_SCAN_ASYM_V2.swap(2, Ordering::Relaxed);
        let (mbu_cap, mbu_sl) = if self.experimental_mcx_mbu { (19usize, 4096usize) } else { (0, 0) };
        with_m6b_overrides(125, 17, 0, || {
            bigscan_e1_fp17_626::emit_fp17_620_ex(
                out, true, self.fp17_y, self.fp17_v, 12, self.fp17_b, self.fp17_t, mbu_cap, mbu_sl, 0, 0,
            );
        });
        super::scan_compress_lab::DEV_SCAN_ASYM_V2.store(prev_v2, Ordering::Relaxed);
        bigscan_e1_fp17_626::DEV_E1_FP17_ASYM_MODE.store(prev_m, Ordering::Relaxed);
    }
    fn emit_scan_ip_620(&mut self, out: &mut dyn FnMut(Row)) {
        scan_ip_linear::emit_ip_linear_620(out);
    }
}

// ===========================================================================
// Streaming Pipeline & 3-Sim Verification (`Q = 620`, `max_q <= 619`)
// ===========================================================================

/// Patch 23 `[Q619/Q620-QT]` Clean 5-Winner Pure-NCT Super-Stack:
/// Unthrottles the 5 proven zero-measurement Toffoli winners (`affine`, `group`, `join_merge`,
/// `A1.1/A1.2 OFF`, `OpFoldSink::new_q624_prod` 2T-pipelined) while keeping `no_fanout=true` and
/// `no_peep_expand=true` (avoiding their +68k T downstream poison).
/// Measured `[M]` on 4-family cross-section: `-5.732%` Toffolis vs V5.1 (`-1.479%` below IR-OFF,
/// `-0.98%` extra T cut on top of Patch 21b/22) while STILL reducing total ops (`-0.844%` vs V5.1)
/// with 0 extra measurements (`PURE_NCT`) and `max_q <= 619`.
/// Inert override: `DEV_Q620_QT_SUPERSTACK=0` reproduces stock ops-first `PURE_NCT` bit-for-bit.
pub const LEVER_Q620_QT_SUPERSTACK: bool = true;

#[inline]
pub fn q620_qt_superstack_enabled() -> bool {
    match std::env::var("DEV_Q620_QT_SUPERSTACK").as_deref() {
        Ok("0") | Ok("false") | Ok("FALSE") => false,
        Ok("1") | Ok("true") | Ok("TRUE") => true,
        _ => LEVER_Q620_QT_SUPERSTACK,
    }
}

pub fn stream_circuit_620_pp<W: Walks620Slots, S: Scans620Slots, B: Big4_620Slots, F: FnMut(&[Row])>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    cfg: StreamPostConfig,
    pp: Q623PostCfg,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    assert_eq!(cfg.max_width, TARGET_WIDTH_620, "stream_circuit_620 requires max_width==620");

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    super::cl::CL_SHARED_CACHE_INTEGRATED.store(true, Ordering::Relaxed);
    super::ir_compress::apply_a3_scan_levers(!pp.join_merge);
    if q620_qt_superstack_enabled() && pp.is_pure() {
        post_pass::set_pp_qt_pure_nct();
    } else {
        post_pass::set_pp_ops_flags(true, true, true, !pp.peep_expand, true, !pp.join_merge, false);
    }

    let lay125 = layout_canonical_620(125);
    let mut dirty128_for_cneg: Vec<u16> = Vec::with_capacity(128);
    dirty128_for_cneg.extend_from_slice(&lay125.r);
    dirty128_for_cneg.extend_from_slice(&lay125.pass[0..3]); // q505..508, disjoint from y(249..505), clean(125..249), sigma(619)

    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(TARGET_WIDTH_620);
            sp.push_slice(&rows);
            eprintln!("  [SEG {:02}/28] {:<26} raw_ops={:11} cum_raw={:11}", pieces.len() + 1, $name, len, raw_seen);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: TARGET_WIDTH_620 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(TARGET_WIDTH_620);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            eprintln!("  [SEG {:02}/28] {:<26} raw_ops={:11} cum_raw={:11}", pieces.len() + 1, $name, n, raw_seen);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: TARGET_WIDTH_620 });
        }};
    }

    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        compress_patch0_cl_620(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    push_stream!("seg01_Walk1_620", |emit: &mut dyn FnMut(Row)| walks.emit_w1_620(emit));
    push_stream!("seg02_ScanB_620", |emit: &mut dyn FnMut(Row)| scans.emit_scan_b_620(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_b_to_i2_620(&mut g);
        push_vec!("seg03_Seam_B_to_I2_620", g);
    }
    {
        let i2 = big4.emit_i2_620();
        push_vec!("seg04_ITEM2_620", i2);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_620(Q620_BIG4_SIGMA, &lay125.y, &lay125.clean[..35], &dirty128_for_cneg, &mut cneg);
        push_vec!("seg05_CNEG_I2_620", cneg);
    }
    push_stream!("seg06_E1ScanD_620", |emit: &mut dyn FnMut(Row)| scans.emit_e1_620(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_e1_to_i4_620(&mut g);
        push_vec!("seg07_Seam_E1_to_I4_620", g);
    }
    {
        let i4 = big4.emit_i4_620();
        push_vec!("seg08_ITEM4_620", i4);
    }
    push_stream!("seg09_F18_620", |emit: &mut dyn FnMut(Row)| scans.emit_f18_620(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_f18_to_w2_620(&mut g);
        push_vec!("seg10_Seam_F18_to_W2_620", g);
    }
    push_stream!("seg11_Walk2_620", |emit: &mut dyn FnMut(Row)| walks.emit_w2_620(emit));
    push_stream!("seg12_ScanI_620", |emit: &mut dyn FnMut(Row)| scans.emit_scan_i_620(emit));
    push_stream!("seg13_Mid_u1_to_zdiff_620", |emit: &mut dyn FnMut(Row)| emit_mid_u1_to_zdiff_625(emit));
    {
        let mut g = Vec::with_capacity(32);
        emit_seam_mid_to_w3_620(256, &mut g);
        push_vec!("seg14_Seam_Mid_to_W3_620", g);
    }
    push_stream!("seg15_Walk3_620", |emit: &mut dyn FnMut(Row)| walks.emit_w3_620(emit));
    push_stream!("seg16_ScanBp_620", |emit: &mut dyn FnMut(Row)| scans.emit_scan_bp_620(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_bp_to_i10_620(&mut g);
        push_vec!("seg17_Seam_Bp_to_I10_620", g);
    }
    {
        let i10 = big4.emit_i10_620();
        push_vec!("seg18_ITEM10_620", i10);
    }
    push_stream!("seg19_E5ScanDp_620", |emit: &mut dyn FnMut(Row)| scans.emit_e5_620(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_e5_to_i12_620(&mut g);
        push_vec!("seg20_Seam_E5_to_I12_620", g);
    }
    {
        let i12 = big4.emit_i12_620();
        push_vec!("seg21_ITEM12_620", i12);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q620_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_620(Q620_BIG4_SIGMA, &lay125.y, &lay125.clean[..35], &dirty128_for_cneg, &mut cneg);
        cneg.push([6, Q620_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12_620", cneg);
    }
    push_stream!("seg23_Fp17_620", |emit: &mut dyn FnMut(Row)| scans.emit_fp17_620(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_fp17_to_w4_620(&mut g);
        push_vec!("seg24_Seam_Fp17_to_W4_620", g);
    }
    push_stream!("seg25_Walk4_620", |emit: &mut dyn FnMut(Row)| walks.emit_w4_620(emit));
    push_stream!("seg26_ScanIp_620", |emit: &mut dyn FnMut(Row)| scans.emit_scan_ip_620(emit));
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15_620", p15);
    }

    let post = sp.finish();
    let saved_no_join = crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.load(Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(saved_no_join, Ordering::Relaxed);
    super::ir_compress::reset_a3_scan_levers();
    super::cl::CL_SHARED_CACHE_INTEGRATED.store(false, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < TARGET_WIDTH_620 as u16, "stream_circuit_620: max_q={} >= 620", post.max_q);
    StreamCircuitReport { pieces, post, use_r2_spare: false, use_r3_spare: false }
}

pub fn build_620_streaming_pp<W: Walks620Slots, S: Scans620Slots, B: Big4_620Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    pp: Q623PostCfg,
    write_ops: bool,
    enforce_cap: bool,
) -> (StreamCircuitReport, algebra::Stats, u64, u64) {
    use std::sync::{atomic::Ordering, mpsc};
    use std::time::Instant;

    let t0 = Instant::now();
    let threads: usize = std::thread::available_parallelism().map(|n| n.get().clamp(4, 16)).unwrap_or(8);

    post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    let qt_super = q620_qt_superstack_enabled() && pp.is_pure();
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge && !qt_super, Ordering::Relaxed);
    crate::point_add::ir_compress::apply_a1_post_levers(!pp.join_merge && !qt_super);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_620,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: false,
        ..StreamPostConfig::default()
    };

    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats) = std::thread::scope(|sc| {
        let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(8);

        let h_alg = std::thread::Builder::new()
            .name("q620-prod-alg".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rows: &[Row]| {
                    if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
                });
                while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .name("q620-prod-rowa".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_620, |rows: &[Row]| {
                    if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_tail_fold = std::thread::Builder::new()
            .name("q620-prod-tailfold".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (tail_stats, wc_stats, fold_stats) = {
                    let mut comp = crate::point_add::ir_compress::OpsFirstCompressSink::new(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            tx_ops.send(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536))).expect("tx_ops");
                        }
                    });
                    let (t_st, w_st, f_st) = {
                        let mut push_comp = |op: &crate::circuit::Op| { comp.push_op(op); };
                        let mut fold = if qt_super {
                            crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(&mut push_comp)
                        } else {
                            crate::point_add::row_a_post::almond_post::OpFoldSink::new_q622_ops_first(&mut push_comp)
                        };
                        let (t_st, w_st) = {
                            let mut wc = post_pass::WholeCleanupSink::new(
                                TARGET_WIDTH_620,
                                post_pass::WHOLE_CLEANUP_SCRATCH,
                                pp.whole_cln_cap,
                                |rows: &[Row]| fold.push_rows(rows),
                            );
                            let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| wc.push_slice(rows));
                            while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                            (tail_sink.finish(), wc.finish())
                        };
                        (t_st, w_st, fold.finish())
                    };
                    let c_st = comp.finish();
                    if !op_buf.is_empty() { tx_ops.send(op_buf).expect("tx_ops final"); }
                    let mut f_adj = f_st;
                    f_adj.out_ops = c_st.out_ops;
                    f_adj.out_ccx = c_st.out_ccx;
                    f_adj.out_ccz = c_st.out_ccz;
                    f_adj.out_hmr = c_st.out_hmr;
                    f_adj.max_q = c_st.max_q;
                    f_adj.max_bit = c_st.max_bit;
                    f_adj.depth = c_st.depth;
                    (t_st, w_st, f_adj)
                };
                drop(tx_ops);
                (tail_stats, wc_stats, fold_stats)
            })
            .expect("spawn h_tail_fold");

        let h_writer = std::thread::Builder::new()
            .name("q620-prod-writer".into())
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

        let report = stream_circuit_620_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
            if !chunk.is_empty() { tx_alg.send(chunk.to_vec()).expect("tx_alg"); }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, wc_stats, fold_stats) = h_tail_fold.join().expect("h_tail_fold");
        h_writer.join().expect("h_writer");
        (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats)
    });
    crate::point_add::ir_compress::reset_a1_post_levers();
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
    post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);

    let tail_len = post_pass::tail_rows().len() as u64;
    let final_total = fold_stats.out_ops + tail_len;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    eprintln!(
        "\n=== BUILD_620_STREAMING COMPLETE ({:.2}s, threads={}, preset={}) ===",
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
        "  algebra   : in={} -> out={} (saved={}) | row_a_post: out={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) | tail_schn: out={} | whole_cln: out={} (meas={} elig={} simp={})",
        alg_stats.in_rows, alg_stats.out_rows, alg_stats.in_rows.saturating_sub(alg_stats.out_rows),
        row_a_stats.out_rows, row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1, wc_stats.simpler_ccx
    );
    eprintln!(
        "  FINAL 620Q: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total, tail_len, static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        620u128 * (static_t as u128),
        fold_stats.out_hmr, fold_stats.max_q + 1, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth
    );
    eprintln!(
        "[M] Q620_BUILD_SUMMARY pp={} FINAL={} T={} hmr={} max_q={} max_bit={} depth={} QxT={}",
        pp.name, final_total, static_t, fold_stats.out_hmr, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth,
        620u128 * (static_t as u128)
    );
    assert!(fold_stats.max_q <= 619, "build_620: expected max_q<=619 (620Q), got {}", fold_stats.max_q);
    assert!(fold_stats.max_bit <= 65534, "build_620: max_bit={} > 65534", fold_stats.max_bit);
    assert_eq!(fold_stats.depth, 0, "build_620: final depth={} != 0", fold_stats.depth);
    if enforce_cap {
        assert!(final_total <= HARD_OP_CAP_620, "build_620: final_total={} > {}!", final_total, HARD_OP_CAP_620);
    }
    (report, alg_stats, final_total, static_t)
}

/// Production entrypoint for `Q = 620` (`max_q <= 619`, Pure-NCT) streaming circuit builder.
/// Compile-time default scan preset for `Q = 620` Super-Merge (`"mid_qt"` = `SuperMerge620ScansSlots::mid_qt_purenct()`).
/// Inert dev override: `DEV_Q620_SCAN_PRESET` in `{"prod", "mid_qt", "mid_qt_m14", "mid_qt_tight", "mid_qt_tight_m14", "ultra_cpu"}`.
pub const Q620_SUPERMERGE_DEFAULT_PRESET: &str = "megav2_lowlam";

#[inline]
pub fn active_q620_scan_preset() -> String {
    std::env::var("DEV_Q620_SCAN_PRESET").unwrap_or_else(|_| Q620_SUPERMERGE_DEFAULT_PRESET.to_string())
}

pub fn build_620_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats, u64, u64) {
    std::thread::Builder::new()
        .name("q620-prod-main".into())
        .stack_size(32 << 20)
        .spawn(|| {
            let mut walks = Prod620WalksSlots::default_prod();
            let mut big4 = Prod620Big4Slots;
            let preset = active_q620_scan_preset();
            eprintln!("[M] Q620_SUPERMERGE_PRESET={}", preset);
            match preset.as_str() {
                "prod" => {
                    let mut scans = Prod620ScansSlots::default_prod();
                    build_620_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
                }
                "mid_qt_m14" => {
                    let mut scans = SuperMerge620ScansSlots::mid_qt_purenct().with_scanb_mode(14);
                    build_620_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
                }
                "mid_qt_tight" => {
                    let mut scans = SuperMerge620ScansSlots::mid_qt_tight_purenct();
                    build_620_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
                }
                "mid_qt_tight_m14" => {
                    let mut scans = SuperMerge620ScansSlots::mid_qt_tight_purenct().with_scanb_mode(14);
                    build_620_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
                }
                "ultra_cpu" => {
                    let mut scans = SuperMerge620ScansSlots::ultra_cpu_purenct();
                    build_620_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
                }
                "mid_qt" => {
                    let mut scans = SuperMerge620ScansSlots::mid_qt_purenct();
                    build_620_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
                }
                "qt_fortress_75" => {
                    let mut scans = SuperMerge620ScansSlots::qt_fortress_75_purenct();
                    build_620_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
                }
                "megav2_lowlam" => {
                    let mut scans = SuperMerge620ScansSlots::megav2_lowlam_purenct();
                    build_620_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
                }
                other => panic!("unknown DEV_Q620_SCAN_PRESET={:?}", other),
            }
        })
        .expect("spawn q620-prod-main")
        .join()
        .expect("q620-prod-main panicked")
}

/// Full 28-segment `Q = 620` (`max_q <= 619`) live 3-Simulator verification
/// (`SIM A` `b768=all-1s`, `SIM B` `b768=0`, `SIM C` `b768=0xaaaa`).
pub fn verify_whole_circuit_620_3sim_pp<W: Walks620Slots, S: Scans620Slots, B: Big4_620Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    pp: Q623PostCfg,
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
    let threads: usize = std::thread::available_parallelism().map(|n| n.get().clamp(4, 8)).unwrap_or(4);

    let mut xof_pts = xof_seeded(b"q620-whole-circuit-3sim-live-v1");
    let pts = Arc::new(generate_test_points(&mut xof_pts, 64, 4));
    assert!(pts.targets.len() >= 64);

    let tail_rows = Arc::new(post_pass::tail_rows());
    post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    let qt_super = q620_qt_superstack_enabled() && pp.is_pure();
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge && !qt_super, Ordering::Relaxed);
    crate::point_add::ir_compress::apply_a1_post_levers(!pp.join_merge && !qt_super);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_620,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: false,
        ..StreamPostConfig::default()
    };

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum PoisonMode { None, DropFirstCondZ, FlipFinalAncilla }

    struct SimOut {
        qubits: Vec<u64>,
        bits: Vec<u64>,
        phase: u64,
        reg_q: [Vec<QubitId>; 2],
        snap_q: Vec<u64>,
        snap_ph: u64,
        b768_injected: bool,
        z_poison_dropped: bool,
        z_poison_bit: usize,
        anc_poison_q: usize,
    }

    let spawn_sim = |name_tag: &'static str,
                     rng_tag: &'static [u8],
                     b768_override: Option<u64>,
                     poison: PoisonMode,
                     rx: mpsc::Receiver<Arc<Vec<crate::circuit::Op>>>,
                     pts_c: Arc<quantum_ecc::eval_stream::TestPoints>,
                     tail_c: Arc<Vec<Row>>|
     -> std::thread::JoinHandle<SimOut> {
        std::thread::Builder::new()
            .name(format!("sim620-{name_tag}"))
            .stack_size(16 << 20)
            .spawn(move || {
                let mut h = Shake256::default();
                h.update(rng_tag);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(TARGET_WIDTH_620, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
                let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
                let mut initialized = false;
                let mut b768_injected = false;
                let mut z_poison_dropped = false;
                let mut z_poison_bit = 0usize;
                let mut anc_poison_q = 0usize;
                let mut cond_bits: Vec<usize> = Vec::with_capacity(8);
                let mut sim_cond_depth = 0usize;
                let mut sim_rows_seen = 0usize;
                let mut snap_q = vec![0u64; TARGET_WIDTH_620];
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
                                if sim_cond_depth == 0 && sim_rows_seen + i >= 1_000_000 && op.c_condition == BitId(768) {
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
                            if poison == PoisonMode::DropFirstCondZ {
                                cond_bits.clear();
                                for op in &buf[pos_push..] {
                                    if op.kind == OperationType::PushCondition {
                                        cond_bits.push(op.c_condition.0 as usize);
                                    } else if op.kind == OperationType::PopCondition {
                                        cond_bits.pop();
                                    }
                                }
                            }
                            sim.apply_chunk(&mut exec, buf[pos_push..].iter());
                            b768_injected = true;
                            continue;
                        }
                    }
                    if poison == PoisonMode::DropFirstCondZ && b768_injected && !z_poison_dropped {
                        let mut seg_start = 0usize;
                        for (i, op) in buf.iter().enumerate() {
                            if op.kind == OperationType::PushCondition {
                                cond_bits.push(op.c_condition.0 as usize);
                            } else if op.kind == OperationType::PopCondition {
                                cond_bits.pop();
                            } else if op.kind == OperationType::Z {
                                sim.apply_chunk(&mut exec, buf[seg_start..i].iter());
                                let mut active = cond_bits.iter().fold(u64::MAX, |m, &cb| m & sim.bits[cb]);
                                let mut cbit = cond_bits.last().copied().unwrap_or(0);
                                if op.c_condition != crate::circuit::NO_BIT {
                                    active &= sim.bits[op.c_condition.0 as usize];
                                    cbit = op.c_condition.0 as usize;
                                }
                                if (op.c_condition != crate::circuit::NO_BIT || cond_bits.len() >= 2)
                                    && (sim.qubits[op.q_target.0 as usize] & active).count_ones() >= 8
                                {
                                    z_poison_dropped = true;
                                    z_poison_bit = cbit;
                                    seg_start = i + 1;
                                    break;
                                }
                                sim.apply_chunk(&mut exec, buf[i..=i].iter());
                                seg_start = i + 1;
                            }
                        }
                        if seg_start < buf.len() {
                            sim.apply_chunk(&mut exec, buf[seg_start..].iter());
                        }
                        continue;
                    }
                    sim.apply_chunk(&mut exec, buf.iter());
                }
                let tail_ops: Vec<crate::circuit::Op> = tail_c.iter().map(|&r| row_to_op(r)).collect();
                sim.apply_chunk(&mut exec, tail_ops.iter());
                if poison == PoisonMode::FlipFinalAncilla {
                    let mut out_q = vec![false; TARGET_WIDTH_620];
                    for &qid in reg_q[0].iter().chain(reg_q[1].iter()) {
                        out_q[qid.0 as usize] = true;
                    }
                    let q_anc = (0..TARGET_WIDTH_620).find(|&q| !out_q[q]).expect("ancilla qubit");
                    let x_anc = row_to_op([6, q_anc as u16, NONE, NONE]);
                    sim.apply_chunk(&mut exec, std::iter::once(&x_anc));
                    anc_poison_q = q_anc;
                }
                SimOut {
                    qubits: sim.qubits,
                    bits: sim.bits,
                    phase: sim.phase,
                    reg_q,
                    snap_q,
                    snap_ph,
                    b768_injected,
                    z_poison_dropped,
                    z_poison_bit,
                    anc_poison_q,
                }
            })
            .expect("spawn sim620")
    };

    let (tx_sa, rx_sa) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sb, rx_sb) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sc, rx_sc) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sp, rx_sp) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sq, rx_sq) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let h_sim_a = spawn_sim("A", b"q620-3sim-A-all1", None, PoisonMode::None, rx_sa, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_b = spawn_sim("B", b"q620-3sim-B-zero", Some(0u64), PoisonMode::None, rx_sb, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_c = spawn_sim("C", b"q620-3sim-C-aaaa", Some(0xaaaa_aaaa_aaaa_aaaa_u64), PoisonMode::None, rx_sc, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_p = spawn_sim("P", b"q620-3sim-A-all1", None, PoisonMode::DropFirstCondZ, rx_sp, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_q = spawn_sim("Q", b"q620-3sim-A-all1", None, PoisonMode::FlipFinalAncilla, rx_sq, Arc::clone(&pts), Arc::clone(&tail_rows));

    let mut b65532_touched = 0usize;
    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats) = std::thread::scope(|sc| {
        let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(8);

        let h_alg = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rows: &[Row]| {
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
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_620, |rows: &[Row]| {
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
                    tx_sc.send(Arc::clone(&arc)).expect("tx_sc");
                    tx_sp.send(Arc::clone(&arc)).expect("tx_sp");
                    tx_sq.send(arc).expect("tx_sq");
                };
                let (tail_stats, wc_stats, fold_stats) = {
                    let mut comp = crate::point_add::ir_compress::OpsFirstCompressSink::new(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            let full = std::mem::replace(&mut op_buf, Vec::with_capacity(65_536));
                            send_all(full);
                        }
                    });
                    let (t_st, w_st, f_st) = {
                        let mut push_comp = |op: &crate::circuit::Op| { comp.push_op(op); };
                        let mut fold = if qt_super {
                            crate::point_add::row_a_post::almond_post::OpFoldSink::new_q624_prod(&mut push_comp)
                        } else {
                            crate::point_add::row_a_post::almond_post::OpFoldSink::new_q622_ops_first(&mut push_comp)
                        };
                        let (t_st, w_st) = {
                            let mut wc = post_pass::WholeCleanupSink::new(
                                TARGET_WIDTH_620,
                                post_pass::WHOLE_CLEANUP_SCRATCH,
                                pp.whole_cln_cap,
                                |rows: &[Row]| fold.push_rows(rows),
                            );
                            let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| wc.push_slice(rows));
                            while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                            (tail_sink.finish(), wc.finish())
                        };
                        (t_st, w_st, fold.finish())
                    };
                    let c_st = comp.finish();
                    send_all(op_buf);
                    let mut f_adj = f_st;
                    f_adj.out_ops = c_st.out_ops;
                    f_adj.out_ccx = c_st.out_ccx;
                    f_adj.out_ccz = c_st.out_ccz;
                    f_adj.out_hmr = c_st.out_hmr;
                    f_adj.max_q = c_st.max_q;
                    f_adj.max_bit = c_st.max_bit;
                    f_adj.depth = c_st.depth;
                    (t_st, w_st, f_adj)
                };
                drop(tx_sa);
                drop(tx_sb);
                drop(tx_sc);
                drop(tx_sp);
                drop(tx_sq);
                (tail_stats, wc_stats, fold_stats)
            })
            .expect("spawn h_tail_fold");

        let report = stream_circuit_620_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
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
    crate::point_add::ir_compress::reset_a1_post_levers();
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
    post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);

    let sim_a = h_sim_a.join().expect("h_sim_a");
    let sim_b = h_sim_b.join().expect("h_sim_b");
    let sim_c = h_sim_c.join().expect("h_sim_c");
    let sim_p = h_sim_p.join().expect("h_sim_p");
    let sim_q = h_sim_q.join().expect("h_sim_q");
    assert!(
        sim_a.b768_injected && sim_b.b768_injected && sim_c.b768_injected && sim_p.b768_injected && sim_q.b768_injected,
        "never observed Patch(0) open PushCondition(b768)!"
    );
    assert!(sim_p.z_poison_dropped, "SIM P never encountered an active conditional Z gate after b768!");
    let reg_q = &sim_a.reg_q;
    let tail = &*tail_rows;

    let mut is_out_q = [false; TARGET_WIDTH_620];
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
    let anc_err_a: usize = (0..TARGET_WIDTH_620).filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0).count();
    let dirty_a_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_62550: u64 = sim_a.bits[62_550] | sim_a.bits[62_551];
    let dirty_a_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_big4: u64 = (64_100..=65_031).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_65500: u64 = sim_a.bits[65_500] | sim_a.bits[65_501];
    let dirty_a_65532: u64 = sim_a.bits[65_532];
    let dirty_a_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_a.bits[b]);

    let mut leak_b_q = 0u64;
    for q in 0..TARGET_WIDTH_620 { leak_b_q |= sim_b.qubits[q] ^ sim_b.snap_q[q]; }
    let leak_b_ph = sim_b.phase ^ sim_b.snap_ph;
    let dirty_b_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_b.bits[b]);
    let dirty_b_62550: u64 = sim_b.bits[62_550] | sim_b.bits[62_551];
    let dirty_b_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_b.bits[b]);
    let dirty_b_big4: u64 = (64_100..=65_031).fold(0u64, |a, b| a | sim_b.bits[b]);
    let dirty_b_65500: u64 = sim_b.bits[65_500] | sim_b.bits[65_501];
    let dirty_b_65532: u64 = sim_b.bits[65_532];
    let dirty_b_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_b.bits[b]);

    let en_c: u64 = 0xaaaa_aaaa_aaaa_aaaa;
    let dis_c: u64 = !en_c;
    let pm_c = check_ec(&sim_c) & en_c;
    let ph_err_c = (sim_c.phase & pm_c).count_ones();
    let anc_err_c: usize = (0..TARGET_WIDTH_620).filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0).count();
    let mut leak_c_dis_q = 0u64;
    for q in 0..TARGET_WIDTH_620 { leak_c_dis_q |= (sim_c.qubits[q] ^ sim_c.snap_q[q]) & dis_c; }
    let leak_c_dis_ph = (sim_c.phase ^ sim_c.snap_ph) & dis_c;
    let dirty_c_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_62550: u64 = sim_c.bits[62_550] | sim_c.bits[62_551];
    let dirty_c_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_big4: u64 = (64_100..=65_031).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_65500: u64 = sim_c.bits[65_500] | sim_c.bits[65_501];
    let dirty_c_65532: u64 = sim_c.bits[65_532];
    let dirty_c_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_c.bits[b]);

    let final_total = fold_stats.out_ops + tail.len() as u64;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    eprintln!("\n=== [M] Q=620 WHOLE-CIRCUIT 3-SIM LIVE VERIFICATION ({:.1}s, preset={}) ===", t0.elapsed().as_secs_f64(), pp.name);
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) -> tail={} -> wc={} (meas={} elig={}) -> FINAL={} (+{} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={} | b65532_up={}",
        report.post.raw_ops, report.post.post_ops, alg_stats.out_rows, row_a_stats.out_rows,
        row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1,
        final_total, tail.len(), static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        620u128 * (static_t as u128),
        fold_stats.out_hmr, fold_stats.max_q + 1, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth, b65532_touched
    );
    eprintln!(
        "  SIM A (b768=all-1s): PASS={}/64 ph_err={} anc_err={} | cl_512_9985={:#x} cl_62550={:#x} cl_walk={:#x} cl_big4={:#x} cl_65532={:#x} cl_hi={:#x}",
        pm_a.count_ones(), ph_err_a, anc_err_a, dirty_a_b512, dirty_a_62550, dirty_a_walk, dirty_a_big4, dirty_a_65532, dirty_a_hi
    );
    eprintln!(
        "  SIM B (b768=0x0000): q_leak={:#x} ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_walk={:#x} cl_big4={:#x} cl_65532={:#x} cl_hi={:#x}",
        leak_b_q, leak_b_ph, dirty_b_b512, dirty_b_62550, dirty_b_walk, dirty_b_big4, dirty_b_65532, dirty_b_hi
    );
    let pm_p = check_ec(&sim_p);
    let ph_err_p = (sim_p.phase & pm_p).count_ones();
    let anc_err_p: usize = (0..TARGET_WIDTH_620).filter(|&q| !is_out_q[q] && (sim_p.qubits[q] & pm_p) != 0).count();
    let pm_q = check_ec(&sim_q);
    let ph_err_q = (sim_q.phase & pm_q).count_ones();
    let anc_err_q: usize = (0..TARGET_WIDTH_620).filter(|&q| !is_out_q[q] && (sim_q.qubits[q] & pm_q) != 0).count();
    eprintln!(
        "  SIM C (b768=0xaaaa): PASS={}/32 ph_err={} anc_err={} | dis_q_leak={:#x} dis_ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_walk={:#x} cl_big4={:#x} cl_65532={:#x} cl_hi={:#x}",
        pm_c.count_ones(), ph_err_c, anc_err_c, leak_c_dis_q, leak_c_dis_ph, dirty_c_b512, dirty_c_62550, dirty_c_walk, dirty_c_big4, dirty_c_65532, dirty_c_hi
    );
    eprintln!(
        "  SIM P (1-bit Z_c phase-poison, c_bit={}): PASS={}/64 ph_err_caught={}/64 anc_err={}",
        sim_p.z_poison_bit, pm_p.count_ones(), ph_err_p, anc_err_p
    );
    eprintln!(
        "  SIM Q (1-bit ancilla X-poison, q_anc={}): PASS={}/64 ph_err={} anc_err_caught={}",
        sim_q.anc_poison_q, pm_q.count_ones(), ph_err_q, anc_err_q
    );

    assert!(fold_stats.max_q <= 619, "max_q={} > 619 (620Q)!", fold_stats.max_q);
    assert!(final_total <= HARD_OP_CAP_620, "FINAL ops {} > 4,000,000,000!", final_total);
    assert!(fold_stats.max_bit <= 65534, "max_bit={} > 65534!", fold_stats.max_bit);
    assert_eq!(fold_stats.depth, 0, "final depth != 0!");
    assert_eq!(b65532_touched, 0, "reserved bit 65532 touched upstream of RowAChainSink!");
    assert!(pm_a.count_ones() >= 60, "Sim A PASS too low: {}/64", pm_a.count_ones());
    assert_eq!(ph_err_a, 0, "Sim A phase error!");
    assert_eq!(anc_err_a, 0, "Sim A ancilla error!");
    assert_eq!(dirty_a_b512, 0, "Sim A dirty b512..=9985!");
    assert_eq!(dirty_a_62550, 0, "Sim A dirty b62550!");
    assert_eq!(dirty_a_walk, 0, "Sim A dirty b62552..=63999!");
    assert_eq!(dirty_a_big4, 0, "Sim A dirty b64100..=65031!");
    assert_eq!(dirty_a_65500, 0, "Sim A dirty b65500/65501!");
    assert_eq!(dirty_a_65532, 0, "Sim A dirty b65532!");
    assert_eq!(dirty_a_hi, 0, "Sim A dirty b65032..=65534!");
    assert_eq!(leak_b_q, 0, "Sim B qubit leak!");
    assert_eq!(leak_b_ph, 0, "Sim B phase leak!");
    assert_eq!(dirty_b_b512, 0, "Sim B dirty b512..=9985!");
    assert_eq!(dirty_b_62550, 0, "Sim B dirty b62550!");
    assert_eq!(dirty_b_walk, 0, "Sim B dirty b62552..=63999!");
    assert_eq!(dirty_b_big4, 0, "Sim B dirty b64100..=65031!");
    assert_eq!(dirty_b_65500, 0, "Sim B dirty b65500/65501!");
    assert_eq!(dirty_b_65532, 0, "Sim B dirty b65532!");
    assert_eq!(dirty_b_hi, 0, "Sim B dirty b65032..=65534!");
    assert!(pm_c.count_ones() >= 28, "Sim C enabled PASS too low: {}/32", pm_c.count_ones());
    assert_eq!(ph_err_c, 0, "Sim C phase error!");
    assert_eq!(anc_err_c, 0, "Sim C ancilla error!");
    assert_eq!(leak_c_dis_q, 0, "Sim C disabled qubit leak!");
    assert_eq!(leak_c_dis_ph, 0, "Sim C disabled phase leak!");
    assert_eq!(dirty_c_b512, 0, "Sim C dirty b512..=9985!");
    assert_eq!(dirty_c_62550, 0, "Sim C dirty b62550!");
    assert_eq!(dirty_c_walk, 0, "Sim C dirty b62552..=63999!");
    assert_eq!(dirty_c_big4, 0, "Sim C dirty b64100..=65031!");
    assert_eq!(dirty_c_65500, 0, "Sim C dirty b65500/65501!");
    assert_eq!(dirty_c_65532, 0, "Sim C dirty b65532!");
    assert_eq!(dirty_c_hi, 0, "Sim C dirty b65032..=65534!");
    assert_eq!(pm_p, pm_a, "SIM P 1-bit Z_c poison altered classical output mask!");
    assert_eq!(anc_err_p, 0, "SIM P 1-bit Z_c poison altered ancilla cleanliness!");
    assert!(ph_err_p > 0, "SIM P 1-bit Z_c phase-poison NOT caught (ph_err_p == 0)!");
    assert_eq!(pm_q, pm_a, "SIM Q 1-bit ancilla X-poison altered classical output mask!");
    assert_eq!(ph_err_q, 0, "SIM Q 1-bit ancilla X-poison altered phase!");
    assert!(anc_err_q > 0, "SIM Q 1-bit ancilla X-poison NOT caught (anc_err_q == 0)!");
    eprintln!("WHOLE_CIRCUIT_620_3SIM_PASS");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::row_to_op;
    use crate::sim::Simulator;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn xof(tag: &str) -> sha3::Shake256Reader {
        let mut h = Shake256::default();
        h.update(tag.as_bytes());
        h.finalize_xof()
    }

    fn random_start(tag: &str) -> [u64; TARGET_WIDTH_620] {
        let mut xr = xof(tag);
        let mut st = [0u64; TARGET_WIDTH_620];
        let mut buf = [0u8; 8];
        for q in 0..TARGET_WIDTH_620 {
            xr.read(&mut buf);
            st[q] = u64::from_le_bytes(buf);
        }
        st
    }

    fn run_perm(rows: &[Row], start: &[u64; TARGET_WIDTH_620]) -> ([u64; TARGET_WIDTH_620], u64) {
        let mut xr = xof("perm-sim-620");
        let mut sim = Simulator::new(TARGET_WIDTH_620, 65_535, &mut xr);
        for q in 0..TARGET_WIDTH_620 {
            sim.qubits[q] = start[q];
        }
        let mut exec = crate::sim::SimExecState::new();
        let ops: Vec<_> = rows.iter().map(|&r| row_to_op(r)).collect();
        sim.apply_chunk(&mut exec, ops.iter());
        let mut out = [0u64; TARGET_WIDTH_620];
        out.copy_from_slice(&sim.qubits[..TARGET_WIDTH_620]);
        (out, sim.phase)
    }

    #[test]
    fn layouts_and_walk_iface_fit_620() {
        for &n in &[125usize, 131usize] {
            let lay = layout_canonical_620(n);
            eprintln!(
                "[M] LAYOUT_620 n={n}: r=0..{} clean={}..{} ({}) y={}..{} pass={}..{} ({})",
                n, lay.clean[0], lay.clean[0] + lay.clean.len() as u16, lay.clean.len(),
                lay.y[0], lay.y[0] + 256, lay.pass[0], lay.pass[0] + lay.pass.len() as u16, lay.pass.len()
            );
        }
        let w = walk_iface_620();
        eprintln!(
            "[M] WALK_IFACE_620: r={} p={} v={} sig={} total={}",
            w.r_lanes.len(), w.p_lanes.len(), w.v_lanes.len(), w.sig_lane,
            w.r_lanes.len() + w.p_lanes.len() + w.v_lanes.len() + 1
        );
        for &(r_w, e, n_lo) in &SCAN_GEOM_620 {
            let x = scan_exit_620(r_w, e);
            assert_eq!(x.p_lo.len(), n_lo);
            eprintln!(
                "[M] SCAN_EXIT_620 r_w={r_w} e={e}: pool={} y={}..{} p_lo={} sig={}",
                x.pool.len(), x.y_full[0], x.y_full[0] + 256, x.p_lo.len(), x.sig
            );
        }
    }

    #[test]
    fn scan_to_big4_widths_match_620() {
        for &(r_w, e, n, e_next) in &[(125usize, 17usize, 131usize, 20usize), (131, 20, 125, 17)] {
            let x = scan_exit_620(r_w, e);
            assert_eq!(x.p_lo.len() + x.out.len(), n);
            let lay = layout_canonical_620(n);
            let riders = lay.pass.len() - 1;
            let erased = r_w - riders;
            assert_eq!(erased, e_next);
            assert_eq!(x.pool.len() + erased, lay.clean.len());
            eprintln!(
                "[M] SEAM_WIDTH_620 scan(r_w={r_w},e={e}) -> item(n={n}): r {}+{}={n} | riders {riders} + erased {erased} = {r_w} | clean {}+{erased}={}",
                x.p_lo.len(), x.out.len(), x.pool.len(), lay.clean.len()
            );
        }
    }

    #[test]
    fn seams_scan_to_big4_620_cert_and_poison() {
        let cases: [(&str, usize, usize, usize, Vec<u16>, PieceId); 2] = [
            ("E1->I4", 125, 17, 131, bigscan_f18_626::m6_erase_bits_f18(20), PieceId::Patch(5)),
            ("E5->I12", 131, 20, 125, bigscan_e1_fp17_626::m6_erase_bits_e1(true, 17), PieceId::Patch(12)),
        ];
        for (name, r_w, e, n, eb, piece) in cases {
            let mut rows: Vec<Row> = Vec::new();
            emit_seam_scan_to_big4_620(r_w, e, n, &eb, &mut rows);
            assert_seam_legal_620(name, piece, &rows);

            let x = scan_exit_620(r_w, e);
            let lay = layout_canonical_620(n);
            let r_src = assembled_r_620(&x, n);
            let riders = lay.pass.len() - 1;

            let mut start = random_start(&format!("seam-620-{name}"));
            for &q in &x.pool { start[q as usize] = 0; }
            let (end, _phase) = run_perm(&rows, &start);

            let mut pairs: Vec<(u16, u16)> = Vec::new();
            pairs.extend(r_src.iter().copied().zip(lay.r.iter().copied()));
            pairs.extend(x.y_full.iter().copied().zip(lay.y.iter().copied()));
            pairs.extend(x.r_full[..riders].iter().copied().zip(lay.pass[..riders].iter().copied()));
            pairs.push((x.sig, *lay.pass.last().unwrap()));

            let bad = pairs.iter().filter(|&&(s, d)| end[d as usize] != start[s as usize]).count();
            assert_eq!(bad, 0, "{name}: {bad} lanes mis-routed");
            let live: Vec<u16> = lay.clean.iter().copied().filter(|&q| end[q as usize] != 0).collect();
            assert!(live.is_empty(), "{name}: clean lanes live: {:?}", &live[..live.len().min(8)]);

            let perm_only: Vec<Row> = rows.iter().copied().filter(|r| r[0] != 12).collect();
            let (fwd, pph) = run_perm(&perm_only, &start);
            assert_eq!(pph, 0);
            let mut back = perm_only.clone();
            back.reverse();
            let (rt, _) = run_perm(&back, &fwd);
            assert!(rt == start);

            let first_cx = rows.iter().position(|r| r[0] == 8).unwrap();
            let mut poisoned = rows.clone();
            poisoned.drain(first_cx..first_cx + 3);
            let (pe, _) = run_perm(&poisoned, &start);
            let pbad = pairs.iter().filter(|&&(s, d)| pe[d as usize] != start[s as usize]).count();
            assert!(pbad > 0, "{name}: POISON not caught!");
            eprintln!(
                "[M] SEAM_620 {name}: rows={} routed={}/{} clean={} live=0 max_q<=619 poison={}",
                rows.len(), pairs.len(), pairs.len(), lay.clean.len(), pbad
            );
        }
    }

    #[test]
    fn seams_walk_facing_620_cert_and_poison() {
        enum Kind { ToBig4(usize, &'static [u16]), ToWalk(usize, usize) }
        let cases: [(&str, Kind, Vec<u16>, PieceId); 4] = [
            ("ScanB->I2", Kind::ToBig4(125, &B_OUT_LANES_620),
             bigscan_e1_fp17_626::m6_erase_bits_e1(false, 17), PieceId::E1Item2),
            ("ScanBp->I10", Kind::ToBig4(131, &BP_OUT_LANES_620),
             bigscan_e5_626::m6_erase_bits_e5(20), PieceId::E5Item10),
            ("F18->W2", Kind::ToWalk(131, 20),
             entry_bits(&walkpair_k5::W2_ENTRY_HMR_E18_620), PieceId::Patch(6)),
            ("Fp17->W4", Kind::ToWalk(125, 17),
             entry_bits(&walkpair_k5::W4_ENTRY_HMR_E18_620), PieceId::Patch(14)),
        ];
        let w = walk_iface_620();
        for (name, kind, eb, piece) in cases {
            let mut rows: Vec<Row> = Vec::new();
            let mut start = random_start(&format!("seam-620-w-{name}"));
            let mut pairs: Vec<(u16, u16)> = Vec::new();
            let clean_dst: Vec<u16>;
            match kind {
                Kind::ToBig4(n, out_lanes) => {
                    emit_seam_scanwalk_to_big4_620(n, out_lanes, &eb, &mut rows);
                    let lay = layout_canonical_620(n);
                    let riders = lay.pass.len() - 1;
                    let (r_src, split) = if n == 125 {
                        (w.v_lanes.clone(), w.r_lanes[..WALK_R_LIM_620].to_vec())
                    } else {
                        (w.r_lanes[..WALK_R_LIM_620].to_vec(), w.v_lanes.clone())
                    };
                    // Clean pool at walk-scan exit is `r[131..238]` (`107` wires, disjoint from `out_lanes = 238..256`).
                    for &q in &w.r_lanes[WALK_R_LIM_620..238] { start[q as usize] = 0; }
                    pairs.extend(r_src.iter().copied().zip(lay.r.iter().copied()));
                    let ysrc: Vec<u16> = w.p_lanes.iter().chain(out_lanes.iter()).copied().collect();
                    pairs.extend(ysrc.iter().copied().zip(lay.y.iter().copied()));
                    pairs.extend(split[..riders].iter().copied().zip(lay.pass[..riders].iter().copied()));
                    pairs.push((w.sig_lane, *lay.pass.last().unwrap()));
                    clean_dst = lay.clean.clone();
                }
                Kind::ToWalk(r_w, e) => {
                    emit_seam_scan_to_walk_620(r_w, e, &eb, &mut rows);
                    let x = scan_exit_620(r_w, e);
                    for &q in &x.pool { start[q as usize] = 0; }
                    let assembled: Vec<u16> = x.p_lo.iter().chain(x.out.iter()).copied().collect();
                    let (to_r, to_v) = if r_w == 131 { (x.r_full.clone(), assembled) } else { (assembled, x.r_full.clone()) };
                    pairs.extend(to_r.iter().copied().zip(w.r_lanes[..WALK_R_LIM_620].iter().copied()));
                    pairs.extend(to_v.iter().copied().zip(w.v_lanes.iter().copied()));
                    pairs.extend(x.y_full[..w.p_lanes.len()].iter().copied().zip(w.p_lanes.iter().copied()));
                    pairs.push((x.sig, w.sig_lane));
                    clean_dst = w.r_lanes[WALK_R_LIM_620..].to_vec();
                }
            }
            assert_seam_legal_620(name, piece, &rows);
            let (end, _phase) = run_perm(&rows, &start);
            let bad = pairs.iter().filter(|&&(s, d)| end[d as usize] != start[s as usize]).count();
            assert_eq!(bad, 0, "{name}: {bad} mis-routed");
            let live: Vec<u16> = clean_dst.iter().copied().filter(|&q| end[q as usize] != 0).collect();
            assert!(live.is_empty(), "{name}: clean lanes live: {:?}", &live[..live.len().min(8)]);
            let perm_only: Vec<Row> = rows.iter().copied().filter(|r| r[0] != 12).collect();
            let (fwd, pph) = run_perm(&perm_only, &start);
            assert_eq!(pph, 0);
            let mut back = perm_only.clone();
            back.reverse();
            let (rt, _) = run_perm(&back, &fwd);
            assert!(rt == start);
            let first_cx = rows.iter().position(|r| r[0] == 8).unwrap();
            let mut poisoned = rows.clone();
            poisoned.drain(first_cx..first_cx + 3);
            let (pe, _) = run_perm(&poisoned, &start);
            let pbad = pairs.iter().filter(|&&(s, d)| pe[d as usize] != start[s as usize]).count();
            assert!(pbad > 0, "{name}: POISON not caught!");
            eprintln!(
                "[M] SEAM_620 {name}: rows={} routed={}/{} erased={} clean_dst={} live=0 max_q<=619 poison={}",
                rows.len(), pairs.len(), pairs.len(), eb.len(), clean_dst.len(), pbad
            );
        }
    }

    #[test]
    fn seam_mid_to_w3_620_is_hmr_only() {
        let mut rows: Vec<Row> = Vec::new();
        emit_seam_mid_to_w3_620(256, &mut rows);
        assert_eq!(rows.len(), WALK_E_620);
        assert!(rows.iter().all(|r| r[0] == 12));
        let start = random_start("seam-620-mid");
        let (end, _) = run_perm(&rows, &start);
        let live = (0..WALK_E_620).filter(|&j| end[(256 + 238 + j as u16) as usize] != 0).count();
        assert_eq!(live, 0);
        eprintln!("[M] SEAM_620 Mid->W3: rows={} all-Hmr erased={WALK_E_620} live=0", rows.len());
    }

    #[test]
    fn cneg_mod_p_620_cert() {
        use alloy_primitives::U256;
        let p = U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();
        let lay125 = layout_canonical_620(125);
        let mut dirty128: Vec<u16> = Vec::with_capacity(128);
        dirty128.extend_from_slice(&lay125.r);
        dirty128.extend_from_slice(&lay125.pass[0..3]);
        let mut rows = Vec::new();
        emit_cneg_mod_p_620(Q620_BIG4_SIGMA, &lay125.y, &lay125.clean[..35], &dirty128, &mut rows);
        let cs = cuts::piece_stats(&rows);
        assert!(cs.max_q.unwrap() <= 619, "cneg max_q={} > 619", cs.max_q.unwrap());

        let mut start = random_start("cneg-620");
        for &q in &lay125.clean { start[q as usize] = 0; }
        let mut ys = Vec::with_capacity(64);
        let mut xr = xof("cneg-620-vals");
        let mut buf = [0u8; 32];
        for s in 0..64 {
            xr.read(&mut buf);
            let mut v = U256::from_le_bytes(buf);
            if s == 0 { v = U256::ZERO; }
            else if v >= p { v -= p; }
            ys.push(v);
        }
        for (i, &q) in lay125.y.iter().enumerate() {
            let mut m = 0u64;
            for s in 0..64 { if ys[s].bit(i) { m |= 1u64 << s; } }
            start[q as usize] = m;
        }
        let (end, ph) = run_perm(&rows, &start);
        assert_eq!(ph, 0, "cneg phase err");
        for &q in &lay125.clean { assert_eq!(end[q as usize], 0, "cneg dirty clean q={q}"); }
        for &q in &dirty128 { assert_eq!(end[q as usize], start[q as usize], "cneg dirty q={q}"); }
        for s in 0..64 {
            let sig = ((start[Q620_BIG4_SIGMA as usize] >> s) & 1) != 0;
            let exp = if sig && !ys[s].is_zero() { p - ys[s] } else { ys[s] };
            let mut got = U256::ZERO;
            for (i, &q) in lay125.y.iter().enumerate() {
                if ((end[q as usize] >> s) & 1) != 0 { got.set_bit(i, true); }
            }
            assert_eq!(got, exp, "cneg mismatch shot {s}");
        }
        eprintln!("[M] CNEG_620: ops={} ccx={} max_q={} 64/64 PASS", cs.ops, cs.ccx, cs.max_q.unwrap());
    }

    /// Gate 2: full 28-segment `Q = 620` (`max_q <= 619`, Pure-NCT) live 3-Simulator verification (`Prod620ScansSlots`).
    #[test]
    #[ignore]
    fn verify_whole_circuit_620_3sim_pure_nct() {
        let mut walks = Prod620WalksSlots::default_prod();
        let mut scans = Prod620ScansSlots::default_prod();
        let mut big4 = Prod620Big4Slots;
        verify_whole_circuit_620_3sim_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT);
    }

    /// Gate 2: full 28-segment `Q = 620` Super-Merge (`SuperMerge620ScansSlots`, default `MID_QT`, selectable via `DEV_Q620_SCAN_PRESET`).
    #[test]
    #[ignore]
    fn verify_whole_circuit_620_3sim_supermerge_preset() {
        let mut walks = Prod620WalksSlots::default_prod();
        let mut big4 = Prod620Big4Slots;
        let preset = active_q620_scan_preset();
        eprintln!("[M] Q620_SUPERMERGE_3SIM_PRESET={}", preset);
        let mut scans = match preset.as_str() {
            "mid_qt_m14" => SuperMerge620ScansSlots::mid_qt_purenct().with_scanb_mode(14),
            "mid_qt_tight" => SuperMerge620ScansSlots::mid_qt_tight_purenct(),
            "mid_qt_tight_m14" => SuperMerge620ScansSlots::mid_qt_tight_purenct().with_scanb_mode(14),
            "mid_qt" => SuperMerge620ScansSlots::mid_qt_purenct(),
            "ultra_cpu" => SuperMerge620ScansSlots::ultra_cpu_purenct(),
            "qt_fortress_75" => SuperMerge620ScansSlots::qt_fortress_75_purenct(),
            "megav2_lowlam" => SuperMerge620ScansSlots::megav2_lowlam_purenct(),
            other => panic!("unknown DEV_Q620_SCAN_PRESET={:?}", other),
        };
        verify_whole_circuit_620_3sim_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT);
    }

    #[test]
    fn supermerge_preset_smoke_620() {
        let mv2 = SuperMerge620ScansSlots::megav2_lowlam_purenct();
        assert_eq!(mv2.scanb_mode, 30);
        assert_eq!((mv2.f18_m, mv2.f18_b, mv2.f18_t), (64, 44, 33));
        assert_eq!((mv2.e5_m, mv2.e5_b, mv2.e5_t), (64, 44, 33));
        assert_eq!((mv2.fp17_b, mv2.fp17_t), (42, 33));
        assert!(!mv2.experimental_mcx_mbu);
        let qf = SuperMerge620ScansSlots::qt_fortress_75_purenct();
        assert_eq!(qf.scanb_mode, 0);
        assert_eq!(qf.f18_m, 64);
        assert_eq!(qf.e5_m, 64);
        assert_eq!(qf.si_bm, 6);
        assert!(!qf.experimental_mcx_mbu);
        let m = SuperMerge620ScansSlots::mid_qt_purenct();
        assert_eq!(m.scanb_mode, 14);
        assert!(!m.experimental_mcx_mbu);
        let mt = SuperMerge620ScansSlots::mid_qt_tight_purenct();
        assert_eq!(mt.scanb_mode, 14);
        assert_eq!(mt.si_v, 56);
        assert!(!mt.experimental_mcx_mbu);
        let u = SuperMerge620ScansSlots::ultra_cpu_purenct();
        assert_eq!(u.scanb_mode, 0);
        assert!(!u.experimental_mcx_mbu);
    }
}
