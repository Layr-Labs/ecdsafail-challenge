//! Split-Asym `H1 = Asym-(124, 132)` + `H2 = Asym-(125, 131)` `Q = 619` (`max_q <= 618`, `H = 0`) seam layer and integration.
//!
//! Parameters:
//! - **Half-1 (`H1 = Asym-(124, 132)`, `e_walk = 18`, `p = 238`, `r_lim = 132`, `v = 124`, `sig = 618`):**
//!   - `Walk1`/`Walk2`: `r(256) + p(238) + v(124) + sig(1) = 619`
//!   - `I2` (`MUL n=124, C=122, pass=117`), `E1` (`r_w=124, e=16, n_lo=116, pool=106`)
//!   - `I4` (`DIV n=132, C=126, pass=105`), `F18` (`r_w=132, e=20, n_lo=104, pool=106`)
//! - **Half-2 (`H2 = Asym-(125, 131)`, `e_walk = 19`, `p = 237`, `r_lim = 131`, `v = 125`, `sig = 618`):**
//!   - `Walk3`/`Walk4`: `r(256) + p(237) + v(125) + sig(1) = 619`
//!   - `I10` (`MUL n=131, C=126, pass=106`), `E5` (`r_w=131, e=20, n_lo=105, pool=106`)
//!   - `I12` (`DIV n=125, C=123, pass=115`), `Fp17` (`r_w=125, e=17, n_lo=114, pool=106`)
//!
//! Width identities, all exactly 619 (`max_q = 618`):
//! ```text
//!   Big-4 n=124 (I2):      r(124) + clean(122) + y(256) + pass(117) = 619
//!   Big-4 n=132 (I4):      r(132) + clean(126) + y(256) + pass(105) = 619
//!   Big-4 n=131 (I10):     r(131) + clean(126) + y(256) + pass(106) = 619
//!   Big-4 n=125 (I12):     r(125) + clean(123) + y(256) + pass(115) = 619
//!   Scan  r_w=124/e=16:    124 + 16 + 106 + 256 + 116 + 1(sig)      = 619
//!   Scan  r_w=132/e=20:    132 + 20 + 106 + 256 + 104 + 1(sig)      = 619
//!   Scan  r_w=131/e=20:    131 + 20 + 106 + 256 + 105 + 1(sig)      = 619
//!   Scan  r_w=125/e=17:    125 + 17 + 106 + 256 + 114 + 1(sig)      = 619
//!   Walk H1 (e_walk=18):   r(256) + p(238) + v(124) + sig(1)        = 619
//!   Walk H2 (e_walk=19):   r(256) + p(237) + v(125) + sig(1)        = 619
//! ```

#![allow(dead_code)]

use super::algebra;
use super::cuts::{self, PieceId};
use super::cuts_623_wire::Q623PostCfg;
use super::cuts_625_wire::emit_mid_u1_to_zdiff_625;
use super::cuts_626_wire::prepare_patch15_626;
use super::cuts_628_wire::{
    compress_patch0_cl_620, decode_patch0_and_patch15_626, transform_patch0_628, AlgebraSink,
    PieceStreamMetric, StreamCircuitReport,
};
use super::cuts_big4_wire::{Big4SliceReceipt, MappedCoreLayout, WireMode};
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::{
    bigscan_e1_fp17_626, bigscan_e5_626, bigscan_f18_626, cuts_walkscans_e19, div_p0b_628,
    scan_ip_linear, walkpair_k5,
};
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_619: usize = 619;
pub const HARD_OP_CAP_619: u64 = 4_000_000_000;
/// Passenger `sigma` lane, shared by every Big-4 item, Walk, and Big-Scan at `Q = 619`.
pub const Q619_BIG4_SIGMA: u16 = 618;
/// Fixed clean-ancilla pool width in the `Q = 619` Big-Scan layout.
pub const SCAN_POOL_619: usize = 106;

/// `(r_w, e, n_lo)` per Big-Scan, in segment order `E1, F18, E5, Fp17`.
pub const SCAN_GEOM_619: [(usize, usize, usize); 4] = [
    (124, 16, 116),
    (132, 20, 104),
    (131, 20, 105),
    (125, 17, 114),
];

/// Big-4 numerator/denominator width `n` per item, in order `I2, I4, I10, I12`.
pub const BIG4_N_619: [usize; 4] = [124, 132, 131, 125];

/// Private classical bit bases for `Q = 619` Big-4 items (all strictly inside `64_100..65_032`,
/// above scan erasures `<= 64_040` and strictly below `post_pass` `65_032..=65_534`,
/// each item `BitStore0`-cleared before exit):
/// - `I2`  (`MUL n=124`): `64_100..64_533` (`433` bits)
/// - `I4`  (`DIV n=132`): `64_100..65_014` (`914` bits; runs strictly after `I2` cleared)
/// - `I10` (`MUL n=131`): `64_100..64_815` (`715` bits; runs strictly after `I4` cleared)
/// - `I12` (`DIV n=125`): `64_750..64_994` (`244` bits; runs strictly after `I10` cleared)
pub const BIT0_ITEM2_619: u16 = 64_100;
pub const BIT0_ITEM4_619: u16 = 64_100;
pub const BIT0_ITEM10_619: u16 = 64_100;
pub const BIT0_ITEM12_619: u16 = 64_750;

/// Half-1 (`H1 = Asym-(124, 132)`) walk seam constants (`e_walk = 18`, `r_lim = 132`).
pub const WALK_R_LIM_H1_619: usize = 132;
pub const WALK_E_H1_619: usize = 18;
pub const B_OUT_LANES_619: [u16; 18] = [
    238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255,
];

/// Half-2 (`H2 = Asym-(125, 131)`) walk seam constants (`e_walk = 19`, `r_lim = 131`).
pub const WALK_R_LIM_H2_619: usize = 131;
pub const WALK_E_H2_619: usize = 19;
pub const BP_OUT_LANES_619: [u16; 19] = [
    237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255,
];

// ===========================================================================
// Layouts
// ===========================================================================

/// Canonical `Q = 619` Big-4 layout for `n in {124, 125, 131, 132}`:
/// - `n = 124` (`I2`):  `r = 0..124 (124)`, `clean = 124..246 (122)`, `y = 246..502 (256)`, `pass = 502..619 (117)`
/// - `n = 132` (`I4`):  `r = 0..132 (132)`, `clean = 132..258 (126)`, `y = 258..514 (256)`, `pass = 514..619 (105)`
/// - `n = 131` (`I10`): `r = 0..131 (131)`, `clean = 131..257 (126)`, `y = 257..513 (256)`, `pass = 513..619 (106)`
/// - `n = 125` (`I12`): `r = 0..125 (125)`, `clean = 125..248 (123)`, `y = 248..504 (256)`, `pass = 504..619 (115)`
/// Last lane of `pass` is always `sigma = 618`.
pub fn layout_canonical_619(n: usize) -> MappedCoreLayout {
    let c_len: usize = match n {
        124 => 122,
        132 => 126,
        131 => 126,
        125 => 123,
        _ => panic!("Q=619 Big-4 n must be in {{124, 125, 131, 132}}, got {n}"),
    };
    let nn = n as u16;
    let cc = c_len as u16;
    let r: Vec<u16> = (0..nn).collect();
    let clean: Vec<u16> = (nn..nn + cc).collect();
    let y: Vec<u16> = (nn + cc..nn + cc + 256).collect();
    let pass: Vec<u16> = (nn + cc + 256..TARGET_WIDTH_619 as u16).collect();
    assert_eq!(clean.len(), c_len);
    assert_eq!(pass.len(), TARGET_WIDTH_619 - n - c_len - 256);
    assert_eq!(*pass.last().unwrap(), Q619_BIG4_SIGMA);
    assert_eq!(r.len() + clean.len() + y.len() + pass.len(), TARGET_WIDTH_619);
    MappedCoreLayout { width: TARGET_WIDTH_619, r, y, clean, pass }
}

/// One Big-Scan's exit layout at `Q = 619` (`SCAN_POOL_619 = 106`, `sig = 618`).
#[derive(Debug, Clone)]
pub struct ScanExit619 {
    pub r_full: Vec<u16>,
    pub out: Vec<u16>,
    pub pool: Vec<u16>,
    pub y_full: Vec<u16>,
    pub p_lo: Vec<u16>,
    pub sig: u16,
}

pub fn scan_exit_619(r_w: usize, e: usize) -> ScanExit619 {
    let lower = r_w + e + SCAN_POOL_619;
    let n_lo = Q619_BIG4_SIGMA as usize - (lower + 256);
    let l = lower as u16;
    let x = ScanExit619 {
        r_full: (0..r_w as u16).collect(),
        out: (r_w as u16..(r_w + e) as u16).collect(),
        pool: ((r_w + e) as u16..l).collect(),
        y_full: (l..l + 256).collect(),
        p_lo: (l + 256..Q619_BIG4_SIGMA).collect(),
        sig: Q619_BIG4_SIGMA,
    };
    assert_eq!(x.pool.len(), SCAN_POOL_619);
    assert_eq!(x.p_lo.len(), n_lo);
    assert_eq!(
        x.r_full.len() + x.out.len() + x.pool.len() + x.y_full.len() + x.p_lo.len() + 1,
        TARGET_WIDTH_619
    );
    x
}

/// Emit a width-`<= 619` lane permutation `src[i] -> dst[i]` using 3-CX swaps on cycle decomposition.
/// Unlisted lanes (clean pools + erased lanes) are paired arbitrarily so the whole permutation is bijective on `0..619`.
pub fn emit_lane_permutation_619(src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    let mut used_src = [false; TARGET_WIDTH_619];
    let mut used_dst = [false; TARGET_WIDTH_619];
    let mut perm = [NONE; TARGET_WIDTH_619];
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!((s as usize) < TARGET_WIDTH_619 && (d as usize) < TARGET_WIDTH_619);
        assert!(!used_src[s as usize], "duplicate source lane {s}");
        assert!(!used_dst[d as usize], "duplicate destination lane {d}");
        used_src[s as usize] = true;
        used_dst[d as usize] = true;
        perm[s as usize] = d;
    }
    let rem_src: Vec<u16> = (0..TARGET_WIDTH_619 as u16).filter(|&q| !used_src[q as usize]).collect();
    let rem_dst: Vec<u16> = (0..TARGET_WIDTH_619 as u16).filter(|&q| !used_dst[q as usize]).collect();
    assert_eq!(rem_src.len(), rem_dst.len());
    for (&s, &d) in rem_src.iter().zip(rem_dst.iter()) {
        perm[s as usize] = d;
    }
    let mut cur_val = [0u16; TARGET_WIDTH_619];
    let mut pos_of = [0u16; TARGET_WIDTH_619];
    for q in 0..TARGET_WIDTH_619 {
        cur_val[q] = q as u16;
        pos_of[q] = q as u16;
    }
    for orig in 0..TARGET_WIDTH_619 {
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

fn assembled_r_619(x: &ScanExit619, n: usize) -> Vec<u16> {
    let mut v = Vec::with_capacity(n);
    v.extend_from_slice(&x.p_lo);
    v.extend_from_slice(&x.out);
    assert_eq!(v.len(), n);
    v
}

// ===========================================================================
// Seams: Big-Scan -> Big-4
// ===========================================================================

/// Seam `E1ScanD_619 -> I4_619` (`r_w = 124, e = 16` -> `n = 132`, erases 20 = `e_F18`).
pub fn emit_seam_e1_to_i4_619(out: &mut Vec<Row>) {
    let eb = bigscan_f18_626::m6_erase_bits_f18(20);
    emit_seam_scan_to_big4_619(124, 16, 132, &eb, out);
}

/// Seam `E5ScanDp_619 -> I12_619` (`r_w = 131, e = 20` -> `n = 125`, erases 17 = `e_Fp17`).
pub fn emit_seam_e5_to_i12_619(out: &mut Vec<Row>) {
    let eb = bigscan_e1_fp17_626::m6_erase_bits_e1(true, 17);
    emit_seam_scan_to_big4_619(131, 20, 125, &eb, out);
}

pub fn emit_seam_scan_to_big4_619(
    r_w: usize,
    e: usize,
    n: usize,
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let x = scan_exit_619(r_w, e);
    let lay = layout_canonical_619(n);
    let r_src = assembled_r_619(&x, n);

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
    emit_lane_permutation_619(&src, &dst, out);
}

// ===========================================================================
// Seams: walk-facing (`H = 0`, Split-Asym `H1(124,132)` & `H2(125,131)`, `max_q <= 618`)
// ===========================================================================

#[derive(Debug, Clone)]
pub struct WalkIface619 {
    pub r_lanes: Vec<u16>,
    pub p_lanes: Vec<u16>,
    pub v_lanes: Vec<u16>,
    pub sig_lane: u16,
    pub r_lim: usize,
    pub e_walk: usize,
}

pub fn walk_iface_h1_619() -> WalkIface619 {
    let p = walkpair_k5::asym124_level_params_619(0);
    let w = WalkIface619 {
        r_lanes: p.r_lanes,
        p_lanes: p.p_lanes,
        v_lanes: p.v_lanes,
        sig_lane: p.sig_lane,
        r_lim: WALK_R_LIM_H1_619,
        e_walk: WALK_E_H1_619,
    };
    w.assert_fits_619(124, 132, 18);
    w
}

pub fn walk_iface_h2_619() -> WalkIface619 {
    let p = walkpair_k5::asym125_level_params_619(0);
    let w = WalkIface619 {
        r_lanes: p.r_lanes,
        p_lanes: p.p_lanes,
        v_lanes: p.v_lanes,
        sig_lane: p.sig_lane,
        r_lim: WALK_R_LIM_H2_619,
        e_walk: WALK_E_H2_619,
    };
    w.assert_fits_619(125, 131, 19);
    w
}

impl WalkIface619 {
    pub fn assert_fits_619(&self, exp_v: usize, exp_r_lim: usize, exp_e: usize) {
        assert_eq!(self.r_lanes.len(), 256, "walk r must be 256");
        assert_eq!(self.p_lanes.len(), 256 - exp_e, "walk p length mismatch");
        assert_eq!(self.v_lanes.len(), exp_v, "walk v length mismatch");
        assert_eq!(self.r_lim, exp_r_lim, "walk r_lim mismatch");
        assert_eq!(self.e_walk, exp_e, "walk e_walk mismatch");
        assert_eq!(self.sig_lane, Q619_BIG4_SIGMA, "walk sig must be 618");
        let mut all: Vec<u16> = Vec::with_capacity(TARGET_WIDTH_619);
        all.extend_from_slice(&self.r_lanes);
        all.extend_from_slice(&self.p_lanes);
        all.extend_from_slice(&self.v_lanes);
        all.push(self.sig_lane);
        all.sort_unstable();
        assert!(
            all.iter().copied().eq(0..TARGET_WIDTH_619 as u16),
            "walk interface must be an exact bijection on 0..619"
        );
    }
}

fn entry_bits(tbl: &[(u16, u16)]) -> Vec<u16> {
    tbl.iter().map(|&(_, b)| b).collect()
}

/// Seam `ScanB_619 -> I2_619` (`H1` walk exit -> `n = 124, C = 122`, erases 16 = `e_E1`).
pub fn emit_seam_b_to_i2_619(out: &mut Vec<Row>) {
    let w = walk_iface_h1_619();
    let eb = bigscan_e1_fp17_626::m6_erase_bits_e1(false, 16);
    emit_seam_scanwalk_to_big4_619(&w, 124, &B_OUT_LANES_619, &eb, out);
}

/// Seam `ScanBp_619 -> I10_619` (`H2` walk exit -> `n = 131, C = 126`, erases 20 = `e_E5`).
pub fn emit_seam_bp_to_i10_619(out: &mut Vec<Row>) {
    let w = walk_iface_h2_619();
    let eb = bigscan_e5_626::m6_erase_bits_e5(20);
    emit_seam_scanwalk_to_big4_619(&w, 131, &BP_OUT_LANES_619, &eb, out);
}

pub fn emit_seam_scanwalk_to_big4_619(
    w: &WalkIface619,
    n: usize,
    out_lanes: &[u16],
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let lay = layout_canonical_619(n);
    assert_eq!(out_lanes.len(), w.e_walk);
    let riders = lay.pass.len() - 1;

    let (r_src, split): (Vec<u16>, Vec<u16>) = if n == w.v_lanes.len() {
        (w.v_lanes.clone(), w.r_lanes[..w.r_lim].to_vec())
    } else {
        (w.r_lanes[..w.r_lim].to_vec(), w.v_lanes.clone())
    };
    assert_eq!(r_src.len(), n);
    let n_erase = split.len() - riders;
    assert_eq!(n_erase, erase_bits.len(), "scanwalk->big4 erase count mismatch");
    assert_eq!(SCAN_POOL_619 + n_erase, lay.clean.len(), "scanwalk->big4 clean block mismatch");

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
    emit_lane_permutation_619(&src, &dst, out);
}

/// Seam `F18_619 -> W2_619` (`r_w = 132, e = 20` scan exit -> `H1` walk entry, erases 18).
pub fn emit_seam_f18_to_w2_619(out: &mut Vec<Row>) {
    let w = walk_iface_h1_619();
    let eb = entry_bits(&walkpair_k5::W2_ENTRY_HMR_E18_620);
    emit_seam_scan_to_walk_619(&w, 132, 20, &eb, out);
}

/// Seam `Fp17_619 -> W4_619` (`r_w = 125, e = 17` scan exit -> `H2` walk entry, erases 19).
pub fn emit_seam_fp17_to_w4_619(out: &mut Vec<Row>) {
    let w = walk_iface_h2_619();
    let eb = entry_bits(&walkpair_k5::W4_ENTRY_HMR_E19_619);
    emit_seam_scan_to_walk_619(&w, 125, 17, &eb, out);
}

pub fn emit_seam_scan_to_walk_619(
    w: &WalkIface619,
    r_w: usize,
    e: usize,
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let x = scan_exit_619(r_w, e);
    assert_eq!(erase_bits.len(), w.e_walk);

    for (j, &b) in erase_bits.iter().enumerate() {
        out.push([12, x.y_full[w.p_lanes.len() + j], b, NONE]);
    }

    let assembled: Vec<u16> = x.p_lo.iter().chain(x.out.iter()).copied().collect();
    let mut src: Vec<u16> = Vec::new();
    let mut dst: Vec<u16> = Vec::new();
    if r_w == w.r_lim {
        assert_eq!(assembled.len(), w.v_lanes.len());
        src.extend_from_slice(&x.r_full);
        dst.extend_from_slice(&w.r_lanes[..w.r_lim]);
        src.extend_from_slice(&assembled);
        dst.extend_from_slice(&w.v_lanes);
    } else {
        assert_eq!(r_w, w.v_lanes.len());
        assert_eq!(assembled.len(), w.r_lim);
        src.extend_from_slice(&assembled);
        dst.extend_from_slice(&w.r_lanes[..w.r_lim]);
        src.extend_from_slice(&x.r_full);
        dst.extend_from_slice(&w.v_lanes);
    }
    src.extend_from_slice(&x.y_full[..w.p_lanes.len()]);
    dst.extend_from_slice(&w.p_lanes);
    src.push(x.sig);
    dst.push(w.sig_lane);
    emit_lane_permutation_619(&src, &dst, out);
}

/// Seam `Mid_625 -> W3_619`: entry-Hmr only on `y_base + 237..256` (`493..512`, `19` bits, `max_q = 511 <= 618`).
pub fn emit_seam_mid_to_w3_619(y_base: u16, out: &mut Vec<Row>) {
    let eb = entry_bits(&walkpair_k5::W3_ENTRY_HMR_E19_619);
    assert_eq!(eb.len(), WALK_E_H2_619);
    for (j, &b) in eb.iter().enumerate() {
        out.push([12, y_base + 237 + j as u16, b, NONE]);
    }
}

pub fn assert_seam_legal_619(name: &str, piece: PieceId, rows: &[Row]) {
    let cs = cuts::piece_stats(rows);
    if let Some(mq) = cs.max_q {
        assert!(mq <= Q619_BIG4_SIGMA, "{name}: max_q={mq} > {}", Q619_BIG4_SIGMA);
    }
    assert!(cs.hmr > 0, "{name}: this seam must Hmr-erase top bits");
    cuts::assert_no_cl0_clobber(piece, rows, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
}

/// Exact conditional negation mod `p_secp256k1` strictly `< 619` (`max_q <= 618`).
pub fn emit_cneg_mod_p_619(
    sigma: u16,
    y: &[u16],
    clean: &[u16],
    dirty: &[u16],
    out: &mut Vec<Row>,
) {
    assert!((sigma as usize) < TARGET_WIDTH_619);
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 35);
    assert!(dirty.len() >= 128);
    let en = clean[0];
    let c33 = &clean[1..34];
    let tmp = clean[34];
    let cm1: u64 = (1u64 << 32) + 976;
    let mut sink = |r| out.push(r);
    let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_619);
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
// Production Big-4 `Q = 619` (4,096/4,096 certified, max_q <= 618)
// ===========================================================================

fn finish_big4_619_receipt(
    name: &'static str,
    piece: PieceId,
    core: Vec<Row>,
    bit0: u16,
    n_cl: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 619Q Big-4 core");
    assert!((core_max_q as usize) < TARGET_WIDTH_619, "{name}: max_q={core_max_q} >= 619");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let bit_end = bit0 + n_cl;
    assert!(bit_end <= 65_032, "{name}: bit_hi={bit_end} > 65032");
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_619,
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

pub fn wired_i2_619() -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_619(124);
    let (b, _sc, n_cl) =
        div_p0b_628::div_620::emit_mul_619_n124(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM2_619);
    finish_big4_619_receipt("ITEM 2 619Q (MUL n=124 C=122 pass=117)", PieceId::E1Item2, b.rows, BIT0_ITEM2_619, n_cl)
}

pub fn wired_i4_619() -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_619(132);
    let (b, _sc, n_cl) =
        div_p0b_628::div_620::emit_div_619_n132(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM4_619);
    finish_big4_619_receipt("ITEM 4 619Q (DIV n=132 C=126 pass=105)", PieceId::Patch(5), b.rows, BIT0_ITEM4_619, n_cl)
}

pub fn wired_i10_619() -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_619(131);
    let (b, _sc, n_cl) =
        div_p0b_628::div_620::emit_mul_619_n131(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM10_619);
    finish_big4_619_receipt("ITEM 10 619Q (MUL n=131 C=126 pass=106)", PieceId::E5Item10, b.rows, BIT0_ITEM10_619, n_cl)
}

pub fn wired_i12_619() -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_619(125);
    let (b, _sc, n_cl) =
        div_p0b_628::div_620::emit_div_619_n125(&lay.r, &lay.y, &lay.clean, &lay.pass, BIT0_ITEM12_619);
    finish_big4_619_receipt("ITEM 12 619Q (DIV n=125 C=123 pass=115)", PieceId::Patch(12), b.rows, BIT0_ITEM12_619, n_cl)
}

// ===========================================================================
// Slots: Big-4, Walks (`H1(124,132)` + `H2(125,131)`), Scans (`pool = 106`)
// ===========================================================================

pub trait Big4_619Slots {
    fn emit_i2_619(&mut self) -> Vec<Row>;
    fn emit_i4_619(&mut self) -> Vec<Row>;
    fn emit_i10_619(&mut self) -> Vec<Row>;
    fn emit_i12_619(&mut self) -> Vec<Row>;
}

pub struct Prod619Big4Slots;

impl Big4_619Slots for Prod619Big4Slots {
    fn emit_i2_619(&mut self) -> Vec<Row> { wired_i2_619().0 }
    fn emit_i4_619(&mut self) -> Vec<Row> { wired_i4_619().0 }
    fn emit_i10_619(&mut self) -> Vec<Row> { wired_i10_619().0 }
    fn emit_i12_619(&mut self) -> Vec<Row> { wired_i12_619().0 }
}

pub trait Walks619Slots {
    fn emit_w1_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w2_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w3_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w4_619(&mut self, out: &mut dyn FnMut(Row));
}

pub struct Prod619WalksSlots {
    pub cfg_h1: walkpair_k5::WalkConfig,
    pub cfg_h2: walkpair_k5::WalkConfig,
}

impl Prod619WalksSlots {
    pub fn default_prod() -> Self {
        Self {
            cfg_h1: walkpair_k5::WalkConfig {
                k_fast_w1: 99,
                k_fast_w2: 99,
                k_tail_start: 122,
                ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
            },
            cfg_h2: walkpair_k5::WalkConfig {
                k_fast_w1: 99,
                k_fast_w2: 99,
                k_tail_start: 123,
                ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
            },
        }
    }
}

impl Walks619Slots for Prod619WalksSlots {
    fn emit_w1_619(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_619);
        walkpair_k5::emit_w1_asym124_e18_619(&mut e, self.cfg_h1);
    }
    fn emit_w2_619(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_619);
        walkpair_k5::emit_w2_asym124_e18_619_from_erased(&mut e, self.cfg_h1);
    }
    fn emit_w3_619(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_619);
        walkpair_k5::emit_w3_asym125_e19_619_from_erased(&mut e, self.cfg_h2);
    }
    fn emit_w4_619(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_619);
        walkpair_k5::emit_w4_asym125_e19_619_from_erased(&mut e, self.cfg_h2);
    }
}

pub trait Scans619Slots {
    fn emit_scan_b_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e1_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_f18_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_i_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_bp_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e5_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_fp17_619(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_ip_619(&mut self, out: &mut dyn FnMut(Row));
}

pub struct Prod619ScansSlots {
    pub e1_y: usize,
    pub e1_v: usize,
    pub e1_b: usize,
    pub e1_t: usize,
    pub f18_y: usize,
    pub f18_v: usize,
    pub f18_m: usize,
    pub f18_b: usize,
    pub f18_t: usize,
    pub si_y: usize,
    pub si_v: usize,
    pub si_b: usize,
    pub si_t: usize,
    pub bp_y: usize,
    pub bp_v: usize,
    pub bp_b: usize,
    pub bp_t: usize,
    pub bp_bm: usize,
    pub e5_y: usize,
    pub e5_v: usize,
    pub e5_m: usize,
    pub e5_b: usize,
    pub e5_t: usize,
    pub fp17_y: usize,
    pub fp17_v: usize,
    pub fp17_b: usize,
    pub fp17_t: usize,
}

impl Prod619ScansSlots {
    /// Certified 9,024-shot `Q = 619` production scan configuration (`max_q <= 618`, 0 anc/phase dirt across all 8 scans).
    pub fn default_prod() -> Self {
        Self {
            e1_y: 37, e1_v: 55, e1_b: 39, e1_t: 31,
            f18_y: 39, f18_v: 58, f18_m: 64, f18_b: 44, f18_t: 33,
            si_y: 40, si_v: 59, si_b: 43, si_t: 33,
            bp_y: 38, bp_v: 58, bp_b: 42, bp_t: 32, bp_bm: 6,
            e5_y: 40, e5_v: 62, e5_m: 64, e5_b: 45, e5_t: 34,
            fp17_y: 38, fp17_v: 55, fp17_b: 40, fp17_t: 32,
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

impl Scans619Slots for Prod619ScansSlots {
    fn emit_scan_b_619(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_b_619_798blk(out);
    }
    fn emit_e1_619(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(124, 16, 0, || {
            bigscan_e1_fp17_626::emit_e1_scan_d_619_ex(
                out, true, self.e1_y, self.e1_v, 12, self.e1_b, self.e1_t, 0, 0, 0, 0,
            );
        });
    }
    fn emit_f18_619(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(132, 20, 4, || {
            bigscan_f18_626::emit_f18_619_ex(
                out, self.f18_y, self.f18_v, 13, self.f18_m, self.f18_b, self.f18_t, 0, 0, 0, 0,
            );
        });
    }
    fn emit_scan_i_619(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_i_619(out, self.si_y, self.si_v, self.si_b, self.si_t, 6);
    }
    fn emit_scan_bp_619(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_bp_619(out, self.bp_y, self.bp_v, self.bp_b, self.bp_t, self.bp_bm, 0);
    }
    fn emit_e5_619(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(131, 20, 0, || {
            bigscan_e5_626::emit_e5_scan_dp_619_cfg(
                out, self.e5_y, self.e5_v, self.e5_m, self.e5_b, self.e5_t, 0, 0, 0, 0,
            );
        });
    }
    fn emit_fp17_619(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(125, 17, 0, || {
            bigscan_e1_fp17_626::emit_fp17_619_ex(
                out, true, self.fp17_y, self.fp17_v, 12, self.fp17_b, self.fp17_t, 0, 0, 0, 0,
            );
        });
    }
    fn emit_scan_ip_619(&mut self, out: &mut dyn FnMut(Row)) {
        scan_ip_linear::emit_ip_linear_619(out);
    }
}

// ===========================================================================
// Streaming Pipeline & 3-Sim Verification (`Q = 619`, `max_q <= 618`)
// ===========================================================================

pub fn stream_circuit_619_pp<W: Walks619Slots, S: Scans619Slots, B: Big4_619Slots, F: FnMut(&[Row])>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    cfg: StreamPostConfig,
    pp: Q623PostCfg,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    assert_eq!(cfg.max_width, TARGET_WIDTH_619, "stream_circuit_619 requires max_width==619");

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    post_pass::set_pp_ops_flags(true, true, true, !pp.peep_expand, true, !pp.join_merge, false);

    let lay124 = layout_canonical_619(124);
    let mut dirty128_i2: Vec<u16> = Vec::with_capacity(128);
    dirty128_i2.extend_from_slice(&lay124.r);
    dirty128_i2.extend_from_slice(&lay124.pass[0..4]); // q502..506, disjoint from y(246..502), clean(124..246), sigma(618)

    let lay125 = layout_canonical_619(125);
    let mut dirty128_i12: Vec<u16> = Vec::with_capacity(128);
    dirty128_i12.extend_from_slice(&lay125.r);
    dirty128_i12.extend_from_slice(&lay125.pass[0..3]); // q504..507, disjoint from y(248..504), clean(125..248), sigma(618)

    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(TARGET_WIDTH_619);
            sp.push_slice(&rows);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: TARGET_WIDTH_619 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(TARGET_WIDTH_619);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: TARGET_WIDTH_619 });
        }};
    }

    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        compress_patch0_cl_620(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    push_stream!("seg01_Walk1_619", |emit: &mut dyn FnMut(Row)| walks.emit_w1_619(emit));
    push_stream!("seg02_ScanB_619", |emit: &mut dyn FnMut(Row)| scans.emit_scan_b_619(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_b_to_i2_619(&mut g);
        push_vec!("seg03_Seam_B_to_I2_619", g);
    }
    {
        let i2 = big4.emit_i2_619();
        push_vec!("seg04_ITEM2_619", i2);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_619(Q619_BIG4_SIGMA, &lay124.y, &lay124.clean[..35], &dirty128_i2, &mut cneg);
        push_vec!("seg05_CNEG_I2_619", cneg);
    }
    push_stream!("seg06_E1ScanD_619", |emit: &mut dyn FnMut(Row)| scans.emit_e1_619(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_e1_to_i4_619(&mut g);
        push_vec!("seg07_Seam_E1_to_I4_619", g);
    }
    {
        let i4 = big4.emit_i4_619();
        push_vec!("seg08_ITEM4_619", i4);
    }
    push_stream!("seg09_F18_619", |emit: &mut dyn FnMut(Row)| scans.emit_f18_619(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_f18_to_w2_619(&mut g);
        push_vec!("seg10_Seam_F18_to_W2_619", g);
    }
    push_stream!("seg11_Walk2_619", |emit: &mut dyn FnMut(Row)| walks.emit_w2_619(emit));
    push_stream!("seg12_ScanI_619", |emit: &mut dyn FnMut(Row)| scans.emit_scan_i_619(emit));
    push_stream!("seg13_Mid_u1_to_zdiff_619", |emit: &mut dyn FnMut(Row)| emit_mid_u1_to_zdiff_625(emit));
    {
        let mut g = Vec::with_capacity(32);
        emit_seam_mid_to_w3_619(256, &mut g);
        push_vec!("seg14_Seam_Mid_to_W3_619", g);
    }
    push_stream!("seg15_Walk3_619", |emit: &mut dyn FnMut(Row)| walks.emit_w3_619(emit));
    push_stream!("seg16_ScanBp_619", |emit: &mut dyn FnMut(Row)| scans.emit_scan_bp_619(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_bp_to_i10_619(&mut g);
        push_vec!("seg17_Seam_Bp_to_I10_619", g);
    }
    {
        let i10 = big4.emit_i10_619();
        push_vec!("seg18_ITEM10_619", i10);
    }
    push_stream!("seg19_E5ScanDp_619", |emit: &mut dyn FnMut(Row)| scans.emit_e5_619(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_e5_to_i12_619(&mut g);
        push_vec!("seg20_Seam_E5_to_I12_619", g);
    }
    {
        let i12 = big4.emit_i12_619();
        push_vec!("seg21_ITEM12_619", i12);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q619_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_619(Q619_BIG4_SIGMA, &lay125.y, &lay125.clean[..35], &dirty128_i12, &mut cneg);
        cneg.push([6, Q619_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12_619", cneg);
    }
    push_stream!("seg23_Fp17_619", |emit: &mut dyn FnMut(Row)| scans.emit_fp17_619(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_fp17_to_w4_619(&mut g);
        push_vec!("seg24_Seam_Fp17_to_W4_619", g);
    }
    push_stream!("seg25_Walk4_619", |emit: &mut dyn FnMut(Row)| walks.emit_w4_619(emit));
    push_stream!("seg26_ScanIp_619", |emit: &mut dyn FnMut(Row)| scans.emit_scan_ip_619(emit));
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15_619", p15);
    }

    let post = sp.finish();
    let saved_no_join = crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.load(Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(saved_no_join, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < TARGET_WIDTH_619 as u16, "stream_circuit_619: max_q={} >= 619", post.max_q);
    StreamCircuitReport { pieces, post, use_r2_spare: false, use_r3_spare: false }
}

pub fn build_619_streaming_pp<W: Walks619Slots, S: Scans619Slots, B: Big4_619Slots>(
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
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);
    super::ops_first_compress::apply_a1_post_levers(!pp.join_merge);
    super::ops_first_compress::apply_a3_scan_levers(!pp.join_merge);
    super::cl::CL_SHARED_CACHE_INTEGRATED.store(true, Ordering::Relaxed);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_619,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: false,
        ..StreamPostConfig::default()
    };

    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats, cmp_stats) = std::thread::scope(|sc| {
        let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(8);

        let h_alg = std::thread::Builder::new()
            .name("q619-prod-alg".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_619, |rows: &[Row]| {
                    if !rows.is_empty() { let _ = tx_rowa.send(rows.to_vec()); }
                });
                while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .name("q619-prod-rowa".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_619, |rows: &[Row]| {
                    if !rows.is_empty() { let _ = tx_tail.send(rows.to_vec()); }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let (tx_fold, rx_fold) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);
        let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_tail_fold = std::thread::Builder::new()
            .name("q619-prod-tailfold".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (tail_stats, wc_stats, fold_stats) = {
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q622_ops_first(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            let _ = tx_fold.send(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536)));
                        }
                    });
                    let (t_st, w_st) = {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_619,
                            post_pass::WHOLE_CLEANUP_SCRATCH,
                            pp.whole_cln_cap,
                            |rows: &[Row]| fold.push_rows(rows),
                        );
                        let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| wc.push_slice(rows));
                        while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                        (tail_sink.finish(), wc.finish())
                    };
                    let f_st = fold.finish();
                    if !op_buf.is_empty() { let _ = tx_fold.send(op_buf); }
                    (t_st, w_st, f_st)
                };
                drop(tx_fold);
                (tail_stats, wc_stats, fold_stats)
            })
            .expect("spawn h_tail_fold");

        let h_compress = std::thread::Builder::new()
            .name("q619-prod-compress".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut out_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let cmp_stats = {
                    let mut comp = super::ops_first_compress::OpsFirstCompressSink::new(|op: &crate::circuit::Op| {
                        out_buf.push(*op);
                        if out_buf.len() >= 65_536 {
                            let _ = tx_ops.send(std::mem::replace(&mut out_buf, Vec::with_capacity(65_536)));
                        }
                    });
                    while let Ok(ops) = rx_fold.recv() {
                        for op in &ops { comp.push_op(op); }
                    }
                    comp.finish()
                };
                if !out_buf.is_empty() { let _ = tx_ops.send(out_buf); }
                drop(tx_ops);
                cmp_stats
            })
            .expect("spawn h_compress");

        let h_writer = std::thread::Builder::new()
            .name("q619-prod-writer".into())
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

        let report = stream_circuit_619_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
            if !chunk.is_empty() { let _ = tx_alg.send(chunk.to_vec()); }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, wc_stats, fold_stats) = h_tail_fold.join().expect("h_tail_fold");
        let cmp_stats = h_compress.join().expect("h_compress");
        h_writer.join().expect("h_writer");
        (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats, cmp_stats)
    });
    super::cl::CL_SHARED_CACHE_INTEGRATED.store(false, Ordering::Relaxed);
    super::ops_first_compress::reset_a3_scan_levers();
    super::ops_first_compress::reset_a1_post_levers();
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
    post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);

    let tail_len = post_pass::tail_rows().len() as u64;
    let final_total = cmp_stats.out_ops + tail_len;
    let static_t = cmp_stats.out_ccx + cmp_stats.out_ccz;
    eprintln!(
        "\n=== BUILD_619_STREAMING COMPLETE ({:.2}s, threads={}, preset={}) ===",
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
        "  algebra   : in={} -> out={} (saved={}) | row_a_post: out={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) | tail_schn: out={} | whole_cln: out={} (meas={} elig={} simp={}) | fold: out={} | ir_comp: out={} (saved={})",
        alg_stats.in_rows, alg_stats.out_rows, alg_stats.in_rows.saturating_sub(alg_stats.out_rows),
        row_a_stats.out_rows, row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1, wc_stats.simpler_ccx,
        fold_stats.out_ops, cmp_stats.out_ops, fold_stats.out_ops.saturating_sub(cmp_stats.out_ops)
    );
    eprintln!(
        "  FINAL 619Q: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total, tail_len, static_t, cmp_stats.out_ccx, cmp_stats.out_ccz,
        619u128 * (static_t as u128),
        cmp_stats.out_hmr, cmp_stats.max_q + 1, cmp_stats.max_q, cmp_stats.max_bit, cmp_stats.depth
    );
    eprintln!(
        "[M] Q619_BUILD_SUMMARY pp={} FINAL={} T={} hmr={} max_q={} max_bit={} depth={} QxT={}",
        pp.name, final_total, static_t, cmp_stats.out_hmr, cmp_stats.max_q, cmp_stats.max_bit, cmp_stats.depth,
        619u128 * (static_t as u128)
    );
    assert!(cmp_stats.max_q <= 618, "build_619: expected max_q<=618 (619Q), got {}", cmp_stats.max_q);
    assert!(cmp_stats.max_bit <= 65534, "build_619: max_bit={} > 65534", cmp_stats.max_bit);
    assert_eq!(cmp_stats.depth, 0, "build_619: final depth={} != 0", cmp_stats.depth);
    if enforce_cap {
        assert!(final_total <= HARD_OP_CAP_619, "build_619: final_total={} > {}!", final_total, HARD_OP_CAP_619);
    }
    (report, alg_stats, final_total, static_t)
}

/// Production entrypoint for `Q = 619` (`max_q <= 618`, Pure-NCT) streaming circuit builder.
pub fn build_619_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats, u64, u64) {
    std::thread::Builder::new()
        .name("q619-prod-main".into())
        .stack_size(32 << 20)
        .spawn(|| {
            let mut walks = Prod619WalksSlots::default_prod();
            let mut scans = Prod619ScansSlots::default_prod();
            let mut big4 = Prod619Big4Slots;
            build_619_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
        })
        .expect("spawn q619-prod-main")
        .join()
        .expect("q619-prod-main panicked")
}

/// Full 28-segment `Q = 619` (`max_q <= 618`) live 3-Simulator verification
/// (`SIM A` `b768=all-1s`, `SIM B` `b768=0`, `SIM C` `b768=0xaaaa`, `SIM P` 1-bit `Z_c` phase poison,
/// `SIM Q` **mid-circuit** 1-bit ancilla `X(618)` poison injected inside `b768` at `ScanIp -> Patch15` boundary).
pub fn verify_whole_circuit_619_3sim_pp<W: Walks619Slots, S: Scans619Slots, B: Big4_619Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    pp: Q623PostCfg,
    enforce_cap: bool,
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

    let mut xof_pts = xof_seeded(b"q619-whole-circuit-3sim-live-v1");
    let pts = Arc::new(generate_test_points(&mut xof_pts, 64, 4));
    assert!(pts.targets.len() >= 64);

    let tail_rows = Arc::new(post_pass::tail_rows());
    post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);
    super::ops_first_compress::apply_a1_post_levers(!pp.join_merge);
    super::ops_first_compress::apply_a3_scan_levers(!pp.join_merge);
    super::cl::CL_SHARED_CACHE_INTEGRATED.store(true, Ordering::Relaxed);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_619,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: false,
        ..StreamPostConfig::default()
    };

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum PoisonMode { None, DropFirstCondZ, MidCircuitFlipAncilla }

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
        anc_poison_injected: bool,
        anc_poison_q: usize,
        anc_poison_ops_after: usize,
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
            .name(format!("sim619-{name_tag}"))
            .stack_size(16 << 20)
            .spawn(move || {
                let mut h = Shake256::default();
                h.update(rng_tag);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(TARGET_WIDTH_619, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
                let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
                let mut initialized = false;
                let mut b768_injected = false;
                let mut z_poison_dropped = false;
                let mut z_poison_bit = 0usize;
                let mut anc_poison_injected = false;
                let mut anc_poison_q = 0usize;
                let mut anc_poison_ops_after = 0usize;
                let mut cond_bits: Vec<usize> = Vec::with_capacity(8);
                let mut sim_cond_depth = 0usize;
                let mut sim_rows_seen = 0usize;
                let mut snap_q = vec![0u64; TARGET_WIDTH_619];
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
                            if poison == PoisonMode::DropFirstCondZ || poison == PoisonMode::MidCircuitFlipAncilla {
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
                    } else {
                        sim_rows_seen += buf.len();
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

                    if poison == PoisonMode::MidCircuitFlipAncilla && b768_injected {
                        if anc_poison_injected {
                            anc_poison_ops_after += buf.len();
                            sim.apply_chunk(&mut exec, buf.iter());
                            continue;
                        }
                        let mut inj_pos: Option<usize> = None;
                        for (i, op) in buf.iter().enumerate() {
                            if op.kind == OperationType::PushCondition {
                                cond_bits.push(op.c_condition.0 as usize);
                            } else if op.kind == OperationType::PopCondition {
                                cond_bits.pop();
                            } else if sim_rows_seen >= 2_500_000_000
                                && cond_bits.len() == 1
                                && op.kind == OperationType::BitStore0
                                && op.c_target == BitId(11_846)
                            {
                                inj_pos = Some(i);
                                break;
                            }
                        }
                        if let Some(pos) = inj_pos {
                            sim.apply_chunk(&mut exec, buf[..=pos].iter());
                            let q_anc = Q619_BIG4_SIGMA as usize; // q618: clean |0> at ScanIp -> Patch15 boundary inside b768!
                            assert_eq!(sim.qubits[q_anc], 0, "SIM Q mid-circuit poison target q{q_anc} not clean |0>!");
                            let x_anc = row_to_op([6, q_anc as u16, NONE, NONE]);
                            sim.apply_chunk(&mut exec, std::iter::once(&x_anc));
                            anc_poison_injected = true;
                            anc_poison_q = q_anc;
                            anc_poison_ops_after += buf.len() - (pos + 1);
                            sim.apply_chunk(&mut exec, buf[pos + 1..].iter());
                            continue;
                        }
                    }

                    sim.apply_chunk(&mut exec, buf.iter());
                }
                let tail_ops: Vec<crate::circuit::Op> = tail_c.iter().map(|&r| row_to_op(r)).collect();
                if poison == PoisonMode::MidCircuitFlipAncilla && anc_poison_injected {
                    anc_poison_ops_after += tail_ops.len();
                }
                sim.apply_chunk(&mut exec, tail_ops.iter());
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
                    anc_poison_injected,
                    anc_poison_q,
                    anc_poison_ops_after,
                }
            })
            .expect("spawn sim619")
    };

    let (tx_sa, rx_sa) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sb, rx_sb) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sc, rx_sc) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sp, rx_sp) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let (tx_sq, rx_sq) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(16);
    let h_sim_a = spawn_sim("A", b"q619-3sim-A-all1", None, PoisonMode::None, rx_sa, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_b = spawn_sim("B", b"q619-3sim-B-zero", Some(0u64), PoisonMode::None, rx_sb, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_c = spawn_sim("C", b"q619-3sim-C-aaaa", Some(0xaaaa_aaaa_aaaa_aaaa_u64), PoisonMode::None, rx_sc, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_p = spawn_sim("P", b"q619-3sim-A-all1", None, PoisonMode::DropFirstCondZ, rx_sp, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_q = spawn_sim("Q", b"q619-3sim-A-all1", None, PoisonMode::MidCircuitFlipAncilla, rx_sq, Arc::clone(&pts), Arc::clone(&tail_rows));

    let mut b65532_touched = 0usize;
    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats, cmp_stats) = std::thread::scope(|sc| {
        let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_fold, rx_fold) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_alg = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_619, |rows: &[Row]| {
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
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_619, |rows: &[Row]| {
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
                let (tail_stats, wc_stats, fold_stats) = {
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q622_ops_first(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            tx_fold.send(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536))).expect("tx_fold");
                        }
                    });
                    let (t_st, w_st) = {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_619,
                            post_pass::WHOLE_CLEANUP_SCRATCH,
                            pp.whole_cln_cap,
                            |rows: &[Row]| fold.push_rows(rows),
                        );
                        let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| wc.push_slice(rows));
                        while let Ok(chunk) = rx_tail.recv() { tail_sink.push_slice(&chunk); }
                        (tail_sink.finish(), wc.finish())
                    };
                    let f_st = fold.finish();
                    if !op_buf.is_empty() { tx_fold.send(op_buf).expect("tx_fold final"); }
                    (t_st, w_st, f_st)
                };
                drop(tx_fold);
                (tail_stats, wc_stats, fold_stats)
            })
            .expect("spawn h_tail_fold");

        let h_compress = std::thread::Builder::new()
            .name("q619-3sim-compress".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut out_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let send_all = |buf: Vec<crate::circuit::Op>| {
                    if buf.is_empty() { return; }
                    let arc = Arc::new(buf);
                    tx_sa.send(Arc::clone(&arc)).expect("tx_sa");
                    tx_sb.send(Arc::clone(&arc)).expect("tx_sb");
                    tx_sc.send(Arc::clone(&arc)).expect("tx_sc");
                    tx_sp.send(Arc::clone(&arc)).expect("tx_sp");
                    tx_sq.send(arc).expect("tx_sq");
                };
                let cmp_stats = {
                    let mut comp = super::ops_first_compress::OpsFirstCompressSink::new(|op: &crate::circuit::Op| {
                        out_buf.push(*op);
                        if out_buf.len() >= 65_536 {
                            let full = std::mem::replace(&mut out_buf, Vec::with_capacity(65_536));
                            send_all(full);
                        }
                    });
                    while let Ok(ops) = rx_fold.recv() {
                        for op in &ops { comp.push_op(op); }
                    }
                    comp.finish()
                };
                send_all(out_buf);
                drop(tx_sa);
                drop(tx_sb);
                drop(tx_sc);
                drop(tx_sp);
                drop(tx_sq);
                cmp_stats
            })
            .expect("spawn h_compress");

        let report = stream_circuit_619_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
            for &r in chunk {
                if r.contains(&65532) { b65532_touched += 1; }
            }
            if !chunk.is_empty() { tx_alg.send(chunk.to_vec()).expect("tx_alg"); }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, wc_stats, fold_stats) = h_tail_fold.join().expect("h_tail_fold");
        let cmp_stats = h_compress.join().expect("h_compress");
        (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats, cmp_stats)
    });
    super::cl::CL_SHARED_CACHE_INTEGRATED.store(false, Ordering::Relaxed);
    super::ops_first_compress::reset_a3_scan_levers();
    super::ops_first_compress::reset_a1_post_levers();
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
    assert!(
        sim_q.anc_poison_injected && sim_q.anc_poison_ops_after >= 50_000,
        "SIM Q mid-circuit ancilla poison did not fire inside live body (injected={}, ops_after={})!",
        sim_q.anc_poison_injected, sim_q.anc_poison_ops_after
    );
    let reg_q = &sim_a.reg_q;
    let tail = &*tail_rows;

    let mut is_out_q = [false; TARGET_WIDTH_619];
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
    let anc_err_a: usize = (0..TARGET_WIDTH_619).filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0).count();
    let dirty_a_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_cache: u64 = (super::cl::CL_CACHE_BASE as usize..super::cl::CL_CACHE_END as usize).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_62550: u64 = sim_a.bits[62_550] | sim_a.bits[62_551];
    let dirty_a_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_big4: u64 = (64_100..=65_031).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_65500: u64 = sim_a.bits[65_500] | sim_a.bits[65_501];
    let dirty_a_65532: u64 = sim_a.bits[65_532];
    let dirty_a_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_a.bits[b]);

    let mut leak_b_q = 0u64;
    for q in 0..TARGET_WIDTH_619 { leak_b_q |= sim_b.qubits[q] ^ sim_b.snap_q[q]; }
    let leak_b_ph = sim_b.phase ^ sim_b.snap_ph;
    let dirty_b_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_b.bits[b]);
    let dirty_b_cache: u64 = (super::cl::CL_CACHE_BASE as usize..super::cl::CL_CACHE_END as usize).fold(0u64, |a, b| a | sim_b.bits[b]);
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
    let anc_err_c: usize = (0..TARGET_WIDTH_619).filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0).count();
    let mut leak_c_dis_q = 0u64;
    for q in 0..TARGET_WIDTH_619 { leak_c_dis_q |= (sim_c.qubits[q] ^ sim_c.snap_q[q]) & dis_c; }
    let leak_c_dis_ph = (sim_c.phase ^ sim_c.snap_ph) & dis_c;
    let dirty_c_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_cache: u64 = (super::cl::CL_CACHE_BASE as usize..super::cl::CL_CACHE_END as usize).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_62550: u64 = sim_c.bits[62_550] | sim_c.bits[62_551];
    let dirty_c_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_big4: u64 = (64_100..=65_031).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_65500: u64 = sim_c.bits[65_500] | sim_c.bits[65_501];
    let dirty_c_65532: u64 = sim_c.bits[65_532];
    let dirty_c_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_c.bits[b]);

    let final_total = cmp_stats.out_ops + tail.len() as u64;
    let static_t = cmp_stats.out_ccx + cmp_stats.out_ccz;
    eprintln!("\n=== [M] Q=619 WHOLE-CIRCUIT 3-SIM LIVE VERIFICATION ({:.1}s, preset={}) ===", t0.elapsed().as_secs_f64(), pp.name);
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) -> tail={} -> wc={} (meas={} elig={}) -> fold={} -> ir_comp={} (saved={}) -> FINAL={} (+{} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={} | b65532_up={}",
        report.post.raw_ops, report.post.post_ops, alg_stats.out_rows, row_a_stats.out_rows,
        row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1,
        fold_stats.out_ops, cmp_stats.out_ops, fold_stats.out_ops.saturating_sub(cmp_stats.out_ops),
        final_total, tail.len(), static_t, cmp_stats.out_ccx, cmp_stats.out_ccz,
        619u128 * (static_t as u128),
        cmp_stats.out_hmr, cmp_stats.max_q + 1, cmp_stats.max_q, cmp_stats.max_bit, cmp_stats.depth, b65532_touched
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
    let anc_err_p: usize = (0..TARGET_WIDTH_619).filter(|&q| !is_out_q[q] && (sim_p.qubits[q] & pm_p) != 0).count();
    let pm_q = check_ec(&sim_q);
    let ph_err_q = (sim_q.phase & pm_q).count_ones();
    let anc_err_q: usize = (0..TARGET_WIDTH_619).filter(|&q| !is_out_q[q] && (sim_q.qubits[q] & pm_q) != 0).count();
    eprintln!(
        "  SIM C (b768=0xaaaa): PASS={}/32 ph_err={} anc_err={} | dis_q_leak={:#x} dis_ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_walk={:#x} cl_big4={:#x} cl_65532={:#x} cl_hi={:#x}",
        pm_c.count_ones(), ph_err_c, anc_err_c, leak_c_dis_q, leak_c_dis_ph, dirty_c_b512, dirty_c_62550, dirty_c_walk, dirty_c_big4, dirty_c_65532, dirty_c_hi
    );
    eprintln!(
        "  SIM P (1-bit Z_c phase-poison, c_bit={}): PASS={}/64 ph_err_caught={}/64 anc_err={}",
        sim_p.z_poison_bit, pm_p.count_ones(), ph_err_p, anc_err_p
    );
    eprintln!(
        "  SIM Q (MID-CIRCUIT 1-bit ancilla X-poison, q_anc={}, ops_after={}): PASS={}/64 ph_err={} anc_err_caught={}",
        sim_q.anc_poison_q, sim_q.anc_poison_ops_after, pm_q.count_ones(), ph_err_q, anc_err_q
    );

    assert!(cmp_stats.max_q <= 618, "max_q={} > 618 (619Q)!", cmp_stats.max_q);
    if enforce_cap {
        assert!(final_total <= HARD_OP_CAP_619, "FINAL ops {} > 4,000,000,000!", final_total);
    }
    assert!(cmp_stats.max_bit <= 65534, "max_bit={} > 65534!", cmp_stats.max_bit);
    assert_eq!(cmp_stats.depth, 0, "final depth != 0!");
    assert_eq!(b65532_touched, 0, "reserved bit 65532 touched upstream of RowAChainSink!");
    assert!(pm_a.count_ones() >= 60, "Sim A PASS too low: {}/64", pm_a.count_ones());
    assert_eq!(ph_err_a, 0, "Sim A phase error!");
    assert_eq!(anc_err_a, 0, "Sim A ancilla error!");
    assert_eq!(dirty_a_b512, 0, "Sim A dirty b512..=9985!");
    assert_eq!(dirty_a_cache, 0, "Sim A dirty cl_cache 52000..56350!");
    assert_eq!(dirty_a_62550, 0, "Sim A dirty b62550!");
    assert_eq!(dirty_a_walk, 0, "Sim A dirty b62552..=63999!");
    assert_eq!(dirty_a_big4, 0, "Sim A dirty b64100..=65031!");
    assert_eq!(dirty_a_65500, 0, "Sim A dirty b65500/65501!");
    assert_eq!(dirty_a_65532, 0, "Sim A dirty b65532!");
    assert_eq!(dirty_a_hi, 0, "Sim A dirty b65032..=65534!");
    assert_eq!(leak_b_q, 0, "Sim B qubit leak!");
    assert_eq!(leak_b_ph, 0, "Sim B phase leak!");
    assert_eq!(dirty_b_b512, 0, "Sim B dirty b512..=9985!");
    assert_eq!(dirty_b_cache, 0, "Sim B dirty cl_cache 52000..56350!");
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
    assert_eq!(dirty_c_cache, 0, "Sim C dirty cl_cache 52000..56350!");
    assert_eq!(dirty_c_62550, 0, "Sim C dirty b62550!");
    assert_eq!(dirty_c_walk, 0, "Sim C dirty b62552..=63999!");
    assert_eq!(dirty_c_big4, 0, "Sim C dirty b64100..=65031!");
    assert_eq!(dirty_c_65500, 0, "Sim C dirty b65500/65501!");
    assert_eq!(dirty_c_65532, 0, "Sim C dirty b65532!");
    assert_eq!(dirty_c_hi, 0, "Sim C dirty b65032..=65534!");
    assert_eq!(pm_p, pm_a, "SIM P 1-bit Z_c poison altered classical output mask!");
    assert_eq!(anc_err_p, 0, "SIM P 1-bit Z_c poison altered ancilla cleanliness!");
    assert!(ph_err_p > 0, "SIM P 1-bit Z_c phase-poison NOT caught (ph_err_p == 0)!");
    assert_eq!(pm_q, pm_a, "SIM Q mid-circuit ancilla X-poison altered classical output mask!");
    assert_eq!(ph_err_q, 0, "SIM Q mid-circuit ancilla X-poison altered phase!");
    assert!(anc_err_q > 0, "SIM Q mid-circuit ancilla X-poison NOT caught (anc_err_q == 0)!");
    eprintln!("WHOLE_CIRCUIT_619_3SIM_PASS");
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

    fn random_start(tag: &str) -> [u64; TARGET_WIDTH_619] {
        let mut xr = xof(tag);
        let mut st = [0u64; TARGET_WIDTH_619];
        let mut buf = [0u8; 8];
        for q in 0..TARGET_WIDTH_619 {
            xr.read(&mut buf);
            st[q] = u64::from_le_bytes(buf);
        }
        st
    }

    fn run_perm(rows: &[Row], start: &[u64; TARGET_WIDTH_619]) -> ([u64; TARGET_WIDTH_619], u64) {
        let mut xr = xof("perm-sim-619");
        let mut sim = Simulator::new(TARGET_WIDTH_619, 65_535, &mut xr);
        for q in 0..TARGET_WIDTH_619 {
            sim.qubits[q] = start[q];
        }
        let mut exec = crate::sim::SimExecState::new();
        let ops: Vec<_> = rows.iter().map(|&r| row_to_op(r)).collect();
        sim.apply_chunk(&mut exec, ops.iter());
        let mut out = [0u64; TARGET_WIDTH_619];
        out.copy_from_slice(&sim.qubits[..TARGET_WIDTH_619]);
        (out, sim.phase)
    }

    #[test]
    fn layouts_and_walk_iface_fit_619() {
        for &n in &BIG4_N_619 {
            let lay = layout_canonical_619(n);
            eprintln!(
                "[M] LAYOUT_619 n={n}: r=0..{} clean={}..{} ({}) y={}..{} pass={}..{} ({})",
                n, lay.clean[0], lay.clean[0] + lay.clean.len() as u16, lay.clean.len(),
                lay.y[0], lay.y[0] + 256, lay.pass[0], lay.pass[0] + lay.pass.len() as u16, lay.pass.len()
            );
        }
        let w1 = walk_iface_h1_619();
        let w2 = walk_iface_h2_619();
        eprintln!(
            "[M] WALK_IFACE_619 H1: r={} p={} v={} sig={} r_lim={} e={}",
            w1.r_lanes.len(), w1.p_lanes.len(), w1.v_lanes.len(), w1.sig_lane, w1.r_lim, w1.e_walk
        );
        eprintln!(
            "[M] WALK_IFACE_619 H2: r={} p={} v={} sig={} r_lim={} e={}",
            w2.r_lanes.len(), w2.p_lanes.len(), w2.v_lanes.len(), w2.sig_lane, w2.r_lim, w2.e_walk
        );
        for &(r_w, e, n_lo) in &SCAN_GEOM_619 {
            let x = scan_exit_619(r_w, e);
            assert_eq!(x.p_lo.len(), n_lo);
            eprintln!(
                "[M] SCAN_EXIT_619 r_w={r_w} e={e}: pool={} y={}..{} p_lo={} sig={}",
                x.pool.len(), x.y_full[0], x.y_full[0] + 256, x.p_lo.len(), x.sig
            );
        }
    }

    #[test]
    fn scan_to_big4_widths_match_619() {
        for &(r_w, e, n, e_next) in &[(124usize, 16usize, 132usize, 20usize), (131, 20, 125, 17)] {
            let x = scan_exit_619(r_w, e);
            assert_eq!(x.p_lo.len() + x.out.len(), n);
            let lay = layout_canonical_619(n);
            let riders = lay.pass.len() - 1;
            let erased = r_w - riders;
            assert_eq!(erased, e_next);
            assert_eq!(x.pool.len() + erased, lay.clean.len());
            eprintln!(
                "[M] SEAM_WIDTH_619 scan(r_w={r_w},e={e}) -> item(n={n}): r {}+{}={n} | riders {riders} + erased {erased} = {r_w} | clean {}+{erased}={}",
                x.p_lo.len(), x.out.len(), x.pool.len(), lay.clean.len()
            );
        }
    }

    #[test]
    fn seams_scan_to_big4_619_cert_and_poison() {
        let cases: [(&str, usize, usize, usize, Vec<u16>, PieceId); 2] = [
            ("E1->I4", 124, 16, 132, bigscan_f18_626::m6_erase_bits_f18(20), PieceId::Patch(5)),
            ("E5->I12", 131, 20, 125, bigscan_e1_fp17_626::m6_erase_bits_e1(true, 17), PieceId::Patch(12)),
        ];
        for (name, r_w, e, n, eb, piece) in cases {
            let mut rows: Vec<Row> = Vec::new();
            emit_seam_scan_to_big4_619(r_w, e, n, &eb, &mut rows);
            assert_seam_legal_619(name, piece, &rows);

            let x = scan_exit_619(r_w, e);
            let lay = layout_canonical_619(n);
            let r_src = assembled_r_619(&x, n);
            let riders = lay.pass.len() - 1;

            let mut start = random_start(&format!("seam-619-{name}"));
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
                "[M] SEAM_619 {name}: rows={} routed={}/{} clean={} live=0 max_q<=618 poison={}",
                rows.len(), pairs.len(), pairs.len(), lay.clean.len(), pbad
            );
        }
    }

    #[test]
    fn seams_walk_facing_619_cert_and_poison() {
        enum Kind { ToBig4(WalkIface619, usize, &'static [u16]), ToWalk(WalkIface619, usize, usize) }
        let cases: [(&str, Kind, Vec<u16>, PieceId); 4] = [
            ("ScanB->I2", Kind::ToBig4(walk_iface_h1_619(), 124, &B_OUT_LANES_619),
             bigscan_e1_fp17_626::m6_erase_bits_e1(false, 16), PieceId::E1Item2),
            ("ScanBp->I10", Kind::ToBig4(walk_iface_h2_619(), 131, &BP_OUT_LANES_619),
             bigscan_e5_626::m6_erase_bits_e5(20), PieceId::E5Item10),
            ("F18->W2", Kind::ToWalk(walk_iface_h1_619(), 132, 20),
             entry_bits(&walkpair_k5::W2_ENTRY_HMR_E18_620), PieceId::Patch(6)),
            ("Fp17->W4", Kind::ToWalk(walk_iface_h2_619(), 125, 17),
             entry_bits(&walkpair_k5::W4_ENTRY_HMR_E19_619), PieceId::Patch(14)),
        ];
        for (name, kind, eb, piece) in cases {
            let mut rows: Vec<Row> = Vec::new();
            let mut start = random_start(&format!("seam-619-w-{name}"));
            let mut pairs: Vec<(u16, u16)> = Vec::new();
            let clean_dst: Vec<u16>;
            match kind {
                Kind::ToBig4(w, n, out_lanes) => {
                    emit_seam_scanwalk_to_big4_619(&w, n, out_lanes, &eb, &mut rows);
                    let lay = layout_canonical_619(n);
                    let riders = lay.pass.len() - 1;
                    let (r_src, split) = if n == w.v_lanes.len() {
                        (w.v_lanes.clone(), w.r_lanes[..w.r_lim].to_vec())
                    } else {
                        (w.r_lanes[..w.r_lim].to_vec(), w.v_lanes.clone())
                    };
                    let pool_end = 256 - w.e_walk;
                    for &q in &w.r_lanes[w.r_lim..pool_end] { start[q as usize] = 0; }
                    pairs.extend(r_src.iter().copied().zip(lay.r.iter().copied()));
                    let ysrc: Vec<u16> = w.p_lanes.iter().chain(out_lanes.iter()).copied().collect();
                    pairs.extend(ysrc.iter().copied().zip(lay.y.iter().copied()));
                    pairs.extend(split[..riders].iter().copied().zip(lay.pass[..riders].iter().copied()));
                    pairs.push((w.sig_lane, *lay.pass.last().unwrap()));
                    clean_dst = lay.clean.clone();
                }
                Kind::ToWalk(w, r_w, e) => {
                    emit_seam_scan_to_walk_619(&w, r_w, e, &eb, &mut rows);
                    let x = scan_exit_619(r_w, e);
                    for &q in &x.pool { start[q as usize] = 0; }
                    let assembled: Vec<u16> = x.p_lo.iter().chain(x.out.iter()).copied().collect();
                    let (to_r, to_v) = if r_w == w.r_lim { (x.r_full.clone(), assembled) } else { (assembled, x.r_full.clone()) };
                    pairs.extend(to_r.iter().copied().zip(w.r_lanes[..w.r_lim].iter().copied()));
                    pairs.extend(to_v.iter().copied().zip(w.v_lanes.iter().copied()));
                    pairs.extend(x.y_full[..w.p_lanes.len()].iter().copied().zip(w.p_lanes.iter().copied()));
                    pairs.push((x.sig, w.sig_lane));
                    clean_dst = w.r_lanes[w.r_lim..].to_vec();
                }
            }
            assert_seam_legal_619(name, piece, &rows);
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
                "[M] SEAM_619 {name}: rows={} routed={}/{} erased={} clean_dst={} live=0 max_q<=618 poison={}",
                rows.len(), pairs.len(), pairs.len(), eb.len(), clean_dst.len(), pbad
            );
        }
    }

    #[test]
    fn seam_mid_to_w3_619_is_hmr_only() {
        let mut rows: Vec<Row> = Vec::new();
        emit_seam_mid_to_w3_619(256, &mut rows);
        assert_eq!(rows.len(), WALK_E_H2_619);
        assert!(rows.iter().all(|r| r[0] == 12));
        let start = random_start("seam-619-mid");
        let (end, _) = run_perm(&rows, &start);
        let live = (0..WALK_E_H2_619).filter(|&j| end[(256 + 237 + j as u16) as usize] != 0).count();
        assert_eq!(live, 0);
        eprintln!("[M] SEAM_619 Mid->W3: rows={} all-Hmr erased={WALK_E_H2_619} live=0", rows.len());
    }

    #[test]
    fn cneg_mod_p_619_cert() {
        use alloy_primitives::U256;
        let p = U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();
        for &(n, extra_pass) in &[(124usize, 4usize), (125usize, 3usize)] {
            let lay = layout_canonical_619(n);
            let mut dirty128: Vec<u16> = Vec::with_capacity(128);
            dirty128.extend_from_slice(&lay.r);
            dirty128.extend_from_slice(&lay.pass[0..extra_pass]);
            let mut rows = Vec::new();
            emit_cneg_mod_p_619(Q619_BIG4_SIGMA, &lay.y, &lay.clean[..35], &dirty128, &mut rows);
            let cs = cuts::piece_stats(&rows);
            assert!(cs.max_q.unwrap() <= 618, "cneg n={n} max_q={} > 618", cs.max_q.unwrap());

            let mut start = random_start(&format!("cneg-619-n{n}"));
            for &q in &lay.clean { start[q as usize] = 0; }
            let mut ys = Vec::with_capacity(64);
            let mut xr = xof(&format!("cneg-619-vals-n{n}"));
            let mut buf = [0u8; 32];
            for s in 0..64 {
                xr.read(&mut buf);
                let mut v = U256::from_le_bytes(buf);
                if s == 0 { v = U256::ZERO; }
                else if v >= p { v -= p; }
                ys.push(v);
            }
            for (i, &q) in lay.y.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if ys[s].bit(i) { m |= 1u64 << s; } }
                start[q as usize] = m;
            }
            let (end, ph) = run_perm(&rows, &start);
            assert_eq!(ph, 0, "cneg n={n} phase err");
            for &q in &lay.clean { assert_eq!(end[q as usize], 0, "cneg n={n} dirty clean q={q}"); }
            for &q in &dirty128 { assert_eq!(end[q as usize], start[q as usize], "cneg n={n} dirty q={q}"); }
            for s in 0..64 {
                let sig = ((start[Q619_BIG4_SIGMA as usize] >> s) & 1) != 0;
                let exp = if sig && !ys[s].is_zero() { p - ys[s] } else { ys[s] };
                let mut got = U256::ZERO;
                for (i, &q) in lay.y.iter().enumerate() {
                    if ((end[q as usize] >> s) & 1) != 0 { got.set_bit(i, true); }
                }
                assert_eq!(got, exp, "cneg n={n} mismatch shot {s}");
            }
            eprintln!("[M] CNEG_619 n={n}: ops={} ccx={} max_q={} 64/64 PASS", cs.ops, cs.ccx, cs.max_q.unwrap());
        }
    }

    #[test]
    fn scan_b_619_64shot_cert() {
        use alloy_primitives::U256;
        use quantum_ecc::eval_stream::generate_test_points;

        let p = U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();
        let mod_sub = |a: U256, b: U256| if a >= b { a - b } else { a + (p - b) };
        let half_gcd_132 = |x: U256| -> (U256, U256, bool) {
            let lim = U256::from(1u64) << 132;
            let (mut r0, mut r1) = (p, x % p);
            let (mut t0, mut t0n) = (U256::ZERO, false);
            let (mut t1, mut t1n) = (U256::from(1u64), false);
            while r1 >= lim {
                let (q, r2) = r0.div_rem(r1);
                let qt = q * t1;
                let (nt, ntn) = if t0n != t1n { (t0 + qt, t0n) } else if t0 >= qt { (t0 - qt, t0n) } else { (qt - t0, !t1n) };
                r0 = r1; r1 = r2; t0 = t1; t0n = t1n; t1 = nt; t1n = ntn;
            }
            (r1, t1, t1n)
        };

        let mut rows: Vec<Row> = Vec::with_capacity(300_000_000);
        cuts_walkscans_e19::emit_b_619_630blk(&mut |r| rows.push(r));
        let cs = cuts::piece_stats(&rows);
        let max_q = cs.max_q.expect("non-empty ScanB_619");
        assert!(max_q <= 618, "ScanB_619 max_q={max_q} > 618!");

        let mut xof_pts = xof("scanb-619-64shot-cert-v1");
        let pts = generate_test_points(&mut xof_pts, 64, 4);
        let mut xof_sim = xof("scanb-619-64shot-sim-v1");
        let mut sim = Simulator::new(TARGET_WIDTH_619, 65_535, &mut xof_sim);
        let mut exec = crate::sim::SimExecState::new();

        let mut exp_w = [U256::ZERO; 64];
        let mut hmr_prep: Vec<Row> = Vec::new();
        for s in 0..64usize {
            let mask = 1u64 << s;
            let (xt, yt) = pts.targets[s];
            let (xo, yo) = pts.offsets[s];
            let dx = mod_sub(xt, xo);
            let dy = mod_sub(yt, yo);
            let (r1, v1, sig1) = half_gcd_132(dx);
            assert!(v1 < (U256::from(1u64) << 124));
            exp_w[s] = dy;
            for b in 0..256 {
                if xo.bit(b) { sim.bits[b] |= mask; }
                if yo.bit(b) { sim.bits[256 + b] |= mask; }
            }
            for b in 0..132 {
                if r1.bit(b) { sim.qubits[b] |= mask; }
            }
            for b in 0..238 {
                if dy.bit(b) { sim.qubits[256 + b] |= mask; }
            }
            for b in 0..124 {
                if v1.bit(b) { sim.qubits[494 + b] |= mask; }
            }
            if sig1 { sim.qubits[618] |= mask; }
            for j in 0..18usize {
                if dy.bit(238 + j) { sim.qubits[238 + j] |= mask; }
            }
        }
        for (j, &(_q, bit)) in walkpair_k5::W1_ENTRY_HMR_E18_620.iter().enumerate() {
            hmr_prep.push([12, 238 + j as u16, bit, NONE]);
        }
        let prep_ops: Vec<_> = hmr_prep.iter().map(|&r| row_to_op(r)).collect();
        sim.apply_chunk(&mut exec, prep_ops.iter());

        let mut buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
        for chunk in rows.chunks(65_536) {
            buf.clear();
            for &r in chunk { buf.push(row_to_op(r)); }
            sim.apply_chunk(&mut exec, buf.iter());
        }

        let mut ok_mask = 0u64;
        for s in 0..64usize {
            let mut got = U256::ZERO;
            for b in 0..238 {
                if ((sim.qubits[256 + b] >> s) & 1) != 0 { got.set_bit(b, true); }
            }
            for j in 0..18 {
                if ((sim.qubits[238 + j] >> s) & 1) != 0 { got.set_bit(238 + j, true); }
            }
            if got == exp_w[s] { ok_mask |= 1u64 << s; }
        }
        let pass = ok_mask.count_ones();
        let anc_err = (132..238usize).filter(|&q| (sim.qubits[q] & ok_mask) != 0).count();
        let ph_err = (sim.phase & ok_mask).count_ones();
        let repay_dirty = walkpair_k5::W1_ENTRY_HMR_E18_620.iter().filter(|&&(_, b)| sim.bits[b as usize] != 0).count();
        eprintln!(
            "[M] SCAN_B_619 64-SHOT CERT: max_q={max_q} raw_ops={} raw_ccx={} hmr={} pass={pass}/64 anc={anc_err} ph={ph_err} repay_dirty={repay_dirty}",
            cs.ops, cs.ccx, cs.hmr
        );
        assert!(pass >= 62, "ScanB_619 pass too low: {pass}/64");
        assert_eq!((anc_err, ph_err, repay_dirty), (0, 0, 0));
    }

    /// Dry-run streaming build of full 28-segment `Q = 619` circuit to measure exact `FINAL` ops (no disk write, no cap panic).
    #[test]
    #[ignore]
    fn measure_619_streaming_final_dryrun() {
        let mut walks = Prod619WalksSlots::default_prod();
        let mut scans = Prod619ScansSlots::default_prod();
        let mut big4 = Prod619Big4Slots;
        build_619_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, false, false);
    }

    /// Gate 2: full 28-segment `Q = 619` (`max_q <= 618`, Pure-NCT) live 3-Simulator verification + mid-circuit `SIM Q`.
    #[test]
    #[ignore]
    fn verify_whole_circuit_619_3sim_pure_nct() {
        let mut walks = Prod619WalksSlots::default_prod();
        let mut scans = Prod619ScansSlots::default_prod();
        let mut big4 = Prod619Big4Slots;
        verify_whole_circuit_619_3sim_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true);
    }

    /// Pre-cap-gate 3-Sim diagnostic (enforces 0 value/phase/ancilla/classic dirt + mid-circuit SIM Q, reports exact FINAL).
    #[test]
    #[ignore]
    fn verify_whole_circuit_619_3sim_nocap() {
        let mut walks = Prod619WalksSlots::default_prod();
        let mut scans = Prod619ScansSlots::default_prod();
        let mut big4 = Prod619Big4Slots;
        verify_whole_circuit_619_3sim_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, false);
    }
}
