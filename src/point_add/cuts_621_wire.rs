//! Route-D3 Asym-(127, 129) `Q = 621` (`max_q <= 620`, `H = 0`) seam layer and integration.
//!
//! Parameters:
//! - **Big-Scan `e` tuple**: `(e_E1, e_F18, e_E5, e_Fp17) = (18, 20, 20, 18)` (`SCAN_POOL_621 = 108`, `sig = 620`).
//! - **Big-4 `C = n - 1`, `n` per item**: `I2`/`I12` at `n = 127` (`C = 126`, `pass = 112`),
//!   `I4`/`I10` at `n = 129` (`C = 128`, `pass = 108`).
//! - **Walk (`H = 0`)**: `r(256) + p(237) + v(127) + sig(1) = 621` (`V[124]` relocated `621 -> 499`, `h = 499` dropped).
//!
//! Width identities, all exactly 621 (`max_q = 620`):
//! ```text
//!   Big-4 n=127 (I2/I12):  r(127) + clean(126) + y(256) + pass(112) = 621
//!   Big-4 n=129 (I4/I10):  r(129) + clean(128) + y(256) + pass(108) = 621
//!   Scan  r_w=127/e=18:    127 + 18 + 108 + 256 + 111 + 1(sig)      = 621
//!   Scan  r_w=129/e=20:    129 + 20 + 108 + 256 + 107 + 1(sig)      = 621
//!   Walk  (Route-D3 H=0):  r(256) + p(237) + v(127) + sig(1)        = 621
//! ```

#![allow(dead_code)]

use super::algebra;
use super::cuts::{self, PieceId};
use super::cuts_623_wire::Q623PostCfg;
use super::cuts_625_wire::emit_mid_u1_to_zdiff_625;
use super::cuts_626_wire::prepare_patch15_626;
use super::cuts_628_wire::{
    decode_patch0_and_patch15_626, transform_patch0_628, AlgebraSink, PieceStreamMetric,
    StreamCircuitReport,
};
use super::cuts_big4_wire::{
    Big4SliceReceipt, MappedCoreLayout, WireMode, BIT0_ITEM10, BIT0_ITEM2, BIT0_ITEM4,
};
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::{
    bigscan_e1_fp17_626, bigscan_e5_626, bigscan_f18_626, cuts_walkscans_e19, div_p0b_628,
    scan_ip_linear, walkpair_k5,
};
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_621: usize = 621;
pub const HARD_OP_CAP_621: u64 = 4_000_000_000;
/// Passenger `sigma` lane, shared by every Big-4 item and every Big-Scan at `Q = 621`.
pub const Q621_BIG4_SIGMA: u16 = 620;
/// Fixed dirty-passenger / clean-ancilla pool width in the `Q = 621` Big-Scan layout.
pub const SCAN_POOL_621: usize = 108;

/// `(r_w, e, n_lo)` per Big-Scan, in segment order `E1, F18, E5, Fp17`.
pub const SCAN_GEOM_621: [(usize, usize, usize); 4] =
    [(127, 18, 111), (129, 20, 107), (129, 20, 107), (127, 18, 111)];

/// Big-4 numerator/denominator width `n` per item, in order `I2, I4, I10, I12`.
pub const BIG4_N_621: [usize; 4] = [127, 129, 129, 127];

/// Disjoint private classical bit base for `ITEM 12` (`DIV_621 n=127` uses 139 bits: `64_880..65_019 < 65_032`,
/// disjoint from `BIT0_ITEM10 = 64_600..64_859` and strictly below `65_032..=65_534`).
pub const BIT0_ITEM12_621: u16 = 64_880;
pub const BIT0_ITEM2_621: u16 = BIT0_ITEM2;   // 64_100..64_355 (255 bits)
pub const BIT0_ITEM4_621: u16 = BIT0_ITEM4;   // 64_400..64_541 (141 bits)
pub const BIT0_ITEM10_621: u16 = BIT0_ITEM10; // 64_600..64_859 (259 bits)

/// `r_lim` at the `H = 0` seam level (`r[129..256] == 0` at W1/W3 exit).
pub const WALK_R_LIM_621: usize = 129;
/// Walk-bit-scan output window inside the walk's `r` region (`e19` lineage).
pub const WALK_E_621: usize = 19;

// ===========================================================================
// Layouts
// ===========================================================================

/// Canonical `Q = 621` Big-4 layout at `C = n - 1` for `n in {127, 129}`:
/// `r = 0..n`, `clean = n..2n-1`, `y = 2n-1..2n+255`, `pass = 2n+255..621` (last lane = `sigma = 620`).
pub fn layout_canonical_621(n: usize) -> MappedCoreLayout {
    assert!(n == 127 || n == 129, "Q=621 Big-4 n must be 127 or 129, got {n}");
    let nn = n as u16;
    let r: Vec<u16> = (0..nn).collect();
    let clean: Vec<u16> = (nn..2 * nn - 1).collect();
    let y: Vec<u16> = (2 * nn - 1..2 * nn + 255).collect();
    let pass: Vec<u16> = (2 * nn + 255..TARGET_WIDTH_621 as u16).collect();
    assert_eq!(clean.len(), n - 1);
    assert_eq!(pass.len(), TARGET_WIDTH_621 + 1 - 2 * n - 256);
    assert_eq!(*pass.last().unwrap(), Q621_BIG4_SIGMA);
    assert_eq!(r.len() + clean.len() + y.len() + pass.len(), TARGET_WIDTH_621);
    MappedCoreLayout { width: TARGET_WIDTH_621, r, y, clean, pass }
}

/// One Big-Scan's exit layout at `Q = 621` (`SCAN_POOL_621 = 108`, `sig = 620`).
#[derive(Debug, Clone)]
pub struct ScanExit621 {
    pub r_full: Vec<u16>,
    pub out: Vec<u16>,
    pub pool: Vec<u16>,
    pub y_full: Vec<u16>,
    pub p_lo: Vec<u16>,
    pub sig: u16,
}

pub fn scan_exit_621(r_w: usize, e: usize) -> ScanExit621 {
    let lower = r_w + e + SCAN_POOL_621;
    let n_lo = Q621_BIG4_SIGMA as usize - (lower + 256);
    let l = lower as u16;
    let x = ScanExit621 {
        r_full: (0..r_w as u16).collect(),
        out: (r_w as u16..(r_w + e) as u16).collect(),
        pool: ((r_w + e) as u16..l).collect(),
        y_full: (l..l + 256).collect(),
        p_lo: (l + 256..Q621_BIG4_SIGMA).collect(),
        sig: Q621_BIG4_SIGMA,
    };
    assert_eq!(x.pool.len(), SCAN_POOL_621);
    assert_eq!(x.p_lo.len(), n_lo);
    assert_eq!(
        x.r_full.len() + x.out.len() + x.pool.len() + x.y_full.len() + x.p_lo.len() + 1,
        TARGET_WIDTH_621
    );
    x
}

/// Emit a width-`<= 621` lane permutation `src[i] -> dst[i]` using 3-CX swaps on cycle decomposition.
/// Unlisted lanes (clean pools + erased lanes) are paired arbitrarily so the whole permutation is bijective on `0..621`.
pub fn emit_lane_permutation_621(src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    let mut used_src = [false; TARGET_WIDTH_621];
    let mut used_dst = [false; TARGET_WIDTH_621];
    let mut perm = [NONE; TARGET_WIDTH_621];
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!((s as usize) < TARGET_WIDTH_621 && (d as usize) < TARGET_WIDTH_621);
        assert!(!used_src[s as usize], "duplicate source lane {s}");
        assert!(!used_dst[d as usize], "duplicate destination lane {d}");
        used_src[s as usize] = true;
        used_dst[d as usize] = true;
        perm[s as usize] = d;
    }
    let rem_src: Vec<u16> = (0..TARGET_WIDTH_621 as u16).filter(|&q| !used_src[q as usize]).collect();
    let rem_dst: Vec<u16> = (0..TARGET_WIDTH_621 as u16).filter(|&q| !used_dst[q as usize]).collect();
    assert_eq!(rem_src.len(), rem_dst.len());
    for (&s, &d) in rem_src.iter().zip(rem_dst.iter()) {
        perm[s as usize] = d;
    }
    // `cur_pos[orig]` = current physical lane holding original content `orig`.
    let mut cur_val = [0u16; TARGET_WIDTH_621];
    let mut pos_of = [0u16; TARGET_WIDTH_621];
    for q in 0..TARGET_WIDTH_621 {
        cur_val[q] = q as u16;
        pos_of[q] = q as u16;
    }
    // We want content `orig` to end up at physical lane `perm[orig]`.
    for orig in 0..TARGET_WIDTH_621 {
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

fn assembled_r_621(x: &ScanExit621, n: usize) -> Vec<u16> {
    let mut v = Vec::with_capacity(n);
    v.extend_from_slice(&x.p_lo);
    v.extend_from_slice(&x.out);
    assert_eq!(v.len(), n);
    v
}

// ===========================================================================
// Seams: Big-Scan -> Big-4
// ===========================================================================

/// Seam `E1ScanD_621 -> I4_621` (`r_w = 127, e = 18` -> `n = 129`, erases 20 = `e_F18`).
pub fn emit_seam_e1_to_i4_621(out: &mut Vec<Row>) {
    let eb = bigscan_f18_626::m6_erase_bits_f18(20);
    emit_seam_scan_to_big4_621(127, 18, 129, &eb, out);
}

/// Seam `E5ScanDp_621 -> I12_621` (`r_w = 129, e = 20` -> `n = 127`, erases 18 = `e_Fp17`).
pub fn emit_seam_e5_to_i12_621(out: &mut Vec<Row>) {
    let eb = bigscan_e1_fp17_626::m6_erase_bits_e1(true, 18);
    emit_seam_scan_to_big4_621(129, 20, 127, &eb, out);
}

pub fn emit_seam_scan_to_big4_621(
    r_w: usize,
    e: usize,
    n: usize,
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let x = scan_exit_621(r_w, e);
    let lay = layout_canonical_621(n);
    let r_src = assembled_r_621(&x, n);

    let p_data = lay.pass.len() - 1;
    assert!(p_data <= r_w, "pass wants {p_data} riders but r_full is only {r_w} wires");
    let n_erase = r_w - p_data;
    assert_eq!(
        n_erase,
        erase_bits.len(),
        "seam must erase {n_erase} wires of r_full but was given {} erase bits",
        erase_bits.len()
    );
    assert_eq!(x.pool.len() + n_erase, lay.clean.len(), "clean block must close at C = n - 1");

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
    emit_lane_permutation_621(&src, &dst, out);
}

// ===========================================================================
// Seams: walk-facing (`H = 0`, `max_q <= 620`)
// ===========================================================================

/// Route-D3 `H = 0` walk interface at `Q = 621`:
/// `r(256) + p(237) + v(127) + sig(1) = 621` (contiguous `0..=620`, NO `h_lane`).
#[derive(Debug, Clone)]
pub struct WalkIface621 {
    pub r_lanes: Vec<u16>,
    pub p_lanes: Vec<u16>,
    pub v_lanes: Vec<u16>,
    pub sig_lane: u16,
}

pub fn walk_iface_621() -> WalkIface621 {
    let p = walkpair_k5::asym127_level_params_621(0);
    assert_eq!(p.v_lanes, cuts_walkscans_e19::walk_v_lanes_621(), "walk_iface_621 v_lanes mismatch with ScanB/ScanBp");
    let w = WalkIface621 {
        r_lanes: p.r_lanes,
        p_lanes: p.p_lanes,
        v_lanes: p.v_lanes,
        sig_lane: p.sig_lane,
    };
    w.assert_fits_621();
    w
}

impl WalkIface621 {
    pub fn assert_fits_621(&self) {
        assert_eq!(self.r_lanes.len(), 256, "walk r must be 256");
        assert_eq!(self.p_lanes.len(), 237, "walk p must be 237 at Q=621");
        assert_eq!(self.v_lanes.len(), 127, "Asym-(127,129) walk v must be 127");
        let mut all: Vec<u16> = Vec::with_capacity(TARGET_WIDTH_621);
        all.extend_from_slice(&self.r_lanes);
        all.extend_from_slice(&self.p_lanes);
        all.extend_from_slice(&self.v_lanes);
        all.push(self.sig_lane);
        all.sort_unstable();
        assert!(
            all.iter().copied().eq(0..TARGET_WIDTH_621 as u16),
            "walk interface must be an exact bijection on 0..621"
        );
    }
}

fn entry_bits(tbl: &[(u16, u16)]) -> Vec<u16> {
    tbl.iter().map(|&(_, b)| b).collect()
}

/// Seam `ScanB_621 -> I2_621` (walk exit -> `n = 127, C = 126` item).
pub fn emit_seam_b_to_i2_621(out: &mut Vec<Row>) {
    let eb = bigscan_e1_fp17_626::m6_erase_bits_e1(false, 18);
    emit_seam_scanwalk_to_big4_621(127, &cuts_walkscans_e19::B_OUT_LANES_626, &eb, out);
}

/// Seam `ScanB'_621 -> I10_621` (walk exit -> `n = 129, C = 128` item).
pub fn emit_seam_bp_to_i10_621(out: &mut Vec<Row>) {
    let eb = bigscan_e5_626::m6_erase_bits_e5(20);
    emit_seam_scanwalk_to_big4_621(129, &cuts_walkscans_e19::BP_OUT_LANES_626, &eb, out);
}

pub fn emit_seam_scanwalk_to_big4_621(
    n: usize,
    out_lanes: &[u16],
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let w = walk_iface_621();
    let lay = layout_canonical_621(n);
    assert_eq!(out_lanes.len(), WALK_E_621);
    let riders = lay.pass.len() - 1;

    let (r_src, split): (Vec<u16>, Vec<u16>) = if n == 127 {
        (w.v_lanes.clone(), w.r_lanes[..WALK_R_LIM_621].to_vec())
    } else {
        (w.r_lanes[..WALK_R_LIM_621].to_vec(), w.v_lanes.clone())
    };
    assert_eq!(r_src.len(), n);
    let n_erase = split.len() - riders;
    assert_eq!(n_erase, erase_bits.len());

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
    emit_lane_permutation_621(&src, &dst, out);
}

/// Seam `F18_621 -> W2_621` (`r_w = 129, e = 20` scan exit -> `H = 0` walk entry).
pub fn emit_seam_f18_to_w2_621(out: &mut Vec<Row>) {
    let eb = entry_bits(&walkpair_k5::W2_ENTRY_HMR_E19_626);
    emit_seam_scan_to_walk_621(129, 20, &eb, out);
}

/// Seam `Fp17_621 -> W4_621` (`r_w = 127, e = 18` scan exit -> `H = 0` walk entry).
pub fn emit_seam_fp17_to_w4_621(out: &mut Vec<Row>) {
    let eb = entry_bits(&walkpair_k5::W4_ENTRY_HMR_E19_626);
    emit_seam_scan_to_walk_621(127, 18, &eb, out);
}

pub fn emit_seam_scan_to_walk_621(r_w: usize, e: usize, erase_bits: &[u16], out: &mut Vec<Row>) {
    let x = scan_exit_621(r_w, e);
    let w = walk_iface_621();
    assert_eq!(erase_bits.len(), WALK_E_621);

    for (j, &b) in erase_bits.iter().enumerate() {
        out.push([12, x.y_full[w.p_lanes.len() + j], b, NONE]);
    }

    let assembled: Vec<u16> = x.p_lo.iter().chain(x.out.iter()).copied().collect();
    let mut src: Vec<u16> = Vec::new();
    let mut dst: Vec<u16> = Vec::new();
    if r_w == 129 {
        src.extend_from_slice(&x.r_full);
        dst.extend_from_slice(&w.r_lanes[..WALK_R_LIM_621]);
        src.extend_from_slice(&assembled);
        dst.extend_from_slice(&w.v_lanes);
    } else {
        src.extend_from_slice(&assembled);
        dst.extend_from_slice(&w.r_lanes[..WALK_R_LIM_621]);
        src.extend_from_slice(&x.r_full);
        dst.extend_from_slice(&w.v_lanes);
    }
    src.extend_from_slice(&x.y_full[..w.p_lanes.len()]);
    dst.extend_from_slice(&w.p_lanes);
    src.push(x.sig);
    dst.push(w.sig_lane);
    emit_lane_permutation_621(&src, &dst, out);
}

/// Seam `Mid_621 -> W3_621`: entry-Hmr only on `y_base + 237..256` (`493..512`, `max_q = 511 <= 620`).
pub fn emit_seam_mid_to_w3_621(y_base: u16, out: &mut Vec<Row>) {
    let eb = entry_bits(&walkpair_k5::W3_ENTRY_HMR_E19_626);
    assert_eq!(eb.len(), WALK_E_621);
    for (j, &b) in eb.iter().enumerate() {
        out.push([12, y_base + 237 + j as u16, b, NONE]);
    }
}

pub fn assert_seam_legal_621(name: &str, piece: PieceId, rows: &[Row]) {
    let cs = cuts::piece_stats(rows);
    if let Some(mq) = cs.max_q {
        assert!(mq <= Q621_BIG4_SIGMA, "{name}: max_q={mq} > {}", Q621_BIG4_SIGMA);
    }
    assert!(cs.hmr > 0, "{name}: this seam must Hmr-erase top bits");
    cuts::assert_no_cl0_clobber(piece, rows, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
}

/// Exact conditional negation mod `p_secp256k1` strictly `< 621` (`max_q <= 620`).
pub fn emit_cneg_mod_p_621(
    sigma: u16,
    y: &[u16],
    clean: &[u16],
    dirty: &[u16],
    out: &mut Vec<Row>,
) {
    assert!((sigma as usize) < TARGET_WIDTH_621);
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 35);
    assert!(dirty.len() >= 128);
    let en = clean[0];
    let c33 = &clean[1..34];
    let tmp = clean[34];
    let cm1: u64 = (1u64 << 32) + 976;
    let mut sink = |r| out.push(r);
    let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_621);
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
// Production Big-4 `Q = 621` (`C = n - 1`, 4,096/4,096 certified)
// ===========================================================================

fn emit_mul_canonical_621(
    name: &'static str,
    piece: PieceId,
    n: usize,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_621(n);
    let (b, _sc) = div_p0b_628::mul_621::emit_mul_621_n(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 621Q mul core");
    assert!((core_max_q as usize) < TARGET_WIDTH_621, "{name}: max_q={core_max_q} >= 621");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let n_bits = (2 * n + 1) as u16;
    assert!(bit0 + n_bits <= 65_032, "{name}: bit_hi={} > 65032", bit0 + n_bits);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_621,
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

fn emit_div_canonical_621(
    name: &'static str,
    piece: PieceId,
    n: usize,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_621(n);
    let (b, _sc) = div_p0b_628::div_621::emit_div_621_n(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 621Q div core");
    assert!((core_max_q as usize) < TARGET_WIDTH_621, "{name}: max_q={core_max_q} >= 621");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let n_bits = (n + 12) as u16;
    assert!(bit0 + n_bits <= 65_032, "{name}: bit_hi={} > 65032", bit0 + n_bits);
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_621,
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

pub fn wired_i2_621() -> (Vec<Row>, Big4SliceReceipt) {
    emit_mul_canonical_621("ITEM 2 621Q (MUL n=127 C=126 pass=112)", PieceId::E1Item2, 127, BIT0_ITEM2_621)
}

pub fn wired_i4_621() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_621("ITEM 4 621Q (DIV n=129 C=128 pass=108)", PieceId::Patch(5), 129, BIT0_ITEM4_621)
}

pub fn wired_i10_621() -> (Vec<Row>, Big4SliceReceipt) {
    emit_mul_canonical_621("ITEM 10 621Q (MUL n=129 C=128 pass=108)", PieceId::E5Item10, 129, BIT0_ITEM10_621)
}

pub fn wired_i12_621() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_621("ITEM 12 621Q (DIV n=127 C=126 pass=112)", PieceId::Patch(12), 127, BIT0_ITEM12_621)
}

// ===========================================================================
// Slots: Big-4, Walks (`H = 0`), Scans (`pool = 108`)
// ===========================================================================

pub trait Big4_621Slots {
    fn emit_i2_621(&mut self) -> Vec<Row>;
    fn emit_i4_621(&mut self) -> Vec<Row>;
    fn emit_i10_621(&mut self) -> Vec<Row>;
    fn emit_i12_621(&mut self) -> Vec<Row>;
}

pub struct Prod621Big4Slots;

impl Big4_621Slots for Prod621Big4Slots {
    fn emit_i2_621(&mut self) -> Vec<Row> { wired_i2_621().0 }
    fn emit_i4_621(&mut self) -> Vec<Row> { wired_i4_621().0 }
    fn emit_i10_621(&mut self) -> Vec<Row> { wired_i10_621().0 }
    fn emit_i12_621(&mut self) -> Vec<Row> { wired_i12_621().0 }
}

/// Empty Big-4 stub used ONLY for non-Big4 censuses.
pub struct NoopBig4_621Slots;

impl Big4_621Slots for NoopBig4_621Slots {
    fn emit_i2_621(&mut self) -> Vec<Row> { Vec::new() }
    fn emit_i4_621(&mut self) -> Vec<Row> { Vec::new() }
    fn emit_i10_621(&mut self) -> Vec<Row> { Vec::new() }
    fn emit_i12_621(&mut self) -> Vec<Row> { Vec::new() }
}

pub trait Walks621Slots {
    fn emit_w1_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w2_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w3_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w4_621(&mut self, out: &mut dyn FnMut(Row));
}

pub struct Prod621WalksSlots {
    pub cfg: walkpair_k5::WalkConfig,
}

impl Prod621WalksSlots {
    pub fn default_prod() -> Self {
        Self {
            cfg: walkpair_k5::WalkConfig {
                k_fast_w1: 106,
                k_fast_w2: 106,
                k_tail_start: 125,
                ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
            },
        }
    }
}

impl Walks621Slots for Prod621WalksSlots {
    fn emit_w1_621(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_621);
        walkpair_k5::emit_w1_asym127_e19_621(&mut e, self.cfg);
    }
    fn emit_w2_621(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_621);
        walkpair_k5::emit_w2_asym127_e19_621_from_erased(&mut e, self.cfg);
    }
    fn emit_w3_621(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_621);
        walkpair_k5::emit_w3_asym127_e19_621_from_erased(&mut e, self.cfg);
    }
    fn emit_w4_621(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_621);
        walkpair_k5::emit_w4_asym127_e19_621_from_erased(&mut e, self.cfg);
    }
}

pub trait Scans621Slots {
    fn emit_scan_b_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e1_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_f18_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_i_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_bp_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e5_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_fp17_621(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_ip_621(&mut self, out: &mut dyn FnMut(Row));
}

pub struct Prod621ScansSlots {
    pub f18_v: usize,
    pub f18_m: usize,
    pub f18_b: usize,
    pub f18_t: usize,
    pub e5_v: usize,
    pub e5_m: usize,
    pub e5_b: usize,
    pub e5_t: usize,
    pub e1_b: usize,
    pub e1_t: usize,
    pub bp_v: usize,
    pub bp_b: usize,
    pub bp_t: usize,
    pub bp_bm: usize,
    pub si_v: usize,
    pub si_b: usize,
    pub si_t: usize,
}

impl Prod621ScansSlots {
    /// Certified zero-drift `HW >= 128` ULP `Q = 621` production scan configuration (`max_q <= 620`, `< 4.000B` FINAL).
    pub fn default_prod() -> Self {
        Self {
            f18_v: 58, f18_m: 64, f18_b: 44, f18_t: 33,
            e5_v: 62, e5_m: 64, e5_b: 44, e5_t: 34,
            e1_b: 41, e1_t: 33,
            bp_v: 59, bp_b: 44, bp_t: 33, bp_bm: 6,
            si_v: 59, si_b: 44, si_t: 34,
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

impl Scans621Slots for Prod621ScansSlots {
    fn emit_scan_b_621(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_b_621_xh_4z1068(out);
    }
    fn emit_e1_621(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(127, 18, 0, || {
            bigscan_e1_fp17_626::emit_e1_scan_d_621_ex(out, true, 41, 55, 12, self.e1_b, self.e1_t, 0, 0, 0, 0);
        });
    }
    fn emit_f18_621(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(129, 20, 4, || {
            bigscan_f18_626::emit_f18_621_ex(out, 40, self.f18_v, 13, self.f18_m, self.f18_b, self.f18_t, 0, 0, 0, 0);
        });
    }
    fn emit_scan_i_621(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_i_621_xh(out, 42, self.si_v, self.si_b, self.si_t, 6);
    }
    fn emit_scan_bp_621(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_bp_621_xh(out, 40, self.bp_v, self.bp_b, self.bp_t, self.bp_bm, 2);
    }
    fn emit_e5_621(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(129, 20, 0, || {
            bigscan_e5_626::emit_e5_scan_dp_621_cfg(out, 41, self.e5_v, self.e5_m, self.e5_b, self.e5_t, 0, 0, 0, 0);
        });
    }
    fn emit_fp17_621(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(127, 18, 0, || {
            bigscan_e1_fp17_626::emit_fp17_621_ex(out, true, 41, 55, 12, self.e1_b, self.e1_t, 0, 0, 0, 0);
        });
    }
    fn emit_scan_ip_621(&mut self, out: &mut dyn FnMut(Row)) {
        scan_ip_linear::emit_ip_linear_621(out);
    }
}

// ===========================================================================
// Streaming Pipeline & 3-Sim Verification (`Q = 621`, `max_q <= 620`)
// ===========================================================================

pub fn stream_circuit_621_pp<W: Walks621Slots, S: Scans621Slots, B: Big4_621Slots, F: FnMut(&[Row])>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    cfg: StreamPostConfig,
    pp: Q623PostCfg,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    assert_eq!(cfg.max_width, TARGET_WIDTH_621, "stream_circuit_621 requires max_width==621");

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    post_pass::set_pp_ops_flags(true, true, true, !pp.peep_expand, true, !pp.join_merge, false);

    let lay127 = layout_canonical_621(127);
    let mut dirty128_for_cneg: Vec<u16> = Vec::with_capacity(128);
    dirty128_for_cneg.extend_from_slice(&lay127.r);
    dirty128_for_cneg.push(lay127.pass[0]); // q509, disjoint from y(253..509), clean(127..253), sigma(620)

    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(TARGET_WIDTH_621);
            sp.push_slice(&rows);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: TARGET_WIDTH_621 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(TARGET_WIDTH_621);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: TARGET_WIDTH_621 });
        }};
    }

    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    push_stream!("seg01_Walk1_621", |emit: &mut dyn FnMut(Row)| walks.emit_w1_621(emit));
    push_stream!("seg02_ScanB_621", |emit: &mut dyn FnMut(Row)| scans.emit_scan_b_621(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_b_to_i2_621(&mut g);
        push_vec!("seg03_Seam_B_to_I2_621", g);
    }
    {
        let i2 = big4.emit_i2_621();
        push_vec!("seg04_ITEM2_621", i2);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_621(Q621_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128_for_cneg, &mut cneg);
        push_vec!("seg05_CNEG_I2_621", cneg);
    }
    push_stream!("seg06_E1ScanD_621", |emit: &mut dyn FnMut(Row)| scans.emit_e1_621(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_e1_to_i4_621(&mut g);
        push_vec!("seg07_Seam_E1_to_I4_621", g);
    }
    {
        let i4 = big4.emit_i4_621();
        push_vec!("seg08_ITEM4_621", i4);
    }
    push_stream!("seg09_F18_621", |emit: &mut dyn FnMut(Row)| scans.emit_f18_621(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_f18_to_w2_621(&mut g);
        push_vec!("seg10_Seam_F18_to_W2_621", g);
    }
    push_stream!("seg11_Walk2_621", |emit: &mut dyn FnMut(Row)| walks.emit_w2_621(emit));
    push_stream!("seg12_ScanI_621", |emit: &mut dyn FnMut(Row)| scans.emit_scan_i_621(emit));
    push_stream!("seg13_Mid_u1_to_zdiff_621", |emit: &mut dyn FnMut(Row)| emit_mid_u1_to_zdiff_625(emit));
    {
        let mut g = Vec::with_capacity(32);
        emit_seam_mid_to_w3_621(256, &mut g);
        push_vec!("seg14_Seam_Mid_to_W3_621", g);
    }
    push_stream!("seg15_Walk3_621", |emit: &mut dyn FnMut(Row)| walks.emit_w3_621(emit));
    push_stream!("seg16_ScanBp_621", |emit: &mut dyn FnMut(Row)| scans.emit_scan_bp_621(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_bp_to_i10_621(&mut g);
        push_vec!("seg17_Seam_Bp_to_I10_621", g);
    }
    {
        let i10 = big4.emit_i10_621();
        push_vec!("seg18_ITEM10_621", i10);
    }
    push_stream!("seg19_E5ScanDp_621", |emit: &mut dyn FnMut(Row)| scans.emit_e5_621(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_e5_to_i12_621(&mut g);
        push_vec!("seg20_Seam_E5_to_I12_621", g);
    }
    {
        let i12 = big4.emit_i12_621();
        push_vec!("seg21_ITEM12_621", i12);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q621_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_621(Q621_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128_for_cneg, &mut cneg);
        cneg.push([6, Q621_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12_621", cneg);
    }
    push_stream!("seg23_Fp17_621", |emit: &mut dyn FnMut(Row)| scans.emit_fp17_621(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_fp17_to_w4_621(&mut g);
        push_vec!("seg24_Seam_Fp17_to_W4_621", g);
    }
    push_stream!("seg25_Walk4_621", |emit: &mut dyn FnMut(Row)| walks.emit_w4_621(emit));
    push_stream!("seg26_ScanIp_621", |emit: &mut dyn FnMut(Row)| scans.emit_scan_ip_621(emit));
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15_621", p15);
    }

    let post = sp.finish();
    let saved_no_join = crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.load(Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(saved_no_join, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < TARGET_WIDTH_621 as u16, "stream_circuit_621: max_q={} >= 621", post.max_q);
    StreamCircuitReport { pieces, post, use_r2_spare: false, use_r3_spare: false }
}

pub fn build_621_streaming_pp<W: Walks621Slots, S: Scans621Slots, B: Big4_621Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    pp: Q623PostCfg,
    write_ops: bool,
    enforce_cap: bool,
) -> (StreamCircuitReport, algebra::Stats, u64, u64) {
    use std::sync::{atomic::Ordering, mpsc};
    let t0 = std::time::Instant::now();
    let threads: usize = std::thread::available_parallelism().map(|n| n.get().clamp(4, 8)).unwrap_or(4);
    post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);
    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_621,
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
            .name("q621-prod-alg".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_621, |rows: &[Row]| {
                    if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
                });
                while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .name("q621-prod-rowa".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_621, |rows: &[Row]| {
                    if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_tail_fold = std::thread::Builder::new()
            .name("q621-prod-tailfold".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (tail_stats, wc_stats, fold_stats) = {
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q622_ops_first(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            tx_ops.send(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536))).expect("tx_ops");
                        }
                    });
                    let (t_st, w_st) = {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_621,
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
            .name("q621-prod-writer".into())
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

        let report = stream_circuit_621_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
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
    post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);

    let tail_len = post_pass::tail_rows().len() as u64;
    let final_total = fold_stats.out_ops + tail_len;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    eprintln!(
        "\n=== BUILD_621_STREAMING COMPLETE ({:.2}s, threads={}, preset={}) ===",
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
        "  FINAL 621Q: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total, tail_len, static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        621u128 * (static_t as u128),
        fold_stats.out_hmr, fold_stats.max_q + 1, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth
    );
    eprintln!(
        "[M] Q621_BUILD_SUMMARY pp={} FINAL={} T={} hmr={} max_q={} max_bit={} depth={} QxT={}",
        pp.name, final_total, static_t, fold_stats.out_hmr, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth,
        621u128 * (static_t as u128)
    );
    assert!(fold_stats.max_q <= 620, "build_621: expected max_q<=620 (621Q), got {}", fold_stats.max_q);
    assert!(fold_stats.max_bit <= 65534, "build_621: max_bit={} > 65534", fold_stats.max_bit);
    assert_eq!(fold_stats.depth, 0, "build_621: final depth={} != 0", fold_stats.depth);
    if enforce_cap {
        assert!(final_total <= HARD_OP_CAP_621, "build_621: final_total={} > {}!", final_total, HARD_OP_CAP_621);
    }
    (report, alg_stats, final_total, static_t)
}

/// Production entrypoint for `Q = 621` (`max_q <= 620`, Pure-NCT) streaming circuit builder.
pub fn build_621_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats, u64, u64) {
    std::thread::Builder::new()
        .name("q621-prod-main".into())
        .stack_size(32 << 20)
        .spawn(|| {
            let mut walks = Prod621WalksSlots::default_prod();
            let mut scans = Prod621ScansSlots::default_prod();
            let mut big4 = Prod621Big4Slots;
            build_621_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
        })
        .expect("spawn q621-prod-main")
        .join()
        .expect("q621-prod-main panicked")
}

/// Full 28-segment `Q = 621` (`max_q <= 620`) live 3-Simulator verification
/// (`SIM A` `b768=all-1s`, `SIM B` `b768=0`, `SIM C` `b768=0xaaaa`).
pub fn verify_whole_circuit_621_3sim_pp<W: Walks621Slots, S: Scans621Slots, B: Big4_621Slots>(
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

    let mut xof_pts = xof_seeded(b"q621-whole-circuit-3sim-live-v1");
    let pts = Arc::new(generate_test_points(&mut xof_pts, 64, 4));
    assert!(pts.targets.len() >= 64);

    let tail_rows = Arc::new(post_pass::tail_rows());
    post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_621,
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
            .name(format!("sim621-{}", std::str::from_utf8(tag).unwrap_or("x")))
            .stack_size(16 << 20)
            .spawn(move || {
                let mut h = Shake256::default();
                h.update(tag);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(TARGET_WIDTH_621, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
                let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
                let mut initialized = false;
                let mut b768_injected = false;
                let mut sim_cond_depth = 0usize;
                let mut sim_rows_seen = 0usize;
                let mut snap_q = vec![0u64; TARGET_WIDTH_621];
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
                SimOut { qubits: sim.qubits, bits: sim.bits, phase: sim.phase, reg_q, snap_q, snap_ph, b768_injected }
            })
            .expect("spawn sim621 thread")
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);
    let (tx_sa, rx_sa) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sb, rx_sb) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sc, rx_sc) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);

    let h_sim_a = spawn_sim(b"q621-3sim-a", None, rx_sa, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_b = spawn_sim(b"q621-3sim-b", Some(0u64), rx_sb, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_c = spawn_sim(b"q621-3sim-c", Some(0xaaaa_aaaa_aaaa_aaaa_u64), rx_sc, Arc::clone(&pts), Arc::clone(&tail_rows));

    let mut b65532_touched = 0usize;
    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_621, |rows: &[Row]| {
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
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_621, |rows: &[Row]| {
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
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q622_ops_first(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            let full = std::mem::replace(&mut op_buf, Vec::with_capacity(65_536));
                            send_all(full);
                        }
                    });
                    let (t_st, w_st) = {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_621,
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

        let report = stream_circuit_621_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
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
    post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);

    let sim_a = h_sim_a.join().expect("h_sim_a");
    let sim_b = h_sim_b.join().expect("h_sim_b");
    let sim_c = h_sim_c.join().expect("h_sim_c");
    assert!(sim_a.b768_injected && sim_b.b768_injected && sim_c.b768_injected, "never observed Patch(0) open PushCondition(b768)!");
    let reg_q = &sim_a.reg_q;
    let tail = &*tail_rows;

    let mut is_out_q = [false; TARGET_WIDTH_621];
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
    let anc_err_a: usize = (0..TARGET_WIDTH_621).filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0).count();
    let dirty_a_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_62550: u64 = sim_a.bits[62_550] | sim_a.bits[62_551];
    let dirty_a_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_65500: u64 = sim_a.bits[65_500] | sim_a.bits[65_501];
    let dirty_a_65532: u64 = sim_a.bits[65_532];
    let dirty_a_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_a.bits[b]);

    let mut leak_b_q = 0u64;
    for q in 0..TARGET_WIDTH_621 { leak_b_q |= sim_b.qubits[q] ^ sim_b.snap_q[q]; }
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
    let anc_err_c: usize = (0..TARGET_WIDTH_621).filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0).count();
    let mut leak_c_dis_q = 0u64;
    for q in 0..TARGET_WIDTH_621 { leak_c_dis_q |= (sim_c.qubits[q] ^ sim_c.snap_q[q]) & dis_c; }
    let leak_c_dis_ph = (sim_c.phase ^ sim_c.snap_ph) & dis_c;
    let dirty_c_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_62550: u64 = sim_c.bits[62_550] | sim_c.bits[62_551];
    let dirty_c_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_65500: u64 = sim_c.bits[65_500] | sim_c.bits[65_501];
    let dirty_c_65532: u64 = sim_c.bits[65_532];
    let dirty_c_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_c.bits[b]);

    let final_total = fold_stats.out_ops + tail.len() as u64;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    eprintln!("\n=== [M] Q=621 WHOLE-CIRCUIT 3-SIM LIVE VERIFICATION ({:.1}s, preset={}) ===", t0.elapsed().as_secs_f64(), pp.name);
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) -> tail={} -> wc={} (meas={} elig={}) -> FINAL={} (+{} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={} | b65532_up={}",
        report.post.raw_ops, report.post.post_ops, alg_stats.out_rows, row_a_stats.out_rows,
        row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1,
        final_total, tail.len(), static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        621u128 * (static_t as u128),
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

    assert!(fold_stats.max_q <= 620, "max_q={} > 620 (621Q)!", fold_stats.max_q);
    assert!(final_total <= HARD_OP_CAP_621, "FINAL ops {} > 4,000,000,000!", final_total);
    assert!(fold_stats.max_bit <= 65534, "max_bit={} > 65534!", fold_stats.max_bit);
    assert_eq!(fold_stats.depth, 0, "final depth != 0!");
    assert_eq!(b65532_touched, 0, "reserved bit 65532 touched upstream of RowAChainSink!");
    assert!(pm_a.count_ones() >= 60, "Sim A PASS too low: {}/64", pm_a.count_ones());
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
    assert!(pm_c.count_ones() >= 28, "Sim C enabled PASS too low: {}/32", pm_c.count_ones());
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
    eprintln!("WHOLE_CIRCUIT_621_3SIM_PASS");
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

    fn run_perm(rows: &[Row], start: &[u64]) -> (Vec<u64>, u64) {
        let mut x = xof("q621-seam-sim");
        let mut sim = Simulator::new(TARGET_WIDTH_621, 65_535, &mut x);
        let mut exec = crate::sim::SimExecState::new();
        sim.qubits.copy_from_slice(start);
        let ops: Vec<_> = rows.iter().copied().map(row_to_op).collect();
        sim.apply_chunk(&mut exec, ops.iter());
        (sim.qubits, sim.phase)
    }

    fn random_start(tag: &str) -> Vec<u64> {
        let mut x = xof(tag);
        let mut out = vec![0u64; TARGET_WIDTH_621];
        let mut buf = [0u8; 8];
        for slot in &mut out {
            x.read(&mut buf);
            *slot = u64::from_le_bytes(buf);
        }
        out
    }

    #[test]
    fn layouts_621_are_exact_bijections() {
        for &n in &[127usize, 129] {
            let l = layout_canonical_621(n);
            let mut all: Vec<u16> = Vec::new();
            all.extend_from_slice(&l.r);
            all.extend_from_slice(&l.clean);
            all.extend_from_slice(&l.y);
            all.extend_from_slice(&l.pass);
            all.sort_unstable();
            assert!(all.iter().copied().eq(0..TARGET_WIDTH_621 as u16));
            assert_eq!(l.clean.len(), n - 1);
            assert_eq!(l.pass.len(), 622 - 2 * n - 256);
            eprintln!(
                "[M] LAYOUT_621 n={n} r={} clean={} y={} pass={} sigma={}",
                l.r.len(), l.clean.len(), l.y.len(), l.pass.len(), l.pass.last().unwrap()
            );
        }
    }

    #[test]
    fn scan_exits_621_are_exact_bijections() {
        for &(r_w, e, n_lo) in &SCAN_GEOM_621 {
            let x = scan_exit_621(r_w, e);
            assert_eq!(x.p_lo.len(), n_lo);
            let mut all: Vec<u16> = Vec::new();
            all.extend_from_slice(&x.r_full);
            all.extend_from_slice(&x.out);
            all.extend_from_slice(&x.pool);
            all.extend_from_slice(&x.y_full);
            all.extend_from_slice(&x.p_lo);
            all.push(x.sig);
            all.sort_unstable();
            assert!(all.iter().copied().eq(0..TARGET_WIDTH_621 as u16));
            eprintln!(
                "[M] SCANEXIT_621 r_w={r_w} e={e} n_lo={n_lo} lower={} y={}..{}",
                r_w + e + SCAN_POOL_621, x.y_full[0], x.y_full[0] + 256
            );
        }
    }

    #[test]
    fn scan_to_big4_widths_match_621() {
        for &(r_w, e, n, e_next) in &[(127usize, 18usize, 129usize, 20usize), (129, 20, 127, 18)] {
            let x = scan_exit_621(r_w, e);
            assert_eq!(x.p_lo.len() + x.out.len(), n);
            let lay = layout_canonical_621(n);
            let riders = lay.pass.len() - 1;
            let erased = r_w - riders;
            assert_eq!(erased, e_next);
            assert_eq!(x.pool.len() + erased, lay.clean.len());
            eprintln!(
                "[M] SEAM_WIDTH_621 scan(r_w={r_w},e={e}) -> item(n={n}): r {}+{}={n} | riders {riders} + erased {erased} = {r_w} | clean {}+{erased}={}",
                x.p_lo.len(), x.out.len(), x.pool.len(), lay.clean.len()
            );
        }
    }

    #[test]
    fn seams_scan_to_big4_621_cert_and_poison() {
        let cases: [(&str, usize, usize, usize, Vec<u16>, PieceId); 2] = [
            ("E1->I4", 127, 18, 129, bigscan_f18_626::m6_erase_bits_f18(20), PieceId::Patch(5)),
            ("E5->I12", 129, 20, 127, bigscan_e1_fp17_626::m6_erase_bits_e1(true, 18), PieceId::Patch(12)),
        ];
        for (name, r_w, e, n, eb, piece) in cases {
            let mut rows: Vec<Row> = Vec::new();
            emit_seam_scan_to_big4_621(r_w, e, n, &eb, &mut rows);
            assert_seam_legal_621(name, piece, &rows);

            let x = scan_exit_621(r_w, e);
            let lay = layout_canonical_621(n);
            let r_src = assembled_r_621(&x, n);
            let riders = lay.pass.len() - 1;

            let mut start = random_start(&format!("seam-621-{name}"));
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
            eprintln!("[M] SEAM_621 {name}: rows={} routed={}/{} clean={} live=0 max_q<=620 poison={}",
                rows.len(), pairs.len(), pairs.len(), lay.clean.len(), pbad);
        }
    }

    #[test]
    fn seams_walk_facing_621_cert_and_poison() {
        enum Kind { ToBig4(usize, &'static [u16]), ToWalk(usize, usize) }
        let cases: [(&str, Kind, Vec<u16>, PieceId); 4] = [
            ("ScanB->I2", Kind::ToBig4(127, &cuts_walkscans_e19::B_OUT_LANES_626),
             bigscan_e1_fp17_626::m6_erase_bits_e1(false, 18), PieceId::E1Item2),
            ("ScanBp->I10", Kind::ToBig4(129, &cuts_walkscans_e19::BP_OUT_LANES_626),
             bigscan_e5_626::m6_erase_bits_e5(20), PieceId::E5Item10),
            ("F18->W2", Kind::ToWalk(129, 20),
             entry_bits(&walkpair_k5::W2_ENTRY_HMR_E19_626), PieceId::Patch(6)),
            ("Fp17->W4", Kind::ToWalk(127, 18),
             entry_bits(&walkpair_k5::W4_ENTRY_HMR_E19_626), PieceId::Patch(14)),
        ];
        let w = walk_iface_621();
        for (name, kind, eb, piece) in cases {
            let mut rows: Vec<Row> = Vec::new();
            let mut start = random_start(&format!("seam-621-w-{name}"));
            let mut pairs: Vec<(u16, u16)> = Vec::new();
            let clean_dst: Vec<u16>;
            match kind {
                Kind::ToBig4(n, out_lanes) => {
                    emit_seam_scanwalk_to_big4_621(n, out_lanes, &eb, &mut rows);
                    let lay = layout_canonical_621(n);
                    let riders = lay.pass.len() - 1;
                    let (r_src, split) = if n == 127 {
                        (w.v_lanes.clone(), w.r_lanes[..WALK_R_LIM_621].to_vec())
                    } else {
                        (w.r_lanes[..WALK_R_LIM_621].to_vec(), w.v_lanes.clone())
                    };
                    // Clean pool at walk-scan exit is `r[129..237]` (`108` wires, disjoint from `out_lanes = 237..256`).
                    for &q in &w.r_lanes[WALK_R_LIM_621..237] { start[q as usize] = 0; }
                    pairs.extend(r_src.iter().copied().zip(lay.r.iter().copied()));
                    let ysrc: Vec<u16> = w.p_lanes.iter().chain(out_lanes.iter()).copied().collect();
                    pairs.extend(ysrc.iter().copied().zip(lay.y.iter().copied()));
                    pairs.extend(split[..riders].iter().copied().zip(lay.pass[..riders].iter().copied()));
                    pairs.push((w.sig_lane, *lay.pass.last().unwrap()));
                    clean_dst = lay.clean.clone();
                }
                Kind::ToWalk(r_w, e) => {
                    emit_seam_scan_to_walk_621(r_w, e, &eb, &mut rows);
                    let x = scan_exit_621(r_w, e);
                    for &q in &x.pool { start[q as usize] = 0; }
                    let assembled: Vec<u16> = x.p_lo.iter().chain(x.out.iter()).copied().collect();
                    let (to_r, to_v) = if r_w == 129 { (x.r_full.clone(), assembled) } else { (assembled, x.r_full.clone()) };
                    pairs.extend(to_r.iter().copied().zip(w.r_lanes[..WALK_R_LIM_621].iter().copied()));
                    pairs.extend(to_v.iter().copied().zip(w.v_lanes.iter().copied()));
                    pairs.extend(x.y_full[..w.p_lanes.len()].iter().copied().zip(w.p_lanes.iter().copied()));
                    pairs.push((x.sig, w.sig_lane));
                    clean_dst = w.r_lanes[WALK_R_LIM_621..].to_vec();
                }
            }
            assert_seam_legal_621(name, piece, &rows);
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
            eprintln!("[M] SEAM_621 {name}: rows={} routed={}/{} erased={} clean_dst={} live=0 max_q<=620 poison={}",
                rows.len(), pairs.len(), pairs.len(), eb.len(), clean_dst.len(), pbad);
        }
    }

    #[test]
    fn seam_mid_to_w3_621_is_hmr_only() {
        let mut rows: Vec<Row> = Vec::new();
        emit_seam_mid_to_w3_621(256, &mut rows);
        assert_eq!(rows.len(), WALK_E_621);
        assert!(rows.iter().all(|r| r[0] == 12));
        let start = random_start("seam-621-mid");
        let (end, _) = run_perm(&rows, &start);
        let live = (0..WALK_E_621).filter(|&j| end[(256 + 237 + j as u16) as usize] != 0).count();
        assert_eq!(live, 0);
        eprintln!("[M] SEAM_621 Mid->W3: rows={} all-Hmr erased={WALK_E_621} live=0", rows.len());
    }

    #[test]
    fn cneg_mod_p_621_cert() {
        use alloy_primitives::U256;
        let p = U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();
        let lay127 = layout_canonical_621(127);
        let mut dirty128: Vec<u16> = Vec::with_capacity(128);
        dirty128.extend_from_slice(&lay127.r);
        dirty128.push(lay127.pass[0]);
        let mut rows = Vec::new();
        emit_cneg_mod_p_621(Q621_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128, &mut rows);
        let cs = cuts::piece_stats(&rows);
        assert!(cs.max_q.unwrap() <= 620, "cneg max_q={} > 620", cs.max_q.unwrap());

        let mut start = random_start("cneg-621");
        for &q in &lay127.clean { start[q as usize] = 0; }
        let mut ys = Vec::with_capacity(64);
        let mut xr = xof("cneg-621-vals");
        let mut buf = [0u8; 32];
        for s in 0..64 {
            xr.read(&mut buf);
            let mut v = U256::from_le_bytes(buf);
            if s == 0 { v = U256::ZERO; }
            else if v >= p { v -= p; }
            ys.push(v);
        }
        for (i, &q) in lay127.y.iter().enumerate() {
            let mut m = 0u64;
            for s in 0..64 { if ys[s].bit(i) { m |= 1u64 << s; } }
            start[q as usize] = m;
        }
        let (end, ph) = run_perm(&rows, &start);
        assert_eq!(ph, 0, "cneg phase err");
        for &q in &lay127.clean { assert_eq!(end[q as usize], 0, "cneg dirty clean q={q}"); }
        for &q in &dirty128 { assert_eq!(end[q as usize], start[q as usize], "cneg dirty q={q}"); }
        for s in 0..64 {
            let sig = ((start[Q621_BIG4_SIGMA as usize] >> s) & 1) != 0;
            let exp = if sig && !ys[s].is_zero() { p - ys[s] } else { ys[s] };
            let mut got = U256::ZERO;
            for (i, &q) in lay127.y.iter().enumerate() {
                if ((end[q as usize] >> s) & 1) != 0 { got.set_bit(i, true); }
            }
            assert_eq!(got, exp, "cneg mismatch shot {s}");
        }
        eprintln!("[M] CNEG_621: ops={} ccx={} max_q={} 64/64 PASS", cs.ops, cs.ccx, cs.max_q.unwrap());
    }

    /// Certify `Prod621WalksSlots::default_prod().cfg` (`k_fast_w1=99, k_fast_w2=99, k_tail_start=126`)
    /// end-to-end `W2_full_core_621 o W1_walk_621 == I` on 1,024 real ECDSA shots (`max_q <= 620`).
    #[test]
    #[ignore]
    fn cert_walk_621_prod_cfg_1024() {
        use crate::sim::SimExecState;
        use alloy_primitives::U256;
        use quantum_ecc::eval_stream::generate_test_points;

        let cfg = Prod621WalksSlots::default_prod().cfg;
        let p_body = walkpair_k5::asym127_level_params_621(5);
        let p = U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap();
        let sub_mod = |a: U256, b: U256| if a >= b { a - b } else { a + (p - b) };

        let w1_rows = {
            let mut e = walkpair_k5::Emit::buffered(TARGET_WIDTH_621);
            e.x(p_body.v_lanes[0]);
            walkpair_k5::emit_w1_asym127_walk_621(&mut e, cfg);
            e.into_rows()
        };
        let w2_rows = {
            let mut e = walkpair_k5::Emit::buffered(TARGET_WIDTH_621);
            walkpair_k5::emit_w2_asym127_full_core_621(&mut e, cfg);
            e.x(p_body.v_lanes[0]);
            e.into_rows()
        };
        let cs1 = cuts::piece_stats(&w1_rows);
        let cs2 = cuts::piece_stats(&w2_rows);
        eprintln!(
            "[M] WALK_621_PROD_CFG W1: max_q={} ops={} ccx={} hmr={} | W2: max_q={} ops={} ccx={} hmr={}",
            cs1.max_q.unwrap(), cs1.ops, cs1.ccx, cs1.hmr,
            cs2.max_q.unwrap(), cs2.ops, cs2.ccx, cs2.hmr
        );
        assert!(cs1.max_q.unwrap() <= 620 && cs2.max_q.unwrap() <= 620);

        let mut xp = xof("walk-621-prod-cfg-1024");
        let mut tot_val = 0usize;
        let mut tot_ph = 0usize;
        let mut tot_cb = 0usize;
        let mut buf = Vec::with_capacity(65_536);
        for batch in 0..16usize {
            let pts = generate_test_points(&mut xp, 64, 4);
            let mut xs = xof(&format!("walk-621-prod-sim-{batch}"));
            let mut sim = Simulator::new(TARGET_WIDTH_621, 65_535, &mut xs);
            let mut exec = SimExecState::new();
            for s in 0..64 {
                let dx = sub_mod(pts.targets[s].0, pts.offsets[s].0);
                let dy = sub_mod(pts.targets[s].1, pts.offsets[s].1);
                let m = 1u64 << s;
                for b in 0..256 { if dx.bit(b) { sim.qubits[b] |= m; } }
                for b in 0..237 { if dy.bit(b) { sim.qubits[256 + b] |= m; } }
            }
            let snap0 = sim.qubits.clone();
            for rows in [&w1_rows, &w2_rows] {
                for ch in rows.chunks(65_536) {
                    buf.clear();
                    for &r in ch { buf.push(row_to_op(r)); }
                    sim.apply_chunk(&mut exec, buf.iter());
                }
            }
            tot_val += (0..TARGET_WIDTH_621).filter(|&q| sim.qubits[q] != snap0[q]).count();
            tot_ph += sim.phase.count_ones() as usize;
            tot_cb += sim.bits.iter().filter(|&&b| b != 0).count();
        }
        assert_eq!((tot_val, tot_ph, tot_cb), (0, 0, 0), "WALK_621_PROD_CFG 1024-shot failed!");
        eprintln!("[M] WALK_621_PROD_CFG_1024_PASS val_diff=0 ph_err=0 cbit_leak=0 w1_ops={} w2_ops={}", cs1.ops, cs2.ops);
    }

    /// 24-segment post-pass census (all non-Big4 `Q = 621` segments through full `StreamPostPass -> Algebra -> RowA -> Tail -> WholeCleanup -> Almond`).
    #[test]
    #[ignore]
    fn census_q621_24seg_no_big4() {
        std::thread::Builder::new()
            .name("q621-24seg-census".into())
            .stack_size(32 << 20)
            .spawn(|| {
                let mut walks = Prod621WalksSlots::default_prod();
                let mut scans = Prod621ScansSlots::default_prod();
                let mut big4 = NoopBig4_621Slots;
                let (_rep, _alg, final_ops, t_cnt) =
                    build_621_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, false, false);
                eprintln!("[M] Q621_24SEG_NO_BIG4_CENSUS FINAL_24SEG={} T_24SEG={}", final_ops, t_cnt);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// Gate 2: Full 28-segment `Q = 621` (`max_q <= 620`, Pure-NCT) whole-circuit 3-Sim live verification.
    #[test]
    #[ignore]
    fn verify_whole_circuit_621_3sim_pure_nct() {
        std::thread::Builder::new()
            .name("q621-3sim-main".into())
            .stack_size(32 << 20)
            .spawn(|| {
                let mut walks = Prod621WalksSlots::default_prod();
                let mut scans = Prod621ScansSlots::default_prod();
                let mut big4 = Prod621Big4Slots;
                verify_whole_circuit_621_3sim_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT);
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
