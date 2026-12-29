//! Route-D2 Asym-(127, 129) `Q = 622` (`max_q <= 621`) seam layer and integration.
//!
//! Parameters:
//! - **Big-Scan `e` tuple** `(e_E1, e_F18, e_E5, e_Fp17) = (18, 20, 20, 18)`.
//! - **Big-4 `C = n`, `n` per item:** `I2`/`I12` at `n = 127`, `I4`/`I10` at `n = 129`.
//!   r's bit 128 therefore lives at `r[128]` inside the `n = 129` items; it is not rehomed.
//! - **Big-Scan exit layout**:
//!   `r_full = 0..r_w`, `out/erase = r_w..r_w+e`, `pool = r_w+e..lower` (109),
//!   `y_full = lower..lower+256`, `p_lo = lower+256..621`, `sig = 621`,
//!   with `lower = r_w + e + 109` — 254 for E1/Fp17 (`r_w=127, e=18, n_lo=111`),
//!   258 for F18/E5 (`r_w=129, e=20, n_lo=107`).
//!
//! Width identities, both exactly 622 (`max_q = 621`):
//! ```text
//!   Big-4 n=127 (I2/I12):  r(127) + clean(127) + y(256) + pass(112) = 622
//!   Big-4 n=129 (I4/I10):  r(129) + clean(129) + y(256) + pass(108) = 622
//!   Scan  r_w=127/e=18:    127 + 18 + 109 + 256 + 111 + 1(sig)      = 622
//!   Scan  r_w=129/e=20:    129 + 20 + 109 + 256 + 107 + 1(sig)      = 622
//!   Walk  (Route-D2):      r(256) + p(237) + v(127) + sig(1) + h(1) = 622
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
    Big4SliceReceipt, MappedCoreLayout, WireMode, BIT0_ITEM10, BIT0_ITEM12, BIT0_ITEM2, BIT0_ITEM4,
};
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::{
    bigscan_e1_fp17_626, bigscan_e5_626, bigscan_f18_626, cuts_walkscans_e19, div_p0b_628,
    scan_ip_linear, walkpair_k5,
};
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_622: usize = 622;
pub const HARD_OP_CAP_622: u64 = 4_000_000_000;
/// Passenger `sigma` lane, shared by every Big-4 item and every Big-Scan at this width.
pub const Q622_BIG4_SIGMA: u16 = 621;
/// Fixed dirty-passenger pool width in the M6b Big-Scan layout.
pub const SCAN_POOL_622: usize = 109;

/// `(r_w, e, n_lo)` per Big-Scan, in segment order `E1, F18, E5, Fp17`.
pub const SCAN_GEOM_622: [(usize, usize, usize); 4] =
    [(127, 18, 111), (129, 20, 107), (129, 20, 107), (127, 18, 111)];

/// Big-4 numerator/denominator width `n` per item, in order `I2, I4, I10, I12`.
pub const BIG4_N_622: [usize; 4] = [127, 129, 129, 127];

// ===========================================================================
// Layouts
// ===========================================================================

/// Canonical `Q = 622` Big-4 layout at `C = n` for `n in {127, 129}`:
/// `r = 0..n`, `clean = n..2n`, `y = 2n..2n+256`, `pass = 2n+256..622` (last lane = `sigma`).
pub fn layout_canonical_622(n: usize) -> MappedCoreLayout {
    assert!(n == 127 || n == 129, "Route-D2 Big-4 n must be 127 or 129, got {n}");
    let nn = n as u16;
    let r: Vec<u16> = (0..nn).collect();
    let clean: Vec<u16> = (nn..2 * nn).collect();
    let y: Vec<u16> = (2 * nn..2 * nn + 256).collect();
    let pass: Vec<u16> = (2 * nn + 256..TARGET_WIDTH_622 as u16).collect();
    assert_eq!(pass.len(), TARGET_WIDTH_622 - 2 * n - 256);
    assert_eq!(*pass.last().unwrap(), Q622_BIG4_SIGMA);
    assert_eq!(r.len() + clean.len() + y.len() + pass.len(), TARGET_WIDTH_622);
    MappedCoreLayout { width: TARGET_WIDTH_622, r, y, clean, pass }
}

/// One Big-Scan's exit layout in Asym-(127, 129) lane order.
#[derive(Debug, Clone)]
pub struct ScanExit622 {
    /// The scan's own `r_full` operand (the *other* quantity: `|v|` for E1/Fp17, `r` for F18/E5).
    pub r_full: Vec<u16>,
    /// `e` output/erase lanes carrying the high bits of the reconstructed quantity.
    pub out: Vec<u16>,
    /// 109 CLEAN ancilla lanes (`anc_dirty=0` over exactly this block).
    pub pool: Vec<u16>,
    pub y_full: Vec<u16>,
    /// `n_lo` low bits of the reconstructed quantity.
    pub p_lo: Vec<u16>,
    pub sig: u16,
}

/// Build the M6b Big-Scan exit layout for `(r_w, e)`; `lower = r_w + e + 109`.
pub fn scan_exit_622(r_w: usize, e: usize) -> ScanExit622 {
    let lower = r_w + e + SCAN_POOL_622;
    let n_lo = Q622_BIG4_SIGMA as usize - (lower + 256);
    let l = lower as u16;
    let x = ScanExit622 {
        r_full: (0..r_w as u16).collect(),
        out: (r_w as u16..(r_w + e) as u16).collect(),
        pool: ((r_w + e) as u16..l).collect(),
        y_full: (l..l + 256).collect(),
        p_lo: (l + 256..Q622_BIG4_SIGMA).collect(),
        sig: Q622_BIG4_SIGMA,
    };
    assert_eq!(x.pool.len(), SCAN_POOL_622);
    assert_eq!(x.p_lo.len(), n_lo);
    assert_eq!(
        x.r_full.len() + x.out.len() + x.pool.len() + x.y_full.len() + x.p_lo.len() + 1,
        TARGET_WIDTH_622
    );
    x
}

// ===========================================================================
// Permutation primitive
// ===========================================================================

/// Width-622 lane permutation by CX triples, strictly `max_q <= 621`.
///
/// `src[i] -> dst[i]`. Lanes named in neither list keep whatever they hold; callers rely on
/// those being interchangeable clean `|0>`, exactly as the `Q = 623` seams do.
pub fn emit_lane_permutation_622(src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    let mut loc = [0u16; TARGET_WIDTH_622];
    let mut who = [0u16; TARGET_WIDTH_622];
    for q in 0..TARGET_WIDTH_622 {
        loc[q] = q as u16;
        who[q] = q as u16;
    }
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!(
            (s as usize) < TARGET_WIDTH_622 && (d as usize) < TARGET_WIDTH_622,
            "lane out of range at 622: {s} -> {d}"
        );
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
// Seams: Big-Scan -> Big-4 (no walk dependency)
// ===========================================================================

/// The reconstructed quantity's wire order as the next Big-4 item wants it in `r`:
/// `p_lo` (low `n_lo` bits) followed by `out` (high `e` bits), so `n_lo + e == n`.
fn assembled_r_622(x: &ScanExit622, n: usize) -> Vec<u16> {
    let mut v = Vec::with_capacity(n);
    v.extend_from_slice(&x.p_lo);
    v.extend_from_slice(&x.out);
    assert_eq!(v.len(), n, "assembled r is {} wires, item wants n={n}", v.len());
    v
}

/// Seam `E1ScanD_622 -> I4_622` (`e = 18` scan exit -> `n = 129` item): the reconstructed
/// NUMERATOR `r` (`n_lo = 111` low + `e = 18` high = 129 bits) lands in `I4.r`, `y` moves to the
/// `n = 129` `y` window, the 109 dirty passengers land in `pass`, `sigma` is fixed.
pub fn emit_seam_e1_to_i4_622(out: &mut Vec<Row>) {
    let eb = super::bigscan_f18_626::m6_erase_bits_f18(20);
    emit_seam_scan_to_big4_622(127, 18, 129, &eb, out);
}

/// Seam `E5ScanDp_622 -> I12_622` (`e = 20` scan exit -> `n = 127` item): the reconstructed
/// DENOMINATOR `|v|` (`n_lo = 107` low + `e = 20` high = 127 bits) lands in `I12.r`.
pub fn emit_seam_e5_to_i12_622(out: &mut Vec<Row>) {
    let eb = super::bigscan_e1_fp17_626::m6_erase_bits_e1(true, 18);
    emit_seam_scan_to_big4_622(129, 20, 127, &eb, out);
}

/// Shared body for the two Big-Scan -> Big-4 seams, mirroring the `Q = 623` seams exactly.
///
/// `r_full` holds the *other* quantity, still live. Its low `pass_data` bits ride on as the
/// item's dirty passengers; its top bits are Hmr-erased into `erase_bits` and so join the
/// clean block. The count erased is forced by the lane budget and comes out equal to the `e`
/// of the Big-Scan that runs *after* this item -- which is the self-consistency check on the
/// whole `(18, 20, 20, 18)` tuple:
/// ```text
///   E1(r_w=127,e=18) -> I4(n=129):  pass 108 => 107 riders, erase 127-107 = 20 = e_F18
///   E5(r_w=129,e=20) -> I12(n=127): pass 112 => 111 riders, erase 129-111 = 18 = e_Fp17
/// ```
pub fn emit_seam_scan_to_big4_622(
    r_w: usize,
    e: usize,
    n: usize,
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let x = scan_exit_622(r_w, e);
    let lay = layout_canonical_622(n);
    let r_src = assembled_r_622(&x, n);

    let p_data = lay.pass.len() - 1;
    assert!(p_data <= r_w, "pass wants {p_data} riders but r_full is only {r_w} wires");
    let n_erase = r_w - p_data;
    assert_eq!(
        n_erase,
        erase_bits.len(),
        "seam must erase {n_erase} wires of r_full but was given {} erase bits",
        erase_bits.len()
    );

    // 1. Hmr-erase r_full's top `n_erase` bits into the next Big-Scan's classical lanes.
    for (j, &b) in erase_bits.iter().enumerate() {
        out.push([12, x.r_full[p_data + j], b, NONE]);
    }

    // 2. Permute to the item's entry layout.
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
    emit_lane_permutation_622(&src, &dst, out);
}

// ===========================================================================
// Seams: walk-facing
// ===========================================================================

/// Route-D2 walk interface at `Q = 622`.
/// The width identity it satisfies is `r(256) + p(237) + v(127) + sig(1) + h(1) = 622`.
#[derive(Debug, Clone)]
pub struct WalkIface622 {
    pub r_lanes: Vec<u16>,
    pub p_lanes: Vec<u16>,
    pub v_lanes: Vec<u16>,
    pub sig_lane: u16,
    pub h_lane: u16,
}

/// Route-D2 Asym-(127, 129) `Q = 622` walk interface, derived by the same three steps as
/// `asym127_level_params_622(1)`: take `route_params(128)`, drop `V[127] = 501`,
/// and relocate `V[125]` from 622 to 501.
///
/// Yields `r 0..256` (`r_lim = 129`, `r[129..256] == 0` at W1 exit), `p 256..493` (237),
/// `v` 127 lanes with `V[125] = 501`, `sig = 502`, `h = 499` — contiguous `0..=621`, top 621.
pub fn walk_iface_622() -> WalkIface622 {
    let base = super::walkpair_k5::sym128_k127_params_624(); // == route_params(128)
    let mut v = base.v_lanes.clone();
    assert_eq!(v.len(), 128, "route_params(128) must give 128 v lanes");
    let dropped = v.pop().unwrap();
    assert_eq!(dropped, 501, "expected V[127] = 501 to be the dropped lane, got {dropped}");
    v[125] = 501; // Helfertuusch
    let w = WalkIface622 {
        r_lanes: (0..256u16).collect(),
        p_lanes: (256..493u16).collect(),
        v_lanes: v,
        sig_lane: 502,
        h_lane: 499,
    };
    w.assert_fits_622();
    w
}

/// `r_lim` at the 1h seam level: R is one wire wider than Sym.
pub const WALK_R_LIM_622: usize = 129;
/// Walk-bit-scan output window inside the walk's `r` region (e19 lineage).
pub const WALK_E_622: usize = 19;

impl WalkIface622 {
    /// Check a candidate walk interface against the `Q = 622` budget before any seam uses it.
    pub fn assert_fits_622(&self) {
        assert_eq!(self.r_lanes.len(), 256, "walk r must be 256");
        assert_eq!(self.p_lanes.len(), 237, "walk p must be 237 at Q=622");
        assert_eq!(self.v_lanes.len(), 127, "Asym-(127,129) walk v must be 127");
        let mut all: Vec<u16> = Vec::with_capacity(TARGET_WIDTH_622);
        all.extend_from_slice(&self.r_lanes);
        all.extend_from_slice(&self.p_lanes);
        all.extend_from_slice(&self.v_lanes);
        all.push(self.sig_lane);
        all.push(self.h_lane);
        all.sort_unstable();
        assert!(
            all.iter().copied().eq(0..TARGET_WIDTH_622 as u16),
            "walk interface must be an exact bijection on 0..622"
        );
    }
}

/// Bit component of a `(qubit, bit)` entry-Hmr table; the qubits are re-derived per width.
fn entry_bits(tbl: &[(u16, u16)]) -> Vec<u16> {
    tbl.iter().map(|&(_, b)| b).collect()
}

/// Seam `ScanB_622 -> I2_622` (walk exit -> `n = 127` item). Erases `r[111..129]` (18 = `e_E1`)
/// into E1's classical lanes, then routes `v -> r`, `p ++ B_out -> y`, `r[0..111] ++ sig -> pass`.
/// The item's 127 clean lanes are `r[111..237]` (|0> after the erase / already 0 at W1 exit) plus `h`.
pub fn emit_seam_b_to_i2_622(out: &mut Vec<Row>) {
    let eb = super::bigscan_e1_fp17_626::m6_erase_bits_e1(false, 18);
    emit_seam_scanwalk_to_big4_622(127, &super::cuts_walkscans_e19::B_OUT_LANES_626, &eb, out);
}

/// Seam `ScanB'_622 -> I10_622` (walk exit -> `n = 129` item). Erases `v[107..127]`
/// (20 = `e_E5`) into E5's classical lanes, then routes `r[0..129] -> r`, `p ++ Bp_out -> y`,
/// `v[0..107] ++ sig -> pass`.
pub fn emit_seam_bp_to_i10_622(out: &mut Vec<Row>) {
    let eb = super::bigscan_e5_626::m6_erase_bits_e5(20);
    emit_seam_scanwalk_to_big4_622(129, &super::cuts_walkscans_e19::BP_OUT_LANES_626, &eb, out);
}

/// Shared body for the two walk-bit-scan -> Big-4 seams.
///
/// `n = 127`: the DENOMINATOR `v` becomes the item's `r`, and the walk's `r_final` splits into the
/// scan output window (-> `y`) and the item's passengers, with its remainder erased.
/// `n = 129`: the NUMERATOR `r_final` becomes the item's `r` whole, and `v` splits instead.
pub fn emit_seam_scanwalk_to_big4_622(
    n: usize,
    out_lanes: &[u16],
    erase_bits: &[u16],
    out: &mut Vec<Row>,
) {
    let w = walk_iface_622();
    let lay = layout_canonical_622(n);
    assert_eq!(out_lanes.len(), WALK_E_622);
    let riders = lay.pass.len() - 1;

    // Which register donates the item's `r`, and which one splits into riders + erased.
    let (r_src, split): (Vec<u16>, Vec<u16>) = if n == 127 {
        (w.v_lanes.clone(), w.r_lanes[..WALK_R_LIM_622].to_vec())
    } else {
        (w.r_lanes[..WALK_R_LIM_622].to_vec(), w.v_lanes.clone())
    };
    assert_eq!(r_src.len(), n, "donor register is {} wires, item wants n={n}", r_src.len());
    let n_erase = split.len() - riders;
    assert_eq!(
        n_erase,
        erase_bits.len(),
        "seam must erase {n_erase} wires but was given {} erase bits",
        erase_bits.len()
    );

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
    emit_lane_permutation_622(&src, &dst, out);
}

/// Seam `F18_622 -> W2_622` (`r_w = 129, e = 20` scan exit -> walk entry).
pub fn emit_seam_f18_to_w2_622(out: &mut Vec<Row>) {
    let eb = entry_bits(&super::walkpair_k5::W2_ENTRY_HMR_E19_626);
    emit_seam_scan_to_walk_622(129, 20, &eb, out);
}

/// Seam `Fp17_622 -> W4_622` (`r_w = 127, e = 18` scan exit -> walk entry).
pub fn emit_seam_fp17_to_w4_622(out: &mut Vec<Row>) {
    let eb = entry_bits(&super::walkpair_k5::W4_ENTRY_HMR_E19_626);
    emit_seam_scan_to_walk_622(127, 18, &eb, out);
}

/// Shared body for the two Big-Scan -> walk-entry seams. The scan's 256-bit `y` must become the
/// walk's 237-lane `p`, so its top `e_walk = 19` lanes are Hmr-erased; the reconstructed quantity
/// becomes `v` (`r_w = 129` case, 107+20) or `r` (`r_w = 127` case, 111+18), and `r_full` the other.
pub fn emit_seam_scan_to_walk_622(r_w: usize, e: usize, erase_bits: &[u16], out: &mut Vec<Row>) {
    let x = scan_exit_622(r_w, e);
    let w = walk_iface_622();
    assert_eq!(erase_bits.len(), WALK_E_622);

    // y[237..256] -> classical; y[0..237] becomes p.
    for (j, &b) in erase_bits.iter().enumerate() {
        out.push([12, x.y_full[w.p_lanes.len() + j], b, NONE]);
    }

    let assembled: Vec<u16> = x.p_lo.iter().chain(x.out.iter()).copied().collect();
    let mut src: Vec<u16> = Vec::new();
    let mut dst: Vec<u16> = Vec::new();
    if r_w == 129 {
        // r_full holds the 129-bit numerator; the assembled 127 bits are the denominator.
        src.extend_from_slice(&x.r_full);
        dst.extend_from_slice(&w.r_lanes[..WALK_R_LIM_622]);
        src.extend_from_slice(&assembled);
        dst.extend_from_slice(&w.v_lanes);
    } else {
        // r_full holds the 127-bit denominator; the assembled 129 bits are the numerator.
        src.extend_from_slice(&assembled);
        dst.extend_from_slice(&w.r_lanes[..WALK_R_LIM_622]);
        src.extend_from_slice(&x.r_full);
        dst.extend_from_slice(&w.v_lanes);
    }
    src.extend_from_slice(&x.y_full[..w.p_lanes.len()]);
    dst.extend_from_slice(&w.p_lanes);
    src.push(x.sig);
    dst.push(w.sig_lane);
    emit_lane_permutation_622(&src, &dst, out);
}

/// Seam `Mid_622 -> W3_622`: entry-Hmr only, no permutation (as at `Q = 623`/`624`). The 19 lanes
/// erased are the top of the preceding `y`/`lam` window, whose base the caller supplies because
/// ScanI's `Q = 622` exit layout is not pinned yet.
pub fn emit_seam_mid_to_w3_622(y_base: u16, out: &mut Vec<Row>) {
    let eb = entry_bits(&super::walkpair_k5::W3_ENTRY_HMR_E19_626);
    assert_eq!(eb.len(), WALK_E_622);
    for (j, &b) in eb.iter().enumerate() {
        out.push([12, y_base + 237 + j as u16, b, NONE]);
    }
}

// ===========================================================================
// Certification
// ===========================================================================

/// Assert a seam's rows are a width-legal, CL0-clean permutation layer.
pub fn assert_seam_legal_622(name: &str, piece: PieceId, rows: &[Row]) {
    let cs = cuts::piece_stats(rows);
    if let Some(mq) = cs.max_q {
        assert!(mq <= Q622_BIG4_SIGMA, "{name}: max_q={mq} > {}", Q622_BIG4_SIGMA);
    }
    assert!(cs.hmr > 0, "{name}: this seam must Hmr-erase r_full's top bits");
    cuts::assert_no_cl0_clobber(piece, rows, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
}

// ===========================================================================
// Route-D2 `Q = 622` Big-4, CNEG, Walks, Scans, Streaming Builder & 3-Sim
// ===========================================================================

fn emit_mul_canonical_622(
    name: &'static str,
    piece: PieceId,
    n: usize,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_622(n);
    let (b, _sc) = div_p0b_628::mul_622::emit_mul_622_n(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 622Q mul core");
    assert!((core_max_q as usize) < TARGET_WIDTH_622, "{name}: max_q={core_max_q} >= 622");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let n_bits = (2 * n + 2) as u16;
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_622,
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

fn emit_div_canonical_622(
    name: &'static str,
    piece: PieceId,
    n: usize,
    bit0: u16,
) -> (Vec<Row>, Big4SliceReceipt) {
    let lay = layout_canonical_622(n);
    let (b, _sc) = div_p0b_628::div_622::emit_div_622_n(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0);
    let core = b.rows;
    let cs = cuts::piece_stats(&core);
    let core_max_q = cs.max_q.expect("non-empty 622Q div core");
    assert!((core_max_q as usize) < TARGET_WIDTH_622, "{name}: max_q={core_max_q} >= 622");
    cuts::assert_no_cl0_clobber(piece, &core, cuts::PROTECTED_CL0_CROSS_SCAN_RANGE);
    let n_bits = (n + 4) as u16;
    let rec = Big4SliceReceipt {
        name,
        piece,
        target_width: TARGET_WIDTH_622,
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

pub fn wired_i2_622() -> (Vec<Row>, Big4SliceReceipt) {
    emit_mul_canonical_622("ITEM 2 622Q (MUL n=127 C=127 pass=112)", PieceId::E1Item2, 127, BIT0_ITEM2)
}

pub fn wired_i4_622() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_622("ITEM 4 622Q (DIV n=129 C=129 pass=108)", PieceId::Patch(5), 129, BIT0_ITEM4)
}

pub fn wired_i10_622() -> (Vec<Row>, Big4SliceReceipt) {
    emit_mul_canonical_622("ITEM 10 622Q (MUL n=129 C=129 pass=108)", PieceId::E5Item10, 129, BIT0_ITEM10)
}

pub fn wired_i12_622() -> (Vec<Row>, Big4SliceReceipt) {
    emit_div_canonical_622("ITEM 12 622Q (DIV n=127 C=127 pass=112)", PieceId::Patch(12), 127, BIT0_ITEM12)
}

/// Exact clean-room conditional negation mod `p_secp256k1` strictly `< 622` (`max_q <= 621`).
pub fn emit_cneg_mod_p_622(
    sigma: u16,
    y: &[u16],
    clean: &[u16],
    dirty: &[u16],
    out: &mut Vec<Row>,
) {
    assert!((sigma as usize) < TARGET_WIDTH_622);
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 35);
    assert!(dirty.len() >= 128);
    let en = clean[0];
    let c33 = &clean[1..34];
    let tmp = clean[34];
    let cm1: u64 = (1u64 << 32) + 976;
    let mut sink = |r| out.push(r);
    let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_622);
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

pub trait Big4_622Slots {
    fn emit_i2_622(&mut self) -> Vec<Row>;
    fn emit_i4_622(&mut self) -> Vec<Row>;
    fn emit_i10_622(&mut self) -> Vec<Row>;
    fn emit_i12_622(&mut self) -> Vec<Row>;
}

pub struct Prod622Big4Slots;

impl Big4_622Slots for Prod622Big4Slots {
    fn emit_i2_622(&mut self) -> Vec<Row> { wired_i2_622().0 }
    fn emit_i4_622(&mut self) -> Vec<Row> { wired_i4_622().0 }
    fn emit_i10_622(&mut self) -> Vec<Row> { wired_i10_622().0 }
    fn emit_i12_622(&mut self) -> Vec<Row> { wired_i12_622().0 }
}

pub trait Walks622Slots {
    fn emit_w1_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w2_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w3_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_w4_622(&mut self, out: &mut dyn FnMut(Row));
}

pub struct Prod622WalksSlots {
    pub cfg: walkpair_k5::WalkConfig,
}

impl Prod622WalksSlots {
    pub fn default_prod() -> Self {
        Self {
            cfg: walkpair_k5::WalkConfig {
                k_fast_w1: 99,
                k_fast_w2: 99,
                k_tail_start: 126,
                ..walkpair_k5::WalkConfig::n256_q626_c20_k123()
            },
        }
    }
}

impl Walks622Slots for Prod622WalksSlots {
    fn emit_w1_622(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_622);
        walkpair_k5::emit_w1_asym127_e19_622(&mut e, self.cfg);
    }
    fn emit_w2_622(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_622);
        walkpair_k5::emit_w2_asym127_e19_622_from_erased(&mut e, self.cfg);
    }
    fn emit_w3_622(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_622);
        walkpair_k5::emit_w3_asym127_e19_622_from_erased(&mut e, self.cfg);
    }
    fn emit_w4_622(&mut self, out: &mut dyn FnMut(Row)) {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_622);
        walkpair_k5::emit_w4_asym127_e19_622_from_erased(&mut e, self.cfg);
    }
}

pub trait Scans622Slots {
    fn emit_scan_b_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e1_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_f18_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_i_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_bp_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e5_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_fp17_622(&mut self, out: &mut dyn FnMut(Row));
    fn emit_scan_ip_622(&mut self, out: &mut dyn FnMut(Row));
}

/// Pure-NCT ops-first Route-D2 `Q = 622` (`max_q <= 621`) scans:
/// `ScanB L=704 y31/a45`, `E1/Fp17 rw=127 e=18 y41/v56`, `F18 rw=129 e=20 y41/v58/t32/ctr4`,
/// `ScanI y38/v58`, `ScanBp y39/v61`, `E5 rw=129 e=20 y41/v63`, `ScanIp linear`.
pub struct Prod622ScansSlots {
    pub sb_l: usize,
}

impl Prod622ScansSlots {
    pub fn default_prod() -> Self {
        let sb_l = std::env::var("M5_SB_L")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(768usize);
        Self { sb_l }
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

impl Scans622Slots for Prod622ScansSlots {
    fn emit_scan_b_622(&mut self, out: &mut dyn FnMut(Row)) {
        if self.sb_l == 768 {
            cuts_walkscans_e19::emit_b_622_xh_4z1068(out);
        } else {
            cuts_walkscans_e19::emit_b_622_asym127_ex(out, self.sb_l, 32, 41, 46, false, false);
        }
    }
    fn emit_e1_622(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(127, 18, 0, || {
            bigscan_e1_fp17_626::emit_e1_scan_d_623_ex(out, true, 41, 56, 12, 43, 34, 0, 0, 0, 0);
        });
    }
    fn emit_f18_622(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(129, 20, 4, || {
            bigscan_f18_626::emit_f18_623_ex(out, 40, 59, 13, 32, 43, 33, 0, 0, 0, 0);
        });
    }
    fn emit_scan_i_622(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_i_622_xh(out, 42, 60, 44, 34, 6);
    }
    fn emit_scan_bp_622(&mut self, out: &mut dyn FnMut(Row)) {
        cuts_walkscans_e19::emit_bp_622_xh(out, 40, 60, 44, 34, 5, 2);
    }
    fn emit_e5_622(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(129, 20, 0, || {
            bigscan_e5_626::emit_e5_scan_dp_623_ex(out, 41, 32, 43, 34, 0, 0, 0, 0);
        });
    }
    fn emit_fp17_622(&mut self, out: &mut dyn FnMut(Row)) {
        with_m6b_overrides(127, 18, 0, || {
            bigscan_e1_fp17_626::emit_fp17_623_ex(out, true, 41, 56, 12, 43, 34, 0, 0, 0, 0);
        });
    }
    fn emit_scan_ip_622(&mut self, out: &mut dyn FnMut(Row)) {
        scan_ip_linear::emit_ip_linear_622(out);
    }
}

/// Stream the complete 29-segment Route-D2 `Q = 622` (`max_q <= 621`) circuit through `StreamPostPass(width=622)`.
pub fn stream_circuit_622_pp<W: Walks622Slots, S: Scans622Slots, B: Big4_622Slots, F: FnMut(&[Row])>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    cfg: StreamPostConfig,
    pp: Q623PostCfg,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    assert_eq!(cfg.max_width, TARGET_WIDTH_622, "stream_circuit_622 requires max_width==622");

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    post_pass::set_pp_ops_flags(true, true, true, !pp.peep_expand, true, !pp.join_merge, false);

    let lay127 = layout_canonical_622(127);
    let mut dirty128_for_cneg: Vec<u16> = Vec::with_capacity(128);
    dirty128_for_cneg.extend_from_slice(&lay127.r);
    dirty128_for_cneg.push(lay127.pass[0]); // q510, disjoint from y(254..510), clean(127..254), sigma(621)

    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(TARGET_WIDTH_622);
            sp.push_slice(&rows);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: TARGET_WIDTH_622 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(TARGET_WIDTH_622);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: TARGET_WIDTH_622 });
        }};
    }

    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    push_stream!("seg01_Walk1_622", |emit: &mut dyn FnMut(Row)| walks.emit_w1_622(emit));
    push_stream!("seg02_ScanB_622", |emit: &mut dyn FnMut(Row)| scans.emit_scan_b_622(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_b_to_i2_622(&mut g);
        push_vec!("seg03_Seam_B_to_I2_622", g);
    }
    {
        let i2 = big4.emit_i2_622();
        push_vec!("seg04_ITEM2_622", i2);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_622(Q622_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128_for_cneg, &mut cneg);
        push_vec!("seg05_CNEG_I2_622", cneg);
    }
    push_stream!("seg06_E1ScanD_622", |emit: &mut dyn FnMut(Row)| scans.emit_e1_622(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_e1_to_i4_622(&mut g);
        push_vec!("seg07_Seam_E1_to_I4_622", g);
    }
    {
        let i4 = big4.emit_i4_622();
        push_vec!("seg08_ITEM4_622", i4);
    }
    push_stream!("seg09_F18_622", |emit: &mut dyn FnMut(Row)| scans.emit_f18_622(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_f18_to_w2_622(&mut g);
        push_vec!("seg10_Seam_F18_to_W2_622", g);
    }
    push_stream!("seg11_Walk2_622", |emit: &mut dyn FnMut(Row)| walks.emit_w2_622(emit));
    push_stream!("seg12_ScanI_622", |emit: &mut dyn FnMut(Row)| scans.emit_scan_i_622(emit));
    push_stream!("seg13_Mid_u1_to_zdiff_622", |emit: &mut dyn FnMut(Row)| emit_mid_u1_to_zdiff_625(emit));
    {
        let mut g = Vec::with_capacity(32);
        emit_seam_mid_to_w3_622(256, &mut g);
        push_vec!("seg14_Seam_Mid_to_W3_622", g);
    }
    push_stream!("seg15_Walk3_622", |emit: &mut dyn FnMut(Row)| walks.emit_w3_622(emit));
    push_stream!("seg16_ScanBp_622", |emit: &mut dyn FnMut(Row)| scans.emit_scan_bp_622(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_bp_to_i10_622(&mut g);
        push_vec!("seg17_Seam_Bp_to_I10_622", g);
    }
    {
        let i10 = big4.emit_i10_622();
        push_vec!("seg18_ITEM10_622", i10);
    }
    push_stream!("seg19_E5ScanDp_622", |emit: &mut dyn FnMut(Row)| scans.emit_e5_622(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_e5_to_i12_622(&mut g);
        push_vec!("seg20_Seam_E5_to_I12_622", g);
    }
    {
        let i12 = big4.emit_i12_622();
        push_vec!("seg21_ITEM12_622", i12);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q622_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_622(Q622_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128_for_cneg, &mut cneg);
        cneg.push([6, Q622_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12_622", cneg);
    }
    push_stream!("seg23_Fp17_622", |emit: &mut dyn FnMut(Row)| scans.emit_fp17_622(emit));
    {
        let mut g = Vec::with_capacity(1600);
        emit_seam_fp17_to_w4_622(&mut g);
        push_vec!("seg24_Seam_Fp17_to_W4_622", g);
    }
    push_stream!("seg25_Walk4_622", |emit: &mut dyn FnMut(Row)| walks.emit_w4_622(emit));
    push_stream!("seg26_ScanIp_622", |emit: &mut dyn FnMut(Row)| scans.emit_scan_ip_622(emit));
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15_622", p15);
    }

    let post = sp.finish();
    let saved_no_join = crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.load(Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(saved_no_join, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);

    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < TARGET_WIDTH_622 as u16, "stream_circuit_622: post max_q={} >= 622", post.max_q);
    assert!(post.max_bit <= 65534, "stream_circuit_622: post max_bit={} > 65534", post.max_bit);
    StreamCircuitReport { post, pieces, use_r2_spare: false, use_r3_spare: false }
}

/// Streaming `Q = 622` (`max_q == 621`) builder / count-only census (`write_ops = false`).
pub fn build_622_streaming_pp<W: Walks622Slots, S: Scans622Slots, B: Big4_622Slots>(
    walks: &mut W,
    scans: &mut S,
    big4: &mut B,
    pp: Q623PostCfg,
    write_ops: bool,
    enforce_cap: bool,
) -> (StreamCircuitReport, algebra::Stats, u64, u64) {
    use std::sync::{atomic::Ordering, mpsc};
    let t0 = std::time::Instant::now();
    let threads: usize = 4;
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);
    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_622,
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
            .name("q622-prod-alg".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_622, |rows: &[Row]| {
                    if !rows.is_empty() { tx_rowa.send(rows.to_vec()).expect("tx_rowa"); }
                });
                while let Ok(chunk) = rx_alg.recv() { alg.push_slice(&chunk); }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .name("q622-prod-rowa".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_622, |rows: &[Row]| {
                    if !rows.is_empty() { tx_tail.send(rows.to_vec()).expect("tx_tail"); }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_tail_fold = std::thread::Builder::new()
            .name("q622-prod-tailfold".into())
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
                            TARGET_WIDTH_622,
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
            .name("q622-prod-writer".into())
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

        let report = stream_circuit_622_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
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
        "\n=== BUILD_622_STREAMING COMPLETE ({:.2}s, threads={}, preset={}) ===",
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
        "  FINAL 622Q: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total, tail_len, static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        622u128 * (static_t as u128),
        fold_stats.out_hmr, fold_stats.max_q + 1, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth
    );
    eprintln!(
        "[M] Q622_BUILD_SUMMARY pp={} FINAL={} T={} hmr={} max_q={} max_bit={} depth={} QxT={}",
        pp.name, final_total, static_t, fold_stats.out_hmr, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth,
        622u128 * (static_t as u128)
    );
    assert_eq!(fold_stats.max_q, 621, "build_622: expected exact max_q==621 (622Q), got {}", fold_stats.max_q);
    assert!(fold_stats.max_bit <= 65534, "build_622: max_bit={} > 65534", fold_stats.max_bit);
    assert_eq!(fold_stats.depth, 0, "build_622: final depth={} != 0", fold_stats.depth);
    if enforce_cap {
        assert!(final_total <= HARD_OP_CAP_622, "build_622: final_total={} > {}!", final_total, HARD_OP_CAP_622);
    }
    (report, alg_stats, final_total, static_t)
}

/// Production entrypoint for `Q = 622` (`max_q == 621`, Pure-NCT) streaming circuit builder.
pub fn build_622_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats, u64, u64) {
    std::thread::Builder::new()
        .name("q622-prod-main".into())
        .stack_size(32 << 20)
        .spawn(|| {
            let mut walks = Prod622WalksSlots::default_prod();
            let mut scans = Prod622ScansSlots::default_prod();
            let mut big4 = Prod622Big4Slots;
            build_622_streaming_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT, true, true)
        })
        .expect("spawn q622-prod-main")
        .join()
        .expect("q622-prod-main panicked")
}

/// Full 29-segment Route-D2 `Q = 622` (`max_q == 621`) live 3-Simulator verification
/// (`SIM A` `b768=all-1s`, `SIM B` `b768=0`, `SIM C` `b768=0xaaaa`).
pub fn verify_whole_circuit_622_3sim_pp<W: Walks622Slots, S: Scans622Slots, B: Big4_622Slots>(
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
    let threads: usize = 4;

    let mut xof_pts = xof_seeded(b"q622-whole-circuit-3sim-live-v1");
    let pts = Arc::new(generate_test_points(&mut xof_pts, 64, 4));
    assert!(pts.targets.len() >= 64);

    let tail_rows = Arc::new(post_pass::tail_rows());
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_622,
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
            .name(format!("sim622-{}", std::str::from_utf8(tag).unwrap_or("x")))
            .stack_size(16 << 20)
            .spawn(move || {
                let mut h = Shake256::default();
                h.update(tag);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(TARGET_WIDTH_622, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
                let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
                let mut initialized = false;
                let mut b768_injected = false;
                let mut sim_cond_depth = 0usize;
                let mut sim_rows_seen = 0usize;
                let mut snap_q = vec![0u64; TARGET_WIDTH_622];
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
            .expect("spawn sim622 thread")
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);
    let (tx_sa, rx_sa) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sb, rx_sb) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sc, rx_sc) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);

    let h_sim_a = spawn_sim(b"q622-3sim-a", None, rx_sa, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_b = spawn_sim(b"q622-3sim-b", Some(0u64), rx_sb, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_c = spawn_sim(b"q622-3sim-c", Some(0xaaaa_aaaa_aaaa_aaaa_u64), rx_sc, Arc::clone(&pts), Arc::clone(&tail_rows));

    let mut b65532_touched = 0usize;
    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_622, |rows: &[Row]| {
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
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_622, |rows: &[Row]| {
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
                            TARGET_WIDTH_622,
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

        let report = stream_circuit_622_pp(walks, scans, big4, cfg, pp, |chunk: &[Row]| {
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

    let mut is_out_q = [false; TARGET_WIDTH_622];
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
    let anc_err_a: usize = (0..TARGET_WIDTH_622).filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0).count();
    let dirty_a_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_62550: u64 = sim_a.bits[62_550] | sim_a.bits[62_551];
    let dirty_a_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_65500: u64 = sim_a.bits[65_500] | sim_a.bits[65_501];
    let dirty_a_65532: u64 = sim_a.bits[65_532];
    let dirty_a_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_a.bits[b]);

    let mut leak_b_q = 0u64;
    for q in 0..TARGET_WIDTH_622 { leak_b_q |= sim_b.qubits[q] ^ sim_b.snap_q[q]; }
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
    let anc_err_c: usize = (0..TARGET_WIDTH_622).filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0).count();
    let mut leak_c_dis_q = 0u64;
    for q in 0..TARGET_WIDTH_622 { leak_c_dis_q |= (sim_c.qubits[q] ^ sim_c.snap_q[q]) & dis_c; }
    let leak_c_dis_ph = (sim_c.phase ^ sim_c.snap_ph) & dis_c;
    let dirty_c_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_62550: u64 = sim_c.bits[62_550] | sim_c.bits[62_551];
    let dirty_c_walk: u64 = (62_552..=63_999).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_65500: u64 = sim_c.bits[65_500] | sim_c.bits[65_501];
    let dirty_c_65532: u64 = sim_c.bits[65_532];
    let dirty_c_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_c.bits[b]);

    let final_total = fold_stats.out_ops + tail.len() as u64;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    eprintln!("\n=== [M] Q=622 WHOLE-CIRCUIT 3-SIM LIVE VERIFICATION ({:.1}s, preset={}) ===", t0.elapsed().as_secs_f64(), pp.name);
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} (s1_clr={} s1_ln={} s3_clr={} s3_ln={}) -> tail={} -> wc={} (meas={} elig={}) -> FINAL={} (+{} tail) | T={} (ccx={} ccz={}) | Q*T={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={} | b65532_up={}",
        report.post.raw_ops, report.post.post_ops, alg_stats.out_rows, row_a_stats.out_rows,
        row_a_stats.s1_clears, row_a_stats.s1_loans, row_a_stats.s3_clears, row_a_stats.s3_loans,
        tail_stats.out_rows, wc_stats.out_rows, wc_stats.measurements, wc_stats.eligible_depth1,
        final_total, tail.len(), static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        622u128 * (static_t as u128),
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

    assert_eq!(fold_stats.max_q, 621, "max_q must be exact 621 (622Q)!");
    assert!(final_total <= HARD_OP_CAP_622, "FINAL ops {} > 4,000,000,000!", final_total);
    assert!(fold_stats.max_bit <= 65534, "max_bit={} > 65534!", fold_stats.max_bit);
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
    eprintln!("WHOLE_CIRCUIT_622_3SIM_PASS");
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

    fn xof(tag: &str) -> impl XofReader {
        let mut h = Shake256::default();
        h.update(tag.as_bytes());
        h.finalize_xof()
    }

    /// Run `rows` on 64 bitsliced shots from a random start and return the final qubit words.
    fn run_perm(rows: &[Row], start: &[u64]) -> (Vec<u64>, u64) {
        let mut x = xof("seam-622-perm");
        let mut sim = Simulator::new(TARGET_WIDTH_622, 65_536, &mut x);
        sim.qubits[..TARGET_WIDTH_622].copy_from_slice(start);
        let ops: Vec<_> = rows.iter().map(|r| row_to_op(*r)).collect();
        sim.apply_iter(ops.iter());
        (sim.qubits[..TARGET_WIDTH_622].to_vec(), sim.phase)
    }

    fn random_start(tag: &str) -> Vec<u64> {
        let mut x = xof(tag);
        let mut buf = [0u8; 8];
        (0..TARGET_WIDTH_622)
            .map(|_| {
                x.read(&mut buf);
                u64::from_le_bytes(buf)
            })
            .collect()
    }

    #[test]
    fn layouts_622_are_exact_bijections() {
        for &n in &[127usize, 129] {
            let l = layout_canonical_622(n);
            let mut all: Vec<u16> = Vec::new();
            all.extend_from_slice(&l.r);
            all.extend_from_slice(&l.clean);
            all.extend_from_slice(&l.y);
            all.extend_from_slice(&l.pass);
            all.sort_unstable();
            assert!(
                all.iter().copied().eq(0..TARGET_WIDTH_622 as u16),
                "n={n}: Big-4 layout is not a bijection on 0..622"
            );
            assert_eq!(l.pass.len(), 622 - 2 * n - 256);
            eprintln!(
                "[M] LAYOUT_622 n={n} r={} clean={} y={} pass={} sigma={}",
                l.r.len(),
                l.clean.len(),
                l.y.len(),
                l.pass.len(),
                l.pass.last().unwrap()
            );
        }
    }

    #[test]
    fn scan_exits_622_are_exact_bijections() {
        for &(r_w, e, n_lo) in &SCAN_GEOM_622 {
            let x = scan_exit_622(r_w, e);
            assert_eq!(x.p_lo.len(), n_lo);
            let mut all: Vec<u16> = Vec::new();
            all.extend_from_slice(&x.r_full);
            all.extend_from_slice(&x.out);
            all.extend_from_slice(&x.pool);
            all.extend_from_slice(&x.y_full);
            all.extend_from_slice(&x.p_lo);
            all.push(x.sig);
            all.sort_unstable();
            assert!(
                all.iter().copied().eq(0..TARGET_WIDTH_622 as u16),
                "r_w={r_w} e={e}: scan exit is not a bijection on 0..622"
            );
            eprintln!(
                "[M] SCANEXIT_622 r_w={r_w} e={e} n_lo={n_lo} lower={} y={}..{}",
                r_w + e + SCAN_POOL_622,
                x.y_full[0],
                x.y_full[0] + 256
            );
        }
    }

    /// The reconstructed quantity must be exactly as wide as the item that consumes it, and
    /// the lane budget must close: riders + erased == r_w, pool + erased == clean.
    #[test]
    fn scan_to_big4_widths_match_622() {
        // E1 (numerator r, 129 bits) -> I4 (n=129); E5 (denominator |v|, 127) -> I12 (n=127).
        for &(r_w, e, n, e_next) in &[(127usize, 18usize, 129usize, 20usize), (129, 20, 127, 18)] {
            let x = scan_exit_622(r_w, e);
            assert_eq!(x.p_lo.len() + x.out.len(), n, "r_w={r_w}: assembled r != n");
            let lay = layout_canonical_622(n);
            let riders = lay.pass.len() - 1;
            let erased = r_w - riders;
            assert_eq!(erased, e_next, "r_w={r_w}: erase count {erased} != next scan e={e_next}");
            assert_eq!(x.pool.len() + erased, lay.clean.len(), "clean block does not close");
            eprintln!(
                "[M] SEAM_WIDTH_622 scan(r_w={r_w},e={e}) -> item(n={n}): r {}+{}={n} | riders {riders} + erased {erased} = {r_w} | clean {}+{erased}={}",
                x.p_lo.len(), x.out.len(), x.pool.len(), lay.clean.len()
            );
        }
    }

    /// 64-shot functional cert: each seam routes every named source value onto its destination
    /// lane, erases exactly the top of `r_full` to |0>, stays `max_q <= 621`, leaves the phase
    /// alone, and its permutation half round-trips exactly. Poison arm must break a routed lane.
    #[test]
    fn seams_scan_to_big4_622_cert_and_poison() {
        let cases: [(&str, usize, usize, usize, Vec<u16>, PieceId); 2] = [
            ("E1->I4", 127, 18, 129,
             crate::point_add::bigscan_f18_626::m6_erase_bits_f18(20), PieceId::Patch(5)),
            ("E5->I12", 129, 20, 127,
             crate::point_add::bigscan_e1_fp17_626::m6_erase_bits_e1(true, 18), PieceId::Patch(12)),
        ];
        for (name, r_w, e, n, eb, piece) in cases {
            let mut rows: Vec<Row> = Vec::new();
            emit_seam_scan_to_big4_622(r_w, e, n, &eb, &mut rows);
            assert_seam_legal_622(name, piece, &rows);

            let x = scan_exit_622(r_w, e);
            let lay = layout_canonical_622(n);
            let r_src = assembled_r_622(&x, n);
            let riders = lay.pass.len() - 1;

            // Realistic scan-exit state: the 109-lane pool is clean |0>, everything else random.
            // Without this the ancilla check below is vacuous.
            let mut start = random_start(&format!("seam-622-{name}"));
            for &q in &x.pool {
                start[q as usize] = 0;
            }
            let (end, phase) = run_perm(&rows, &start);

            let mut pairs: Vec<(u16, u16)> = Vec::new();
            pairs.extend(r_src.iter().copied().zip(lay.r.iter().copied()));
            pairs.extend(x.y_full.iter().copied().zip(lay.y.iter().copied()));
            pairs.extend(x.r_full[..riders].iter().copied().zip(lay.pass[..riders].iter().copied()));
            pairs.push((x.sig, *lay.pass.last().unwrap()));

            let bad = pairs.iter().filter(|&&(s, d)| end[d as usize] != start[s as usize]).count();
            assert_eq!(bad, 0, "{name}: {bad} of {} lanes mis-routed", pairs.len());
            // NOT asserted zero: `Hmr` is an X-basis measurement with demolition and contributes
            // (-1)^(m.q) by construction (`sim.rs` Hmr arm). That phase is real and must be repaid
            // downstream, exactly as in the Q=623 seams. Only the permutation half is phase-free.

            // THE ancilla cert: with the pool entering clean and r_full's top Hmr-demolished to
            // |0>, the item's ENTIRE clean block must read |0> on all 64 shots. This is what
            // `C = n` means and it is the one property a wrong seam would silently break.
            let erased_lanes = &x.r_full[riders..];
            let clean_live: Vec<u16> =
                lay.clean.iter().copied().filter(|&q| end[q as usize] != 0).collect();
            assert!(
                clean_live.is_empty(),
                "{name}: {} of {} clean lanes are not |0> at the item entry: {:?}",
                clean_live.len(),
                lay.clean.len(),
                &clean_live[..clean_live.len().min(12)]
            );
            let still_live = clean_live.len();
            let pool_live = 0usize;
            eprintln!(
                "[M] SEAM_622 {name}: rows={} routed={}/{} erased={} hmr_live={} pool_live={} max_q<=621 hmr_phase={:#x}",
                rows.len(), pairs.len() - bad, pairs.len(), erased_lanes.len(), still_live, pool_live, phase
            );

            // The permutation half alone must round-trip (the Hmr prefix is by design not reversible).
            let perm_only: Vec<Row> = rows.iter().copied().filter(|r| r[0] != 12).collect();
            let (fwd, perm_phase) = run_perm(&perm_only, &start);
            assert_eq!(perm_phase, 0, "{name}: the CX permutation half must be phase-free");
            let mut back = perm_only.clone();
            back.reverse();
            let (rt, _) = run_perm(&back, &fwd);
            assert!(rt == start, "{name}: reverse(permutation) did not restore the start state");

            // POISON: dropping one CX triple must break at least one routed lane.
            let first_cx = rows.iter().position(|r| r[0] == 8).expect("seam has CX rows");
            let mut poisoned = rows.clone();
            poisoned.drain(first_cx..first_cx + 3);
            let (pe, _) = run_perm(&poisoned, &start);
            let pbad = pairs.iter().filter(|&&(s, d)| pe[d as usize] != start[s as usize]).count();
            assert!(pbad > 0, "{name}: POISON not caught -- seam cert is vacuous");
            eprintln!("[M] SEAM_622 {name}: POISON caught, {pbad} lanes broken");
        }
    }

    #[test]
    fn walk_iface_622_matches_asym127() {
        let w = walk_iface_622();
        assert_eq!(w.v_lanes.len(), 127);
        assert_eq!(w.v_lanes[125], 501, "V[125] must be 501");
        assert_eq!(w.sig_lane, 502);
        assert_eq!(w.h_lane, 499);
        assert_eq!(w.p_lanes.first().copied(), Some(256));
        assert_eq!(w.p_lanes.last().copied(), Some(492));
        eprintln!(
            "[M] WALKIFACE_622 r=256 (r_lim={WALK_R_LIM_622}) p={} v={} V[125]={} V[126]={} sig={} h={} -> contiguous 0..=621",
            w.p_lanes.len(), w.v_lanes.len(), w.v_lanes[125], w.v_lanes[126], w.sig_lane, w.h_lane
        );
    }

    /// 64-shot cert for the four permutation-bearing walk-facing seams.
    #[test]
    fn seams_walk_facing_622_cert_and_poison() {
        enum Kind { ToBig4(usize, &'static [u16]), ToWalk(usize, usize) }
        let cases: Vec<(&str, Kind, Vec<u16>, PieceId)> = vec![
            ("ScanB->I2", Kind::ToBig4(127, &crate::point_add::cuts_walkscans_e19::B_OUT_LANES_626),
             crate::point_add::bigscan_e1_fp17_626::m6_erase_bits_e1(false, 18), PieceId::E1Item2),
            ("ScanBp->I10", Kind::ToBig4(129, &crate::point_add::cuts_walkscans_e19::BP_OUT_LANES_626),
             crate::point_add::bigscan_e5_626::m6_erase_bits_e5(20), PieceId::E5Item10),
            ("F18->W2", Kind::ToWalk(129, 20),
             entry_bits(&crate::point_add::walkpair_k5::W2_ENTRY_HMR_E19_626), PieceId::Patch(5)),
            ("Fp17->W4", Kind::ToWalk(127, 18),
             entry_bits(&crate::point_add::walkpair_k5::W4_ENTRY_HMR_E19_626), PieceId::Patch(12)),
        ];
        let w = walk_iface_622();
        for (name, kind, eb, piece) in cases {
            let mut rows: Vec<Row> = Vec::new();
            let mut pairs: Vec<(u16, u16)> = Vec::new();
            let mut start = random_start(&format!("seam-622-{name}"));
            let mut clean_dst: Vec<u16>;

            match kind {
                Kind::ToBig4(n, out_lanes) => {
                    emit_seam_scanwalk_to_big4_622(n, out_lanes, &eb, &mut rows);
                    let lay = layout_canonical_622(n);
                    let riders = lay.pass.len() - 1;
                    let (r_src, split): (Vec<u16>, Vec<u16>) = if n == 127 {
                        (w.v_lanes.clone(), w.r_lanes[..WALK_R_LIM_622].to_vec())
                    } else {
                        (w.r_lanes[..WALK_R_LIM_622].to_vec(), w.v_lanes.clone())
                    };
                    // Realistic walk exit: r[129..256] == 0, and h is a clean helper.
                    for &q in &w.r_lanes[WALK_R_LIM_622..] { start[q as usize] = 0; }
                    start[w.h_lane as usize] = 0;
                    pairs.extend(r_src.iter().copied().zip(lay.r.iter().copied()));
                    let ysrc: Vec<u16> =
                        w.p_lanes.iter().chain(out_lanes.iter()).copied().collect();
                    pairs.extend(ysrc.iter().copied().zip(lay.y.iter().copied()));
                    pairs.extend(
                        split[..riders].iter().copied().zip(lay.pass[..riders].iter().copied()),
                    );
                    pairs.push((w.sig_lane, *lay.pass.last().unwrap()));
                    clean_dst = lay.clean.clone();
                }
                Kind::ToWalk(r_w, e) => {
                    emit_seam_scan_to_walk_622(r_w, e, &eb, &mut rows);
                    let x = scan_exit_622(r_w, e);
                    for &q in &x.pool { start[q as usize] = 0; }
                    let assembled: Vec<u16> =
                        x.p_lo.iter().chain(x.out.iter()).copied().collect();
                    let (to_r, to_v) = if r_w == 129 {
                        (x.r_full.clone(), assembled)
                    } else {
                        (assembled, x.r_full.clone())
                    };
                    pairs.extend(
                        to_r.iter().copied().zip(w.r_lanes[..WALK_R_LIM_622].iter().copied()),
                    );
                    pairs.extend(to_v.iter().copied().zip(w.v_lanes.iter().copied()));
                    pairs.extend(
                        x.y_full[..w.p_lanes.len()].iter().copied().zip(w.p_lanes.iter().copied()),
                    );
                    pairs.push((x.sig, w.sig_lane));
                    // Walk entry wants r[129..256] clean plus the h helper clean.
                    clean_dst = w.r_lanes[WALK_R_LIM_622..].to_vec();
                    clean_dst.push(w.h_lane);
                }
            }

            assert_seam_legal_622(name, piece, &rows);
            let (end, _phase) = run_perm(&rows, &start);

            let bad = pairs.iter().filter(|&&(s, d)| end[d as usize] != start[s as usize]).count();
            assert_eq!(bad, 0, "{name}: {bad} of {} lanes mis-routed", pairs.len());

            let live: Vec<u16> =
                clean_dst.iter().copied().filter(|&q| end[q as usize] != 0).collect();
            assert!(
                live.is_empty(),
                "{name}: {} of {} destination clean lanes are not |0>: {:?}",
                live.len(), clean_dst.len(), &live[..live.len().min(12)]
            );

            let perm_only: Vec<Row> = rows.iter().copied().filter(|r| r[0] != 12).collect();
            let (fwd, pph) = run_perm(&perm_only, &start);
            assert_eq!(pph, 0, "{name}: CX permutation half must be phase-free");
            let mut back = perm_only.clone();
            back.reverse();
            let (rt, _) = run_perm(&back, &fwd);
            assert!(rt == start, "{name}: reverse(permutation) did not restore the start");

            let first_cx = rows.iter().position(|r| r[0] == 8).expect("seam has CX rows");
            let mut poisoned = rows.clone();
            poisoned.drain(first_cx..first_cx + 3);
            let (pe, _) = run_perm(&poisoned, &start);
            let pbad = pairs.iter().filter(|&&(s, d)| pe[d as usize] != start[s as usize]).count();
            assert!(pbad > 0, "{name}: POISON not caught -- cert is vacuous");

            eprintln!(
                "[M] SEAM_622 {name}: rows={} routed={}/{} erased={} clean_dst={} clean_live=0 max_q<=621 poison={}",
                rows.len(), pairs.len() - bad, pairs.len(), eb.len(), clean_dst.len(), pbad
            );
        }
    }

    /// `Mid -> W3` is entry-Hmr only, so its cert is that it erases exactly 19 lanes to |0>.
    #[test]
    fn seam_mid_to_w3_622_is_hmr_only() {
        let mut rows: Vec<Row> = Vec::new();
        emit_seam_mid_to_w3_622(254, &mut rows);
        assert_eq!(rows.len(), WALK_E_622);
        assert!(rows.iter().all(|r| r[0] == 12), "Mid->W3 must be pure Hmr");
        let start = random_start("seam-622-mid");
        let (end, _) = run_perm(&rows, &start);
        let live = (0..WALK_E_622).filter(|&j| end[(254 + 237 + j as u16) as usize] != 0).count();
        assert_eq!(live, 0, "Mid->W3 left {live} of {WALK_E_622} lanes live");
        eprintln!("[M] SEAM_622 Mid->W3: rows={} all-Hmr erased={WALK_E_622} live=0", rows.len());
    }

    /// Guard: the in-tree Asym walk profile does NOT fit 622 (`Füfzuvill`). This test documents
    /// the gap so a later lane cannot wire the 627 profile in by accident.
    #[test]
    fn asym_walk_627_profile_does_not_fit_622() {
        use crate::point_add::walkpair_k5::{B_V_LANES_E18_627, H_LANES_627};
        let mut occ: Vec<u16> = Vec::new();
        occ.extend(0..256u16);
        occ.extend(256..494u16);
        occ.extend_from_slice(&B_V_LANES_E18_627);
        occ.push(503);
        occ.extend_from_slice(&H_LANES_627);
        occ.sort_unstable();
        occ.dedup();
        let over = occ.iter().filter(|&&q| q >= TARGET_WIDTH_622 as u16).count();
        assert_eq!(occ.len(), 627, "expected the 627 Asym profile to be dense");
        assert_eq!(over, 5, "expected exactly 5 lanes above the 622 budget");
        eprintln!(
            "[M] LEGACY_ASYM_OVERFLOW distinct={} max_q={} over_622={}",
            occ.len(),
            occ.last().unwrap(),
            over
        );
    }

    /// Standalone 64-shot certification of `ScanB_622 (L=704)` (coupled to `Patch0 + Walk1_622`),
    /// `ScanI_622 (y38/v58)`, and `ScanBp_622 (y39/v61)` (coupled to `Mid_625 + Seam_Mid_W3 + Walk3_622`).
    #[test]
    #[ignore]
    fn verify_walkscans_622_unit() {
        use crate::circuit::OperationType;
        use crate::sim::SimExecState;
        use alloy_primitives::U256;
        use quantum_ecc::eval_stream::generate_test_points;

        let secp_p = U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap();
        let mod_sub = |a: U256, b: U256| if a >= b { a - b } else { secp_p - (b - a) };
        let mod_mul = |a: U256, b: U256| a.mul_mod(b, secp_p);
        let mod_pow = |mut base: U256, mut exp: U256| -> U256 {
            let mut acc = U256::from(1u64);
            while exp > U256::ZERO {
                if exp.bit(0) {
                    acc = acc.mul_mod(base, secp_p);
                }
                base = base.mul_mod(base, secp_p);
                exp >>= 1;
            }
            acc
        };
        let mod_inv = |a: U256| mod_pow(a, secp_p - U256::from(2u64));

        let mut h_pts = Shake256::default();
        h_pts.update(b"q622-ws-unit-pts-v1");
        let mut xp = h_pts.finalize_xof();
        let pts = generate_test_points(&mut xp, 64, 4);

        // --- Chain 1: Patch0 -> Walk1_622 -> ScanB_622 (L=704) ---
        {
            let mut xs = xof("q622-ws-scanb");
            let mut sim = Simulator::new(TARGET_WIDTH_622, 65_535, &mut xs);
            let mut exec = SimExecState::new();
            let (mut p0, _) = decode_patch0_and_patch15_626();
            transform_patch0_628(&mut p0);
            let mut reg_q: [Vec<u16>; 2] = [Vec::new(), Vec::new()];
            let mut reg_c: [Vec<u16>; 2] = [Vec::new(), Vec::new()];
            for &r in p0.iter().take(2000) {
                let op = row_to_op(r);
                if op.kind == OperationType::AppendToRegister {
                    let ri = op.r_target.0 as usize;
                    if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target.0 as u16); }
                    if op.c_target.0 != u64::MAX && (2..4).contains(&ri) { reg_c[ri - 2].push(op.c_target.0 as u16); }
                }
            }
            for s in 0..64 {
                let m = 1u64 << s;
                for b in 0..256 {
                    if pts.targets[s].0.bit(b) { sim.qubits[reg_q[0][b] as usize] |= m; }
                    if pts.targets[s].1.bit(b) { sim.qubits[reg_q[1][b] as usize] |= m; }
                    if pts.offsets[s].0.bit(b) { sim.bits[reg_c[0][b] as usize] |= m; }
                    if pts.offsets[s].1.bit(b) { sim.bits[reg_c[1][b] as usize] |= m; }
                }
            }
            let mut buf = Vec::with_capacity(65_536);
            let apply_slice = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, rows: &[Row], buf: &mut Vec<crate::circuit::Op>| {
                for ch in rows.chunks(65_536) {
                    buf.clear();
                    for &r in ch { buf.push(row_to_op(r)); }
                    sim.apply_chunk(exec, buf.iter());
                }
            };
            apply_slice(&mut sim, &mut exec, &p0, &mut buf);
            // Save expected y_target[237..256] (on wires 493..512) right after Patch0!
            let exp_y_top: Vec<u64> = (493..512).map(|q| sim.qubits[q]).collect();

            let mut w1_rows = Vec::new();
            let mut walks = Prod622WalksSlots::default_prod();
            walks.emit_w1_622(&mut |r| w1_rows.push(r));
            let w1_st = cuts::piece_stats(&w1_rows);
            assert!(w1_st.max_q.unwrap() <= 621, "Walk1_622 max_q={:?}", w1_st.max_q);
            // Track exact W1_ENTRY_HMR_E19_626 phase delta (the only Hmr repaid by ScanB; t_final Hmr is repaid by W2!)
            let mut w1_entry_phase_mask = 0u64;
            let w1_phase_before = sim.phase;
            apply_slice(&mut sim, &mut exec, &w1_rows, &mut buf);
            let _ = w1_phase_before;
            // Recompute exact expected ScanB phase flip = XOR_j (exp_y_top[j] & W1_ENTRY_HMR_bit[j]):
            for (j, &b) in cuts_walkscans_e19::B_REPAY_626.iter().enumerate() {
                w1_entry_phase_mask ^= exp_y_top[j] & sim.bits[b as usize];
            }
            let ph_after_w1 = sim.phase;
            let snap_before_sb = sim.qubits.clone();
            let r128_mask = snap_before_sb[128];

            let mut sb_ops = 0usize;
            let mut sb_ccx = 0usize;
            let mut sb_hmr = 0usize;
            let mut sb_max_q = 0u16;
            let mut chunk = Vec::with_capacity(65_536);
            let mut scans = Prod622ScansSlots::default_prod();
            scans.emit_scan_b_622(&mut |r| {
                sb_ops += 1;
                if r[0] == 13 || r[0] == 14 { sb_ccx += 1; }
                if r[0] == 12 { sb_hmr += 1; }
                for &x in &r[1..] {
                    if x != NONE && r[0] != 3 && r[0] != 4 && r[0] != 5 && r[0] != 12 && r[0] != 15 && r[0] != 16 {
                        if r[0] == 7 || r[0] == 9 {
                            // handled below
                        }
                    }
                }
                let qmax = cuts::piece_stats(&[r]).max_q.unwrap_or(0);
                if qmax > sb_max_q { sb_max_q = qmax; }
                chunk.push(r);
                if chunk.len() == 65_536 {
                    apply_slice(&mut sim, &mut exec, &chunk, &mut buf);
                    chunk.clear();
                }
            });
            if !chunk.is_empty() {
                apply_slice(&mut sim, &mut exec, &chunk, &mut buf);
            }
            let mut bad_out = 0u64;
            for (j, &q) in cuts_walkscans_e19::B_OUT_LANES_626.iter().enumerate() {
                bad_out |= sim.qubits[q as usize] ^ exp_y_top[j];
            }
            let mut bad_anc = 0u64;
            for q in (129..237u16).chain([499u16]) {
                bad_anc |= sim.qubits[q as usize];
            }
            let mut bad_other = 0u64;
            for q in 0..TARGET_WIDTH_622 {
                let is_out = cuts_walkscans_e19::B_OUT_LANES_626.contains(&(q as u16));
                if !is_out {
                    bad_other |= sim.qubits[q] ^ snap_before_sb[q];
                }
            }
            let mut bad_repay = 0u64;
            for &b in &cuts_walkscans_e19::B_REPAY_626 {
                bad_repay |= sim.bits[b as usize];
            }
            let ph_diff = (sim.phase ^ ph_after_w1) ^ w1_entry_phase_mask;
            let ph_on_ok = ph_diff & !bad_out;
            eprintln!(
                "[M] UNIT_SCANB_622 L={} raw_ops={} ccx={} hmr={} max_q={} bad_out={:#x} ({}/64) r128={:#x} (bad&r128={:#x} bad&!r128={:#x}) bad_anc={:#x} bad_other={:#x} bad_repay={:#x} ph_on_ok={:#x}",
                scans.sb_l, sb_ops, sb_ccx, sb_hmr, sb_max_q, bad_out, 64 - bad_out.count_ones(), r128_mask, bad_out & r128_mask, bad_out & !r128_mask, bad_anc, bad_other, bad_repay, ph_on_ok
            );
            assert!(sb_max_q <= 621, "ScanB_622 max_q={sb_max_q} > 621");
            assert_eq!(bad_out, 0, "ScanB_622 output mismatch!");
            assert_eq!(bad_anc, 0, "ScanB_622 dirty ancillas!");
            assert_eq!(bad_other, 0, "ScanB_622 perturbed non-output wires!");
            assert_eq!(bad_repay, 0, "ScanB_622 un-cleared repay bits!");
            assert_eq!(ph_on_ok, 0, "ScanB_622 phase mismatch on passing lanes!");
        }

        // --- Chain 2: ScanI_622 (y38/v58) -> Mid_625 -> Seam_Mid_W3(256) -> Walk3_622 -> ScanBp_622 (y39/v61) ---
        {
            let mut xs = xof("q622-ws-scani-bp");
            let mut sim = Simulator::new(TARGET_WIDTH_622, 65_535, &mut xs);
            let mut exec = SimExecState::new();
            let mut exp_lam = [U256::ZERO; 64];
            for s in 0..64 {
                let (xt, yt) = pts.targets[s];
                let (xo, yo) = pts.offsets[s];
                let u1 = mod_sub(xt, xo);
                let dy = mod_sub(yt, yo);
                let lam = mod_mul(dy, mod_inv(u1));
                exp_lam[s] = lam;
                let m = 1u64 << s;
                for b in 0..256 {
                    if xo.bit(b) { sim.bits[b] |= m; }
                    if yo.bit(b) { sim.bits[256 + b] |= m; }
                    if u1.bit(b) { sim.qubits[b] |= m; }
                    if lam.bit(b) { sim.qubits[256 + b] |= m; }
                }
            }
            let mut buf = Vec::with_capacity(65_536);
            let apply_slice = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, rows: &[Row], buf: &mut Vec<crate::circuit::Op>| {
                for ch in rows.chunks(65_536) {
                    buf.clear();
                    for &r in ch { buf.push(row_to_op(r)); }
                    sim.apply_chunk(exec, buf.iter());
                }
            };
            // Simulate W2 entry erasure of lam[237..256] (on 493..512) into W2_ENTRY_HMR_E19_626
            let exp_lam_top: Vec<u64> = (493..512).map(|q| sim.qubits[q]).collect();
            let hmr_w2: Vec<Row> = walkpair_k5::W2_ENTRY_HMR_E19_626.iter().map(|&(q, b)| [12, q, b, NONE]).collect();
            apply_slice(&mut sim, &mut exec, &hmr_w2, &mut buf);

            let mut si_ops = 0usize;
            let mut si_ccx = 0usize;
            let mut si_max_q = 0u16;
            let mut chunk = Vec::with_capacity(65_536);
            let mut scans = Prod622ScansSlots::default_prod();
            scans.emit_scan_i_622(&mut |r| {
                si_ops += 1;
                if r[0] == 13 || r[0] == 14 { si_ccx += 1; }
                let qmax = cuts::piece_stats(&[r]).max_q.unwrap_or(0);
                if qmax > si_max_q { si_max_q = qmax; }
                chunk.push(r);
                if chunk.len() == 65_536 {
                    apply_slice(&mut sim, &mut exec, &chunk, &mut buf);
                    chunk.clear();
                }
            });
            if !chunk.is_empty() {
                apply_slice(&mut sim, &mut exec, &chunk, &mut buf);
                chunk.clear();
            }
            let mut bad_si_out = 0u64;
            for j in 0..19 { bad_si_out |= sim.qubits[493 + j] ^ exp_lam_top[j]; }
            let mut bad_si_anc = 0u64;
            for q in 512..622 { bad_si_anc |= sim.qubits[q]; }
            let ph_si = sim.phase;
            eprintln!(
                "[M] UNIT_SCANI_622 raw_ops={} ccx={} max_q={} bad_out={:#x} ({}/64) bad_anc={:#x} ph={:#x}",
                si_ops, si_ccx, si_max_q, bad_si_out, 64 - bad_si_out.count_ones(), bad_si_anc, ph_si
            );
            assert!(si_max_q <= 621, "ScanI_622 max_q={si_max_q} > 621");
            assert_eq!(bad_si_out, 0, "ScanI_622 output mismatch!");
            assert_eq!(bad_si_anc, 0, "ScanI_622 dirty ancillas!");
            assert_eq!(ph_si, 0, "ScanI_622 phase mismatch!");

            // Now Mid_625 -> Seam_Mid_W3(256) -> Walk3_622 -> ScanBp_622!
            let mut mid_rows = Vec::new();
            emit_mid_u1_to_zdiff_625(&mut |r| mid_rows.push(r));
            apply_slice(&mut sim, &mut exec, &mid_rows, &mut buf);
            let exp_lam_top3: Vec<u64> = (493..512).map(|q| sim.qubits[q]).collect();
            let ph_before_w3 = sim.phase;

            let mut seam_mid = Vec::new();
            emit_seam_mid_to_w3_622(256, &mut seam_mid);
            apply_slice(&mut sim, &mut exec, &seam_mid, &mut buf);

            let mut w3_rows = Vec::new();
            let mut walks = Prod622WalksSlots::default_prod();
            walks.emit_w3_622(&mut |r| w3_rows.push(r));
            apply_slice(&mut sim, &mut exec, &w3_rows, &mut buf);
            let mut w3_entry_phase_mask = 0u64;
            for (j, &b) in cuts_walkscans_e19::BP_REPAY_627.iter().enumerate() {
                w3_entry_phase_mask ^= exp_lam_top3[j] & sim.bits[b as usize];
            }
            let ph_after_w3 = sim.phase;
            let snap_before_sbp = sim.qubits.clone();
            let r3_128_mask = snap_before_sbp[128];

            let mut sbp_ops = 0usize;
            let mut sbp_ccx = 0usize;
            let mut sbp_max_q = 0u16;
            scans.emit_scan_bp_622(&mut |r| {
                sbp_ops += 1;
                if r[0] == 13 || r[0] == 14 { sbp_ccx += 1; }
                let qmax = cuts::piece_stats(&[r]).max_q.unwrap_or(0);
                if qmax > sbp_max_q { sbp_max_q = qmax; }
                chunk.push(r);
                if chunk.len() == 65_536 {
                    apply_slice(&mut sim, &mut exec, &chunk, &mut buf);
                    chunk.clear();
                }
            });
            if !chunk.is_empty() {
                apply_slice(&mut sim, &mut exec, &chunk, &mut buf);
            }
            let mut bad_sbp_out = 0u64;
            for (j, &q) in cuts_walkscans_e19::BP_OUT_LANES_626.iter().enumerate() {
                bad_sbp_out |= sim.qubits[q as usize] ^ exp_lam_top3[j];
            }
            let mut bad_sbp_anc = 0u64;
            for q in (129..237u16).chain([499u16]) {
                bad_sbp_anc |= sim.qubits[q as usize];
            }
            let mut bad_sbp_other = 0u64;
            for q in 0..TARGET_WIDTH_622 {
                let is_out = cuts_walkscans_e19::BP_OUT_LANES_626.contains(&(q as u16));
                if !is_out {
                    bad_sbp_other |= sim.qubits[q] ^ snap_before_sbp[q];
                }
            }
            let ph_sbp = (sim.phase ^ ph_after_w3) ^ w3_entry_phase_mask;
            let ph_sbp_on_ok = ph_sbp & !bad_sbp_out;
            let _ = ph_before_w3;
            eprintln!(
                "[M] UNIT_SCANBP_622 raw_ops={} ccx={} max_q={} bad_out={:#x} ({}/64) r128={:#x} (bad&r128={:#x} bad&!r128={:#x}) bad_anc={:#x} bad_other={:#x} ph_on_ok={:#x}",
                sbp_ops, sbp_ccx, sbp_max_q, bad_sbp_out, 64 - bad_sbp_out.count_ones(), r3_128_mask, bad_sbp_out & r3_128_mask, bad_sbp_out & !r3_128_mask, bad_sbp_anc, bad_sbp_other, ph_sbp_on_ok
            );
            assert!(sbp_max_q <= 621, "ScanBp_622 max_q={sbp_max_q} > 621");
            assert_eq!(bad_sbp_out, 0, "ScanBp_622 output mismatch!");
            assert_eq!(bad_sbp_anc, 0, "ScanBp_622 dirty ancillas!");
            assert_eq!(bad_sbp_other, 0, "ScanBp_622 perturbed non-output wires!");
            assert_eq!(ph_sbp_on_ok, 0, "ScanBp_622 phase mismatch!");
        }
        eprintln!("WALKSCANS_622_ALL_3_UNIT_PASS");
    }

    /// Fast sweep of `ScanB_622` (`L = 768, 704, 640, 512`) on `q622-whole-circuit-3sim-live-v1` (reuses Patch0+Walk1 snapshot).
    #[test]
    #[ignore]
    fn scanb_622_sweep_3sim_seed() {
        use crate::circuit::OperationType;
        use crate::sim::SimExecState;
        use quantum_ecc::eval_stream::generate_test_points;

        let mut h_pts = Shake256::default();
        h_pts.update(b"q622-whole-circuit-3sim-live-v1");
        let mut xp = h_pts.finalize_xof();
        let pts = generate_test_points(&mut xp, 64, 4);

        let mut xs = xof("q622-sb-sweep");
        let mut base_sim = Simulator::new(TARGET_WIDTH_622, 65_535, &mut xs);
        let mut base_exec = SimExecState::new();
        let (mut p0, _) = decode_patch0_and_patch15_626();
        transform_patch0_628(&mut p0);
        let mut reg_q: [Vec<u16>; 2] = [Vec::new(), Vec::new()];
        let mut reg_c: [Vec<u16>; 2] = [Vec::new(), Vec::new()];
        for &r in p0.iter().take(2000) {
            let op = row_to_op(r);
            if op.kind == OperationType::AppendToRegister {
                let ri = op.r_target.0 as usize;
                if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target.0 as u16); }
                if op.c_target.0 != u64::MAX && (2..4).contains(&ri) { reg_c[ri - 2].push(op.c_target.0 as u16); }
            }
        }
        for s in 0..64 {
            let m = 1u64 << s;
            for b in 0..256 {
                if pts.targets[s].0.bit(b) { base_sim.qubits[reg_q[0][b] as usize] |= m; }
                if pts.targets[s].1.bit(b) { base_sim.qubits[reg_q[1][b] as usize] |= m; }
                if pts.offsets[s].0.bit(b) { base_sim.bits[reg_c[0][b] as usize] |= m; }
                if pts.offsets[s].1.bit(b) { base_sim.bits[reg_c[1][b] as usize] |= m; }
            }
        }
        let mut buf = Vec::with_capacity(65_536);
        let apply = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, rows: &[Row], buf: &mut Vec<crate::circuit::Op>| {
            for ch in rows.chunks(65_536) {
                buf.clear();
                for &r in ch { buf.push(row_to_op(r)); }
                sim.apply_chunk(exec, buf.iter());
            }
        };
        apply(&mut base_sim, &mut base_exec, &p0, &mut buf);
        let exp_y: Vec<u64> = (493..512).map(|q| base_sim.qubits[q]).collect();
        let mut w1 = Vec::new();
        Prod622WalksSlots::default_prod().emit_w1_622(&mut |r| w1.push(r));
        apply(&mut base_sim, &mut base_exec, &w1, &mut buf);

        for l_blk in [768usize, 704] {
            let mut xs2 = xof("q622-sb-sweep-arm");
            let mut sim = Simulator::new(TARGET_WIDTH_622, 65_535, &mut xs2);
            sim.qubits.copy_from_slice(&base_sim.qubits);
            sim.bits.copy_from_slice(&base_sim.bits);
            sim.phase = base_sim.phase;
            let mut exec = base_exec.clone();
            let mut ops = 0usize;
            let mut ch = Vec::with_capacity(65_536);
            cuts_walkscans_e19::emit_b_622_asym127_ex(&mut |r| {
                ops += 1;
                ch.push(r);
                if ch.len() == 65_536 { apply(&mut sim, &mut exec, &ch, &mut buf); ch.clear(); }
            }, l_blk, 32, 41, 46, false, false);
            if !ch.is_empty() { apply(&mut sim, &mut exec, &ch, &mut buf); }
            let mut bad = 0u64;
            for (j, &q) in cuts_walkscans_e19::B_OUT_LANES_626.iter().enumerate() { bad |= sim.qubits[q as usize] ^ exp_y[j]; }
            let mut bad_anc = 0u64;
            for q in (129..237u16).chain([499u16]) { bad_anc |= sim.qubits[q as usize]; }
            eprintln!("[M] SCANB_622_TOP29_SWEEP L={l_blk} raw_ops={ops} bad={bad:#x} ({}/64) bad_anc={bad_anc:#x}", 64 - bad.count_ones());
            assert_eq!(bad, 0, "ScanB_622 top29 L={l_blk} failed on 3-Sim seed!");
            assert_eq!(bad_anc, 0, "ScanB_622 top29 L={l_blk} dirty anc!");
        }
    }

    /// Count-only 29-segment Route-D2 `Q = 622` (`max_q <= 621`, Pure-NCT) exact ops & T census.
    #[test]
    #[ignore]
    fn census_q622_route_d2_pure_nct() {
        std::thread::Builder::new()
            .name("q622-census".into())
            .stack_size(32 << 20)
            .spawn(|| {
                let mut walks = Prod622WalksSlots::default_prod();
                let mut scans = Prod622ScansSlots::default_prod();
                let mut big4 = Prod622Big4Slots;
                let (_rep, _alg, final_ops, static_t) = build_622_streaming_pp(
                    &mut walks,
                    &mut scans,
                    &mut big4,
                    Q623PostCfg::PURE_NCT,
                    false,
                    false,
                );
                eprintln!("[M] CENSUS_Q622_PURE_NCT FINAL={} T={} headroom={}", final_ops, static_t, 4_000_000_000i64 - final_ops as i64);
            })
            .expect("spawn q622-census")
            .join()
            .expect("q622-census panicked");
    }

    /// Fast raw per-segment bisector on the exact `q622-whole-circuit-3sim-live-v1` 64 points
    /// to localize any failing shot to its exact segment in ~3 min (no post-pass).
    #[test]
    #[ignore]
    fn bisect_q622_3sim_misses() {
        use crate::circuit::OperationType;
        use crate::sim::SimExecState;
        use alloy_primitives::U256;
        use quantum_ecc::eval_stream::generate_test_points;

        let secp_p = U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap();
        let mod_sub = |a: U256, b: U256| if a >= b { a - b } else { secp_p - (b - a) };
        let mod_mul = |a: U256, b: U256| a.mul_mod(b, secp_p);
        let mod_pow = |mut base: U256, mut exp: U256| -> U256 {
            let mut acc = U256::from(1u64);
            while exp > U256::ZERO {
                if exp.bit(0) { acc = acc.mul_mod(base, secp_p); }
                base = base.mul_mod(base, secp_p);
                exp >>= 1;
            }
            acc
        };
        let mod_inv = |a: U256| mod_pow(a, secp_p - U256::from(2u64));

        let mut h_pts = Shake256::default();
        h_pts.update(b"q622-whole-circuit-3sim-live-v1");
        let mut xp = h_pts.finalize_xof();
        let pts = generate_test_points(&mut xp, 64, 4);

        let mut exp_dx1 = [U256::ZERO; 64];
        let mut exp_dy1 = [U256::ZERO; 64];
        let mut exp_lam = [U256::ZERO; 64];
        let mut exp_zdiff = [U256::ZERO; 64];
        let mut exp_m = [U256::ZERO; 64];
        for s in 0..64 {
            let (xt, yt) = pts.targets[s];
            let (xo, yo) = pts.offsets[s];
            let dx1 = mod_sub(xt, xo);
            let dy1 = mod_sub(yt, yo);
            let lam = mod_mul(dy1, mod_inv(dx1));
            let x3 = mod_sub(mod_sub(mod_mul(lam, lam), xt), xo);
            let y3 = mod_sub(mod_mul(lam, mod_sub(xo, x3)), yo);
            assert_eq!((x3, y3), pts.expected[s]);
            // Mid_625 computes z_diff = x3 - x_offset (or u3), let's check both u1 and lam at ScanI
            exp_dx1[s] = dx1;
            exp_dy1[s] = dy1;
            exp_lam[s] = lam;
            exp_zdiff[s] = mod_sub(x3, xo);
            exp_m[s] = mod_sub(y3, yo);
        }

        let unpack = |qs: &[u64], lanes: &[u16]| -> [U256; 64] {
            let mut out = [U256::ZERO; 64];
            for s in 0..64 {
                let mut limbs = [0u64; 4];
                for (bi, &q) in lanes.iter().enumerate() {
                    if ((qs[q as usize] >> s) & 1) != 0 { limbs[bi / 64] |= 1u64 << (bi % 64); }
                }
                out[s] = U256::from_limbs(limbs);
            }
            out
        };
        let chk_clean = |qs: &[u64], lanes: &[u16]| -> u64 {
            lanes.iter().fold(0u64, |a, &q| a | qs[q as usize])
        };
        let cmp_u256 = |got: &[U256; 64], exp: &[U256; 64]| -> u64 {
            let mut m = 0u64;
            for s in 0..64 { if got[s] != exp[s] { m |= 1u64 << s; } }
            m
        };

        let mut xs = xof("q622-bisect-sim");
        let mut sim = Simulator::new(TARGET_WIDTH_622, 65_535, &mut xs);
        let mut exec = SimExecState::new();
        let (mut p0, mut p15) = decode_patch0_and_patch15_626();
        transform_patch0_628(&mut p0);
        let mut reg_q: [Vec<u16>; 2] = [Vec::new(), Vec::new()];
        let mut reg_c: [Vec<u16>; 2] = [Vec::new(), Vec::new()];
        for &r in p0.iter().take(2000) {
            let op = row_to_op(r);
            if op.kind == OperationType::AppendToRegister {
                let ri = op.r_target.0 as usize;
                if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target.0 as u16); }
                if op.c_target.0 != u64::MAX && (2..4).contains(&ri) { reg_c[ri - 2].push(op.c_target.0 as u16); }
            }
        }
        for s in 0..64 {
            let m = 1u64 << s;
            for b in 0..256 {
                if pts.targets[s].0.bit(b) { sim.qubits[reg_q[0][b] as usize] |= m; }
                if pts.targets[s].1.bit(b) { sim.qubits[reg_q[1][b] as usize] |= m; }
                if pts.offsets[s].0.bit(b) { sim.bits[reg_c[0][b] as usize] |= m; }
                if pts.offsets[s].1.bit(b) { sim.bits[reg_c[1][b] as usize] |= m; }
            }
        }

        let mut buf = Vec::with_capacity(65_536);
        let run_vec = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, rows: &[Row], buf: &mut Vec<crate::circuit::Op>| {
            for ch in rows.chunks(65_536) {
                buf.clear();
                for &r in ch { buf.push(row_to_op(r)); }
                sim.apply_chunk(exec, buf.iter());
            }
        };
        let run_stream = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, buf: &mut Vec<crate::circuit::Op>, f: &mut dyn FnMut(&mut dyn FnMut(Row))| {
            let mut ch = Vec::with_capacity(65_536);
            f(&mut |r| {
                ch.push(r);
                if ch.len() == 65_536 {
                    buf.clear();
                    for &x in &ch { buf.push(row_to_op(x)); }
                    sim.apply_chunk(exec, buf.iter());
                    ch.clear();
                }
            });
            if !ch.is_empty() {
                buf.clear();
                for &x in &ch { buf.push(row_to_op(x)); }
                sim.apply_chunk(exec, buf.iter());
            }
        };

        let mut walks = Prod622WalksSlots::default_prod();
        let mut scans = Prod622ScansSlots::default_prod();
        let mut big4 = Prod622Big4Slots;
        let lay127 = layout_canonical_622(127);
        let lay129 = layout_canonical_622(129);
        let mut dirty128 = lay127.r.clone();
        dirty128.push(lay127.pass[0]);
        let w = walk_iface_622();

        run_vec(&mut sim, &mut exec, &p0, &mut buf);
        let exp_y_p0: Vec<u64> = (493..512).map(|q| sim.qubits[q]).collect();
        eprintln!("[BISECT] after Patch0: r_dx1_ok");

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| walks.emit_w1_622(e));
        let r1_w1 = unpack(&sim.qubits, &w.r_lanes[..129]);
        let v1_w1 = unpack(&sim.qubits, &w.v_lanes);
        let sig1_w1 = sim.qubits[w.sig_lane as usize];
        let mut w1_bez_bad = 0u64;
        for s in 0..64 {
            let rhs = mod_mul(v1_w1[s], exp_dx1[s]);
            let lhs = if ((sig1_w1 >> s) & 1) != 0 { mod_sub(U256::ZERO, r1_w1[s]) } else { r1_w1[s] };
            if lhs != rhs && mod_sub(U256::ZERO, lhs) != rhs { w1_bez_bad |= 1u64 << s; }
        }
        let w1_anc = chk_clean(&sim.qubits, &w.r_lanes[129..]) | sim.qubits[w.h_lane as usize];
        eprintln!("[BISECT] after Walk1_622: bez_bad={w1_bez_bad:#x} anc={w1_anc:#x}");

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_scan_b_622(e));
        let mut sb_bad = 0u64;
        for (j, &q) in cuts_walkscans_e19::B_OUT_LANES_626.iter().enumerate() { sb_bad |= sim.qubits[q as usize] ^ exp_y_p0[j]; }
        let sb_anc = chk_clean(&sim.qubits, &(129..237u16).chain([499u16]).collect::<Vec<_>>());
        eprintln!("[BISECT] after ScanB_622(L={}): bad={sb_bad:#x} ({}/64) anc={sb_anc:#x}", scans.sb_l, 64 - sb_bad.count_ones());

        let mut g = Vec::new(); emit_seam_b_to_i2_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
        let i2 = big4.emit_i2_622(); run_vec(&mut sim, &mut exec, &i2, &mut buf);
        let i2_anc = chk_clean(&sim.qubits, &lay127.clean);
        let mut cneg = Vec::new(); emit_cneg_mod_p_622(Q622_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128, &mut cneg); run_vec(&mut sim, &mut exec, &cneg, &mut buf);
        eprintln!("[BISECT] after ITEM2+CNEG: anc={i2_anc:#x}");

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_e1_622(e));
        let e1_x = scan_exit_622(127, 18);
        let e1_r = unpack(&sim.qubits, &e1_x.p_lo.iter().chain(e1_x.out.iter()).copied().collect::<Vec<_>>());
        let e1_bad = cmp_u256(&e1_r, &r1_w1);
        let e1_anc = chk_clean(&sim.qubits, &e1_x.pool);
        eprintln!("[BISECT] after E1ScanD_622: bad_r1={e1_bad:#x} ({}/64) anc={e1_anc:#x}", 64 - e1_bad.count_ones());

        g.clear(); emit_seam_e1_to_i4_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
        let i4 = big4.emit_i4_622(); run_vec(&mut sim, &mut exec, &i4, &mut buf);
        let i4_y = unpack(&sim.qubits, &lay129.y);
        let i4_bad = cmp_u256(&i4_y, &exp_lam);
        let i4_anc = chk_clean(&sim.qubits, &lay129.clean);
        eprintln!("[BISECT] after ITEM4_622: bad_lam={i4_bad:#x} ({}/64) anc={i4_anc:#x}", 64 - i4_bad.count_ones());

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_f18_622(e));
        let f18_x = scan_exit_622(129, 20);
        let f18_v = unpack(&sim.qubits, &f18_x.p_lo.iter().chain(f18_x.out.iter()).copied().collect::<Vec<_>>());
        let f18_bad = cmp_u256(&f18_v, &v1_w1);
        let f18_anc = chk_clean(&sim.qubits, &f18_x.pool);
        eprintln!("[BISECT] after F18_622: bad_v1={f18_bad:#x} ({}/64) anc={f18_anc:#x}", 64 - f18_bad.count_ones());

        g.clear(); emit_seam_f18_to_w2_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| walks.emit_w2_622(e));
        let w2_u1 = unpack(&sim.qubits, &(0..256u16).collect::<Vec<_>>());
        let w2_bad = cmp_u256(&w2_u1, &exp_dx1);
        let w2_anc = chk_clean(&sim.qubits, &(493..622u16).collect::<Vec<_>>());
        eprintln!("[BISECT] after Walk2_622: bad_dx1={w2_bad:#x} ({}/64) anc={w2_anc:#x}", 64 - w2_bad.count_ones());

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_scan_i_622(e));
        let si_lam = unpack(&sim.qubits, &(256..512u16).collect::<Vec<_>>());
        let si_bad = cmp_u256(&si_lam, &exp_lam);
        let si_anc = chk_clean(&sim.qubits, &(512..622u16).collect::<Vec<_>>());
        eprintln!("[BISECT] after ScanI_622: bad_lam={si_bad:#x} ({}/64) anc={si_anc:#x}", 64 - si_bad.count_ones());

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| emit_mid_u1_to_zdiff_625(e));
        let exp_lam_top3: Vec<u64> = (493..512).map(|q| sim.qubits[q]).collect();
        let zdiff_mid = unpack(&sim.qubits, &(0..256u16).collect::<Vec<_>>());
        g.clear(); emit_seam_mid_to_w3_622(256, &mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| walks.emit_w3_622(e));
        let r3_w3 = unpack(&sim.qubits, &w.r_lanes[..129]);
        let v3_w3 = unpack(&sim.qubits, &w.v_lanes);
        let w3_anc = chk_clean(&sim.qubits, &w.r_lanes[129..]) | sim.qubits[w.h_lane as usize];
        eprintln!("[BISECT] after Walk3_622: anc={w3_anc:#x}");

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_scan_bp_622(e));
        let mut sbp_bad = 0u64;
        for (j, &q) in cuts_walkscans_e19::BP_OUT_LANES_626.iter().enumerate() { sbp_bad |= sim.qubits[q as usize] ^ exp_lam_top3[j]; }
        let sbp_anc = chk_clean(&sim.qubits, &(129..237u16).chain([499u16]).collect::<Vec<_>>());
        eprintln!("[BISECT] after ScanBp_622: bad={sbp_bad:#x} ({}/64) anc={sbp_anc:#x}", 64 - sbp_bad.count_ones());

        g.clear(); emit_seam_bp_to_i10_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
        let i10 = big4.emit_i10_622(); run_vec(&mut sim, &mut exec, &i10, &mut buf);
        let i10_anc = chk_clean(&sim.qubits, &lay129.clean);
        eprintln!("[BISECT] after ITEM10_622: anc={i10_anc:#x}");

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_e5_622(e));
        let e5_x = scan_exit_622(129, 20);
        let e5_v = unpack(&sim.qubits, &e5_x.p_lo.iter().chain(e5_x.out.iter()).copied().collect::<Vec<_>>());
        let e5_bad = cmp_u256(&e5_v, &v3_w3);
        let e5_anc = chk_clean(&sim.qubits, &e5_x.pool);
        eprintln!("[BISECT] after E5ScanDp_622: bad_v3={e5_bad:#x} ({}/64) anc={e5_anc:#x}", 64 - e5_bad.count_ones());

        g.clear(); emit_seam_e5_to_i12_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
        let i12 = big4.emit_i12_622(); run_vec(&mut sim, &mut exec, &i12, &mut buf);
        let i12_anc = chk_clean(&sim.qubits, &lay127.clean);
        cneg.clear();
        cneg.push([6, Q622_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_622(Q622_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128, &mut cneg);
        cneg.push([6, Q622_BIG4_SIGMA, NONE, NONE]);
        run_vec(&mut sim, &mut exec, &cneg, &mut buf);
        eprintln!("[BISECT] after ITEM12+CNEG: anc={i12_anc:#x}");

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_fp17_622(e));
        let fp17_x = scan_exit_622(127, 18);
        let fp17_r = unpack(&sim.qubits, &fp17_x.p_lo.iter().chain(fp17_x.out.iter()).copied().collect::<Vec<_>>());
        let fp17_bad = cmp_u256(&fp17_r, &r3_w3);
        let fp17_anc = chk_clean(&sim.qubits, &fp17_x.pool);
        eprintln!("[BISECT] after Fp17_622: bad_r3={fp17_bad:#x} ({}/64) anc={fp17_anc:#x}", 64 - fp17_bad.count_ones());

        g.clear(); emit_seam_fp17_to_w4_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| walks.emit_w4_622(e));
        let w4_z = unpack(&sim.qubits, &(0..256u16).collect::<Vec<_>>());
        let w4_bad = cmp_u256(&w4_z, &zdiff_mid);
        let w4_anc = chk_clean(&sim.qubits, &(493..622u16).collect::<Vec<_>>());
        eprintln!("[BISECT] after Walk4_622: bad_zdiff={w4_bad:#x} ({}/64) anc={w4_anc:#x}", 64 - w4_bad.count_ones());

        run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_scan_ip_622(e));
        prepare_patch15_626(&mut p15);
        run_vec(&mut sim, &mut exec, &p15, &mut buf);
        let tail = post_pass::tail_rows();
        run_vec(&mut sim, &mut exec, &tail, &mut buf);
        let gx = unpack(&sim.qubits, &reg_q[0]);
        let gy = unpack(&sim.qubits, &reg_q[1]);
        let mut final_bad = 0u64;
        for s in 0..64 { if gx[s] != pts.expected[s].0 || gy[s] != pts.expected[s].1 { final_bad |= 1u64 << s; } }
        let _ = (exp_dy1, exp_zdiff, exp_m);
        eprintln!("[BISECT] FINAL: bad={final_bad:#x} ({}/64) ph_on_ok={:#x}", 64 - final_bad.count_ones(), sim.phase & !final_bad);
    }

    /// Parallel raw per-segment failure attribution across `N` real `eval_circuit` batches (`64*N` shots)
    /// from `Q622_OPS_PATH` (default `ops.bin`; `Q622_BISECT_BATCHES`, default 16 = 1,024 shots).
    #[test]
    #[ignore]
    fn bisect_q622_eval_panel() {
        use crate::circuit::OperationType;
        use crate::sim::SimExecState;
        use alloy_primitives::U256;
        use quantum_ecc::eval_stream::{generate_test_points, pass1_validate_and_hash, NUM_TESTS};
        use std::path::Path;
        use std::sync::Arc;

        let n_batches: usize = std::env::var("Q622_BISECT_BATCHES")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(16);
        let ops_path = std::env::var("Q622_OPS_PATH")
            .unwrap_or_else(|_| "ops.bin".to_string());
        let (_summary, mut xof_eval, _file) =
            pass1_validate_and_hash(Path::new(&ops_path)).expect("pass1 ops.bin");
        let pts = Arc::new(generate_test_points(&mut xof_eval, NUM_TESTS, 32));
        eprintln!("[PANEL] Loaded {} eval_circuit points; running {} batches ({} shots) in parallel...", pts.targets.len(), n_batches, n_batches * 64);

        let secp_p = U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap();
        let mod_sub = move |a: U256, b: U256| if a >= b { a - b } else { secp_p - (b - a) };
        let mod_mul = move |a: U256, b: U256| a.mul_mod(b, secp_p);
        let mod_inv = move |mut base: U256| -> U256 {
            let mut exp = secp_p - U256::from(2u64);
            let mut acc = U256::from(1u64);
            while exp > U256::ZERO {
                if exp.bit(0) { acc = acc.mul_mod(base, secp_p); }
                base = base.mul_mod(base, secp_p);
                exp >>= 1;
            }
            acc
        };

        // Pre-build the small/shared Vec segments ONCE across all threads (saves RAM & CPU)!
        let (mut p0, mut p15) = decode_patch0_and_patch15_626();
        transform_patch0_628(&mut p0);
        prepare_patch15_626(&mut p15);
        let mut reg_q: [Vec<u16>; 2] = [Vec::new(), Vec::new()];
        let mut reg_c: [Vec<u16>; 2] = [Vec::new(), Vec::new()];
        for &r in p0.iter().take(2000) {
            let op = row_to_op(r);
            if op.kind == OperationType::AppendToRegister {
                let ri = op.r_target.0 as usize;
                if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target.0 as u16); }
                if op.c_target.0 != u64::MAX && (2..4).contains(&ri) { reg_c[ri - 2].push(op.c_target.0 as u16); }
            }
        }
        let p0 = Arc::new(p0);
        let p15 = Arc::new(p15);
        let tail = Arc::new(post_pass::tail_rows());
        let reg_q = Arc::new(reg_q);
        let reg_c = Arc::new(reg_c);

        let mut big4 = Prod622Big4Slots;
        let i2 = Arc::new(big4.emit_i2_622());
        let i4 = Arc::new(big4.emit_i4_622());
        let i10 = Arc::new(big4.emit_i10_622());
        let i12 = Arc::new(big4.emit_i12_622());

        let lay127 = layout_canonical_622(127);
        let _lay129 = layout_canonical_622(129);
        let mut dirty128 = lay127.r.clone();
        dirty128.push(lay127.pass[0]);
        let mut cneg_i2 = Vec::new();
        emit_cneg_mod_p_622(Q622_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128, &mut cneg_i2);
        let mut cneg_i12 = Vec::new();
        cneg_i12.push([6, Q622_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_622(Q622_BIG4_SIGMA, &lay127.y, &lay127.clean[..35], &dirty128, &mut cneg_i12);
        cneg_i12.push([6, Q622_BIG4_SIGMA, NONE, NONE]);
        let cneg_i2 = Arc::new(cneg_i2);
        let cneg_i12 = Arc::new(cneg_i12);

        let seg_names = [
            "Walk1", "ScanB", "I2", "E1", "I4", "F18", "W2", "ScanI",
            "Walk3", "ScanBp", "I10", "E5", "I12", "Fp17", "W4", "ScanIp/Final",
        ];
        let mut totals = [0usize; 16];
        let mut ph_only_tot = 0usize;
        let mut anc_only_tot = 0usize;

        let results: Vec<(usize, [u64; 16], u64, u64)> = std::thread::scope(|sc| {
            let mut handles = Vec::with_capacity(n_batches);
            for bidx in 0..n_batches {
                let pts = Arc::clone(&pts);
                let p0 = Arc::clone(&p0);
                let p15 = Arc::clone(&p15);
                let tail = Arc::clone(&tail);
                let reg_q = Arc::clone(&reg_q);
                let reg_c = Arc::clone(&reg_c);
                let i2 = Arc::clone(&i2);
                let i4 = Arc::clone(&i4);
                let i10 = Arc::clone(&i10);
                let i12 = Arc::clone(&i12);
                let cneg_i2 = Arc::clone(&cneg_i2);
                let cneg_i12 = Arc::clone(&cneg_i12);
                handles.push(std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(sc, move || {
                    let base = bidx * 64;
                    let mut exp_dx1 = [U256::ZERO; 64];
                    let mut exp_lam = [U256::ZERO; 64];
                    for s in 0..64 {
                        let (xt, yt) = pts.targets[base + s];
                        let (xo, yo) = pts.offsets[base + s];
                        let dx1 = mod_sub(xt, xo);
                        let dy1 = mod_sub(yt, yo);
                        exp_dx1[s] = dx1;
                        exp_lam[s] = mod_mul(dy1, mod_inv(dx1));
                    }
                    let unpack = |qs: &[u64], lanes: &[u16]| -> [U256; 64] {
                        let mut out = [U256::ZERO; 64];
                        for s in 0..64 {
                            let mut limbs = [0u64; 4];
                            for (bi, &q) in lanes.iter().enumerate() {
                                if ((qs[q as usize] >> s) & 1) != 0 { limbs[bi / 64] |= 1u64 << (bi % 64); }
                            }
                            out[s] = U256::from_limbs(limbs);
                        }
                        out
                    };
                    let chk_clean = |qs: &[u64], lanes: &[u16]| -> u64 {
                        lanes.iter().fold(0u64, |a, &q| a | qs[q as usize])
                    };
                    let cmp_u256 = |got: &[U256; 64], exp: &[U256; 64]| -> u64 {
                        let mut m = 0u64;
                        for s in 0..64 { if got[s] != exp[s] { m |= 1u64 << s; } }
                        m
                    };
                    let mut xs = xof(&format!("q622-panel-b{bidx}"));
                    let mut sim = Simulator::new(TARGET_WIDTH_622, 65_535, &mut xs);
                    let mut exec = SimExecState::new();
                    for s in 0..64 {
                        let m = 1u64 << s;
                        for b in 0..256 {
                            if pts.targets[base + s].0.bit(b) { sim.qubits[reg_q[0][b] as usize] |= m; }
                            if pts.targets[base + s].1.bit(b) { sim.qubits[reg_q[1][b] as usize] |= m; }
                            if pts.offsets[base + s].0.bit(b) { sim.bits[reg_c[0][b] as usize] |= m; }
                            if pts.offsets[base + s].1.bit(b) { sim.bits[reg_c[1][b] as usize] |= m; }
                        }
                    }
                    let mut buf = Vec::with_capacity(65_536);
                    let run_vec = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, rows: &[Row], buf: &mut Vec<crate::circuit::Op>| {
                        for ch in rows.chunks(65_536) {
                            buf.clear();
                            for &r in ch { buf.push(row_to_op(r)); }
                            sim.apply_chunk(exec, buf.iter());
                        }
                    };
                    let run_stream = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, buf: &mut Vec<crate::circuit::Op>, f: &mut dyn FnMut(&mut dyn FnMut(Row))| {
                        let mut ch = Vec::with_capacity(65_536);
                        f(&mut |r| {
                            ch.push(r);
                            if ch.len() == 65_536 {
                                buf.clear();
                                for &x in &ch { buf.push(row_to_op(x)); }
                                sim.apply_chunk(exec, buf.iter());
                                ch.clear();
                            }
                        });
                        if !ch.is_empty() {
                            buf.clear();
                            for &x in &ch { buf.push(row_to_op(x)); }
                            sim.apply_chunk(exec, buf.iter());
                        }
                    };

                    let mut walks = Prod622WalksSlots::default_prod();
                    let mut scans = Prod622ScansSlots::default_prod();
                    let lay127 = layout_canonical_622(127);
                    let lay129 = layout_canonical_622(129);
                    let w = walk_iface_622();
                    let mut first_fail = [0u64; 16];
                    let mut seen_bad = 0u64;
                    let mut record = |idx: usize, bad: u64| {
                        let newly = bad & !seen_bad;
                        first_fail[idx] = newly;
                        seen_bad |= bad;
                    };

                    run_vec(&mut sim, &mut exec, &p0, &mut buf);
                    let exp_y_p0: Vec<u64> = (493..512).map(|q| sim.qubits[q]).collect();

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| walks.emit_w1_622(e));
                    let r1_w1 = unpack(&sim.qubits, &w.r_lanes[..129]);
                    let v1_w1 = unpack(&sim.qubits, &w.v_lanes);
                    let sig1_w1 = sim.qubits[w.sig_lane as usize];
                    let mut w1_bad = chk_clean(&sim.qubits, &w.r_lanes[129..]) | sim.qubits[w.h_lane as usize];
                    for s in 0..64 {
                        let rhs = mod_mul(v1_w1[s], exp_dx1[s]);
                        let lhs = if ((sig1_w1 >> s) & 1) != 0 { mod_sub(U256::ZERO, r1_w1[s]) } else { r1_w1[s] };
                        if lhs != rhs && mod_sub(U256::ZERO, lhs) != rhs { w1_bad |= 1u64 << s; }
                    }
                    record(0, w1_bad);

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_scan_b_622(e));
                    let mut sb_bad = chk_clean(&sim.qubits, &(129..237u16).chain([499u16]).collect::<Vec<_>>());
                    for (j, &q) in cuts_walkscans_e19::B_OUT_LANES_626.iter().enumerate() { sb_bad |= sim.qubits[q as usize] ^ exp_y_p0[j]; }
                    record(1, sb_bad);

                    let mut g = Vec::new(); emit_seam_b_to_i2_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
                    run_vec(&mut sim, &mut exec, &i2, &mut buf);
                    let i2_bad = chk_clean(&sim.qubits, &lay127.clean);
                    run_vec(&mut sim, &mut exec, &cneg_i2, &mut buf);
                    record(2, i2_bad);

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_e1_622(e));
                    let e1_x = scan_exit_622(127, 18);
                    let e1_r = unpack(&sim.qubits, &e1_x.p_lo.iter().chain(e1_x.out.iter()).copied().collect::<Vec<_>>());
                    record(3, cmp_u256(&e1_r, &r1_w1) | chk_clean(&sim.qubits, &e1_x.pool));

                    g.clear(); emit_seam_e1_to_i4_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
                    run_vec(&mut sim, &mut exec, &i4, &mut buf);
                    let i4_y = unpack(&sim.qubits, &lay129.y);
                    record(4, cmp_u256(&i4_y, &exp_lam) | chk_clean(&sim.qubits, &lay129.clean));

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_f18_622(e));
                    let f18_x = scan_exit_622(129, 20);
                    let f18_v = unpack(&sim.qubits, &f18_x.p_lo.iter().chain(f18_x.out.iter()).copied().collect::<Vec<_>>());
                    record(5, cmp_u256(&f18_v, &v1_w1) | chk_clean(&sim.qubits, &f18_x.pool));

                    g.clear(); emit_seam_f18_to_w2_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| walks.emit_w2_622(e));
                    let w2_u1 = unpack(&sim.qubits, &(0..256u16).collect::<Vec<_>>());
                    record(6, cmp_u256(&w2_u1, &exp_dx1) | chk_clean(&sim.qubits, &(493..622u16).collect::<Vec<_>>()));

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_scan_i_622(e));
                    let si_lam = unpack(&sim.qubits, &(256..512u16).collect::<Vec<_>>());
                    record(7, cmp_u256(&si_lam, &exp_lam) | chk_clean(&sim.qubits, &(512..622u16).collect::<Vec<_>>()));

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| emit_mid_u1_to_zdiff_625(e));
                    let exp_lam_top3: Vec<u64> = (493..512).map(|q| sim.qubits[q]).collect();
                    let zdiff_mid = unpack(&sim.qubits, &(0..256u16).collect::<Vec<_>>());
                    g.clear(); emit_seam_mid_to_w3_622(256, &mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| walks.emit_w3_622(e));
                    let r3_w3 = unpack(&sim.qubits, &w.r_lanes[..129]);
                    let v3_w3 = unpack(&sim.qubits, &w.v_lanes);
                    record(8, chk_clean(&sim.qubits, &w.r_lanes[129..]) | sim.qubits[w.h_lane as usize]);

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_scan_bp_622(e));
                    let mut sbp_bad = chk_clean(&sim.qubits, &(129..237u16).chain([499u16]).collect::<Vec<_>>());
                    for (j, &q) in cuts_walkscans_e19::BP_OUT_LANES_626.iter().enumerate() { sbp_bad |= sim.qubits[q as usize] ^ exp_lam_top3[j]; }
                    record(9, sbp_bad);

                    g.clear(); emit_seam_bp_to_i10_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
                    run_vec(&mut sim, &mut exec, &i10, &mut buf);
                    record(10, chk_clean(&sim.qubits, &lay129.clean));

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_e5_622(e));
                    let e5_x = scan_exit_622(129, 20);
                    let e5_v = unpack(&sim.qubits, &e5_x.p_lo.iter().chain(e5_x.out.iter()).copied().collect::<Vec<_>>());
                    record(11, cmp_u256(&e5_v, &v3_w3) | chk_clean(&sim.qubits, &e5_x.pool));

                    g.clear(); emit_seam_e5_to_i12_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
                    run_vec(&mut sim, &mut exec, &i12, &mut buf);
                    let i12_bad = chk_clean(&sim.qubits, &lay127.clean);
                    run_vec(&mut sim, &mut exec, &cneg_i12, &mut buf);
                    record(12, i12_bad);

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_fp17_622(e));
                    let fp17_x = scan_exit_622(127, 18);
                    let fp17_r = unpack(&sim.qubits, &fp17_x.p_lo.iter().chain(fp17_x.out.iter()).copied().collect::<Vec<_>>());
                    record(13, cmp_u256(&fp17_r, &r3_w3) | chk_clean(&sim.qubits, &fp17_x.pool));

                    g.clear(); emit_seam_fp17_to_w4_622(&mut g); run_vec(&mut sim, &mut exec, &g, &mut buf);
                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| walks.emit_w4_622(e));
                    let w4_z = unpack(&sim.qubits, &(0..256u16).collect::<Vec<_>>());
                    record(14, cmp_u256(&w4_z, &zdiff_mid) | chk_clean(&sim.qubits, &(493..622u16).collect::<Vec<_>>()));

                    run_stream(&mut sim, &mut exec, &mut buf, &mut |e| scans.emit_scan_ip_622(e));
                    run_vec(&mut sim, &mut exec, &p15, &mut buf);
                    run_vec(&mut sim, &mut exec, &tail, &mut buf);
                    let gx = unpack(&sim.qubits, &reg_q[0]);
                    let gy = unpack(&sim.qubits, &reg_q[1]);
                    let mut final_bad = 0u64;
                    for s in 0..64 { if gx[s] != pts.expected[base + s].0 || gy[s] != pts.expected[base + s].1 { final_bad |= 1u64 << s; } }
                    record(15, final_bad);

                    let mut is_out = [false; TARGET_WIDTH_622];
                    for b in 0..256 { is_out[reg_q[0][b] as usize] = true; is_out[reg_q[1][b] as usize] = true; }
                    let mut final_anc = 0u64;
                    for q in 0..TARGET_WIDTH_622 { if !is_out[q] { final_anc |= sim.qubits[q]; } }
                    let ph_only = sim.phase & !final_bad;
                    let anc_only = final_anc & !final_bad;
                    eprintln!("[PANEL] batch={bidx:2} final_bad={final_bad:#x} ({}) ph_only={ph_only:#x} anc_only={anc_only:#x} first_fails={:?}",
                        final_bad.count_ones(),
                        first_fail.iter().enumerate().filter(|&(_, &m)| m != 0).map(|(i, &m)| (seg_names[i], m.count_ones())).collect::<Vec<_>>()
                    );
                    (bidx, first_fail, ph_only, anc_only)
                }).expect("spawn panel batch"));
            }
            handles.into_iter().map(|h| h.join().expect("join batch")).collect()
        });

        for (_bidx, ff, ph_only, anc_only) in &results {
            for i in 0..16 { totals[i] += ff[i].count_ones() as usize; }
            ph_only_tot += ph_only.count_ones() as usize;
            anc_only_tot += anc_only.count_ones() as usize;
        }
        let n_shots = n_batches * 64;
        let sum_all: usize = totals.iter().sum();
        eprintln!("\n=== [M] Q622 EVAL_CIRCUIT PANEL ATTRIBUTION ({n_shots} shots = {n_batches} batches) ===");
        for i in 0..16 {
            if totals[i] > 0 {
                eprintln!("  {:<14}: {:3} / {}  (proj/9024 = {:.2})", seg_names[i], totals[i], n_shots, (totals[i] as f64) * 9024.0 / (n_shots as f64));
            }
        }
        eprintln!("  TOTAL_ANY     : {:3} / {}  (proj/9024 = {:.2}) | ph_only={} anc_only={}", sum_all, n_shots, (sum_all as f64) * 9024.0 / (n_shots as f64), ph_only_tot, anc_only_tot);
    }

    /// Targeted 30-second autopsy of the 3 W2 failing shots (235, 599, 1090) and 2 ScanI failing shots (100, 1861).
    #[test]
    #[ignore]
    fn autopsy_q622_w2_and_scani_fails() {
        use crate::sim::SimExecState;
        use alloy_primitives::U256;
        use quantum_ecc::eval_stream::{generate_test_points, pass1_validate_and_hash, NUM_TESTS};
        use std::path::Path;

        let ops_path = std::env::var("Q622_OPS_PATH").unwrap_or_else(|_| "ops.bin".to_string());
        let (_summary, mut xof_eval, _file) =
            pass1_validate_and_hash(Path::new(&ops_path)).expect("pass1 ops.bin");
        let pts = generate_test_points(&mut xof_eval, NUM_TESTS, 32);

        let secp_p = U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap();
        let mod_sub = |a: U256, b: U256| if a >= b { a - b } else { secp_p - (b - a) };
        let mod_mul = |a: U256, b: U256| a.mul_mod(b, secp_p);
        let mod_inv = |mut base: U256| -> U256 {
            let mut exp = secp_p - U256::from(2u64);
            let mut acc = U256::from(1u64);
            while exp > U256::ZERO {
                if exp.bit(0) { acc = acc.mul_mod(base, secp_p); }
                base = base.mul_mod(base, secp_p);
                exp >>= 1;
            }
            acc
        };

        // --- PART 1: Autopsy W2 failing shots {235, 599, 1090} (+ control 0..61) ---
        {
            let fail_shots = [235usize, 599, 1090];
            let mut dxs = [U256::ZERO; 64];
            for (l, &si) in fail_shots.iter().enumerate() {
                dxs[l] = mod_sub(pts.targets[si].0, pts.offsets[si].0);
            }
            for l in 3..64 {
                dxs[l] = mod_sub(pts.targets[l].0, pts.offsets[l].0);
            }
            let w = walk_iface_622();
            let cfg = Prod622WalksSlots::default_prod().cfg;
            let mut xs = xof("q622-w2-autopsy");
            let mut sim = Simulator::new(TARGET_WIDTH_622, 65_535, &mut xs);
            let mut exec = SimExecState::new();
            for l in 0..64 {
                let m = 1u64 << l;
                for i in 0..256 {
                    if dxs[l].bit(i) { sim.qubits[w.r_lanes[i] as usize] |= m; }
                }
            }
            sim.qubits[w.v_lanes[0] as usize] = !0u64;
            let entry = sim.qubits.clone();

            let mut buf = Vec::with_capacity(65_536);
            let run_rows = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, rows: &[Row], buf: &mut Vec<crate::circuit::Op>| {
                for ch in rows.chunks(65_536) {
                    buf.clear();
                    for &r in ch { buf.push(row_to_op(r)); }
                    sim.apply_chunk(exec, buf.iter());
                }
            };
            let mut w1_rows = Vec::new();
            {
                let mut sk = |r| w1_rows.push(r);
                let mut e = walkpair_k5::Emit::streaming(&mut sk, TARGET_WIDTH_622);
                walkpair_k5::emit_w1_asym127_walk_622(&mut e, cfg);
            }
            run_rows(&mut sim, &mut exec, &w1_rows, &mut buf);
            let read_reg = |qs: &[u64], reg: &[u16], l: usize| -> U256 {
                let mut v = U256::ZERO;
                for (i, &q) in reg.iter().enumerate() {
                    if ((qs[q as usize] >> l) & 1) != 0 { v |= U256::from(1u64) << i; }
                }
                v
            };
            for (l, &si) in fail_shots.iter().enumerate() {
                let r1 = read_reg(&sim.qubits, &w.r_lanes[..129], l);
                let v1 = read_reg(&sim.qubits, &w.v_lanes, l);
                let sig = (sim.qubits[w.sig_lane as usize] >> l) & 1;
                // Compute classical half-gcd trace (how many steps / quotients / ctz / bl)
                let mut a = secp_p;
                let mut b = dxs[l];
                let mut t0: i128 = 0;
                let mut t1: i128 = 1;
                let mut steps = 0usize;
                let mut max_q_bits = 0usize;
                let mut last_bl_a = 256usize;
                let mut last_bl_b = 256usize;
                while b.bit_len() > 129 {
                    let q = a / b;
                    let rem = a - q * b;
                    max_q_bits = max_q_bits.max(q.bit_len());
                    last_bl_a = a.bit_len();
                    last_bl_b = b.bit_len();
                    a = b;
                    b = rem;
                    let qi: i128 = q.to::<u128>() as i128;
                    let nt = t0 - qi * t1;
                    t0 = t1;
                    t1 = nt;
                    steps += 1;
                }
                // Also compute t_final = floor((p - |v1|*dx1)/r1) or exact Bezout cofactor!
                let rhs = mod_mul(v1, dxs[l]);
                let lhs = if sig != 0 { mod_sub(U256::ZERO, r1) } else { r1 };
                eprintln!(
                    "[W2_AUTOPSY] shot={si} lane={l}: bl(r1)={} bl(v1)={} sig={} ctz(r1)={} ctz(v1)={} steps={} max_q_bl={} prev_bl=({},{}) r1_hi={:#x} v1_hi={:#x} bez_ok={}",
                    r1.bit_len(), v1.bit_len(), sig, r1.trailing_zeros(), v1.trailing_zeros(),
                    steps, max_q_bits, last_bl_a, last_bl_b,
                    (r1 >> 113usize).to::<u64>(), (v1 >> 111usize).to::<u64>(),
                    lhs == rhs
                );
            }
            // Now run W2_full_core AND check which lanes differ from entry!
            let mut w2_rows = Vec::new();
            {
                let mut sk = |r| w2_rows.push(r);
                let mut e = walkpair_k5::Emit::streaming(&mut sk, TARGET_WIDTH_622);
                walkpair_k5::emit_w2_asym127_full_core_622(&mut e, cfg);
            }
            run_rows(&mut sim, &mut exec, &w2_rows, &mut buf);
            let mut bad_w2 = 0u64;
            for q in 0..TARGET_WIDTH_622 { bad_w2 |= sim.qubits[q] ^ entry[q]; }
            eprintln!("[W2_AUTOPSY] after W2_full_core: bad_mask={bad_w2:#x} (lanes 0..3 = {:#x})", bad_w2 & 7);
            for l in 0..3 {
                let got_r = read_reg(&sim.qubits, &w.r_lanes, l);
                let got_v = read_reg(&sim.qubits, &w.v_lanes, l);
                let got_h = (sim.qubits[w.h_lane as usize] >> l) & 1;
                eprintln!("  lane={l} (shot {}): dx_eq={} got_v={:#x} got_h={} ph={}",
                    fail_shots[l], got_r == dxs[l], got_v, got_h, (sim.phase >> l) & 1);
            }
        }

        // --- PART 2: Autopsy ScanI failing shots {100, 1861} (compare y38 vs y39, top_w=33 vs 32) ---
        {
            let si_shots = [100usize, 1861];
            for (tag, width, y_cl, top_w) in [
                ("Q622_y38_t33", 622usize, 38usize, 33usize),
                ("Q622_y38_t32", 622usize, 38usize, 32usize),
                ("Q623_y39_t33", 623usize, 39usize, 33usize),
            ] {
                let mut xs = xof("q622-scani-autopsy");
                let mut sim = Simulator::new(width, 65_535, &mut xs);
                let mut exec = SimExecState::new();
                for (l, &si) in si_shots.iter().enumerate() {
                    let (xt, yt) = pts.targets[si];
                    let (xo, yo) = pts.offsets[si];
                    let u1 = mod_sub(xt, xo);
                    let lam = mod_mul(mod_sub(yt, yo), mod_inv(u1));
                    let m = 1u64 << l;
                    for b in 0..256 {
                        if xo.bit(b) { sim.bits[b] |= m; }
                        if yo.bit(b) { sim.bits[256 + b] |= m; }
                        if u1.bit(b) { sim.qubits[b] |= m; }
                        if lam.bit(b) { sim.qubits[256 + b] |= m; }
                    }
                }
                let exp_top: Vec<u64> = (493..512).map(|q| sim.qubits[q]).collect();
                let mut buf = Vec::with_capacity(65_536);
                let run_rows = |sim: &mut Simulator<'_, _>, exec: &mut SimExecState, rows: &[Row], buf: &mut Vec<crate::circuit::Op>| {
                    for ch in rows.chunks(65_536) {
                        buf.clear();
                        for &r in ch { buf.push(row_to_op(r)); }
                        sim.apply_chunk(exec, buf.iter());
                    }
                };
                let hmr_w2: Vec<Row> = walkpair_k5::W2_ENTRY_HMR_E19_626.iter().map(|&(q, b)| [12, q, b, NONE]).collect();
                run_rows(&mut sim, &mut exec, &hmr_w2, &mut buf);
                let mut ch = Vec::with_capacity(65_536);
                let mut emit_cb = |r: Row| {
                    ch.push(r);
                    if ch.len() == 65_536 { run_rows(&mut sim, &mut exec, &ch, &mut buf); ch.clear(); }
                };
                if width == 622 {
                    cuts_walkscans_e19::emit_i_622_ex(&mut emit_cb, y_cl, 58, 44, top_w, cuts_walkscans_e19::WsExchangeCfg::PURE_NCT);
                } else {
                    cuts_walkscans_e19::emit_i_623_ex(&mut emit_cb, y_cl, 58, 44, top_w, cuts_walkscans_e19::WsExchangeCfg::PURE_NCT);
                }
                if !ch.is_empty() { run_rows(&mut sim, &mut exec, &ch, &mut buf); }
                let mut bad = 0u64;
                for j in 0..19 { bad |= (sim.qubits[493 + j] ^ exp_top[j]) & 3; }
                let mut anc = 0u64;
                for q in 512..width { anc |= sim.qubits[q] & 3; }
                eprintln!("[SCANI_AUTOPSY] {tag:<14}: bad_2lanes={bad:#x} (shot100={} shot1861={}) anc={anc:#x} ph={:#x}",
                    bad & 1, (bad >> 1) & 1, sim.phase & 3);
            }
        }
    }

    /// Complete 29-segment Route-D2 `Q = 622` (`max_q == 621`, Pure-NCT) whole-circuit 3-Sim verification!
    #[test]
    #[ignore]
    fn verify_whole_circuit_622_3sim_pure_nct() {
        std::thread::Builder::new()
            .name("q622-3sim".into())
            .stack_size(32 << 20)
            .spawn(|| {
                let mut walks = Prod622WalksSlots::default_prod();
                let mut scans = Prod622ScansSlots::default_prod();
                let mut big4 = Prod622Big4Slots;
                verify_whole_circuit_622_3sim_pp(&mut walks, &mut scans, &mut big4, Q623PostCfg::PURE_NCT);
            })
            .expect("spawn q622-3sim")
            .join()
            .expect("q622-3sim panicked");
    }
}
