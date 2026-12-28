//! Kept `Q = 628` core decoders, `AlgebraSink`, and stream report types shared by `Q = 624`.
#![allow(dead_code, unused_imports)]

use super::algebra;
use super::cuts::{self, PieceId};
use super::cuts_big4_wire::{
    self, WireMode, I12_HI_SWAPS, I12_PASS_IN, I12_R_IN, I12_SIGMA, I12_Y_IN, I2_HI_SWAPS,
    I4_HI_SWAPS, I4_PASS_IN, I4_R_IN, I4_SIGMA, I4_Y_IN, ITEM12_OP0_BIT, ITEM12_OP0_QUBIT,
    PATCH5_FULL_RAW_LEN, PATCH5_SEG9_LEN, PATCH5_SEG9_SPLIT,
};
use super::cuts_walks::{WALK2_RAW_END, WALK3_RAW_END, WALK4_RAW_END};
use super::gir;
use super::post_pass::{self, StreamPostStats};
use super::{row_to_op, Row, NONE, TAIL};

const HIST_628: [(usize, usize); 16] = [
    (0, 23_371_274),
    (23_371_274, 308_050_643),
    (0, 0),
    (0, 0),
    (576_918_852, 18),
    (576_918_870, 400_428_080),
    (977_346_950, 18),
    (977_346_968, 311_794_263),
    (1_289_141_231, 1_391_484),
    (1_290_532_715, 283_504_659),
    (0, 0),
    (2_138_127_630, 16),
    (0, 0),
    (0, 0),
    (2_372_173_430, 305_402_772),
    (2_677_576_202, 114_036),
];


pub const PATCH0_OPEN_B768_ROW: usize = 23_347_006;
pub const PATCH15_CLOSE_B768_ROW: usize = 104_465;

/// Read a little-endian `.r8` raw row file verbatim (read-only).
pub fn decode_r8_bytes(bytes: &[u8]) -> Vec<Row> {
    assert_eq!(bytes.len() % 8, 0, "r8 byte length not multiple of 8");
    bytes
        .chunks_exact(8)
        .map(|c| {
            [
                u16::from_le_bytes([c[0], c[1]]),
                u16::from_le_bytes([c[2], c[3]]),
                u16::from_le_bytes([c[4], c[5]]),
                u16::from_le_bytes([c[6], c[7]]),
            ]
        })
        .collect()
}

/// Identity logical-to-physical map on `0..633`.
pub fn identity_map_633() -> [u16; 633] {
    std::array::from_fn(|i| i as u16)
}

/// Logical-to-physical bijection mapping `628..=632 <-> park[0..5]`.
pub fn parking_map_5(park: [u16; 5]) -> [u16; 633] {
    let mut m = identity_map_633();
    for (i, &p) in park.iter().enumerate() {
        let hi = 628 + i as u16;
        assert!(p < 628, "parking lane {} >= 628", p);
        m[hi as usize] = p;
        m[p as usize] = hi;
    }
    m
}

/// Logical-to-physical map produced at `Scan B` (`emit_b`) exit:
/// `494..=498 -> 243..=247`, `628..=632 -> 494..=498`, `243..=247 -> 628..=632`.
pub fn scan_b_exit_map() -> [u16; 633] {
    let mut m = identity_map_633();
    for i in 0..5usize {
        m[494 + i] = (243 + i) as u16;
        m[628 + i] = (494 + i) as u16;
        m[243 + i] = (628 + i) as u16;
    }
    m
}

/// Logical-to-physical map produced at `Scan B'` (`emit_bp`) exit:
/// `494..=498 -> 244..=248`, `628..=632 -> 494..=498`, `244..=248 -> 628..=632`.
pub fn scan_bp_exit_map() -> [u16; 633] {
    let mut m = identity_map_633();
    for i in 0..5usize {
        m[494 + i] = (244 + i) as u16;
        m[628 + i] = (494 + i) as u16;
        m[244 + i] = (628 + i) as u16;
    }
    m
}

/// Logical-to-physical map produced by a list of disjoint transpositions `pairs`.
pub fn swap_pairs_map(pairs: &[(u16, u16)]) -> [u16; 633] {
    let mut m = identity_map_633();
    for &(a, b) in pairs {
        m.swap(a as usize, b as usize);
    }
    m
}

/// Compute and emit minimal `3-CX` SWAP gates strictly within `0..width` that transport every
/// logical label `q` in `live_logicals` from its current physical lane `cur_l2p[q]` to its
/// target physical lane `dst_l2p[q]`. All non-live physical lanes are treated as clean `|0>`
/// workspace and paired greedily (fixed points first, then 2-cycles) to minimize CX count.
pub fn reconcile_live_lanes(
    cur_l2p: &[u16; 633],
    dst_l2p: &[u16; 633],
    live_logicals: &[u16],
    width: usize,
    out: &mut Vec<Row>,
) {
    let mut perm = vec![NONE; width];
    let mut used_dst = vec![false; width];

    for &q in live_logicals {
        let src = cur_l2p[q as usize] as usize;
        let dst = dst_l2p[q as usize];
        assert!(
            src < width && (dst as usize) < width,
            "reconcile_live_lanes: logical {} has out-of-range phys src={} dst={} (width={})",
            q, src, dst, width
        );
        assert_eq!(
            perm[src], NONE,
            "reconcile_live_lanes: duplicate source phys {} for logical {}",
            src, q
        );
        assert!(
            !used_dst[dst as usize],
            "reconcile_live_lanes: duplicate dest phys {} for logical {}",
            dst, q
        );
        perm[src] = dst;
        used_dst[dst as usize] = true;
    }

    // 1. Preserve fixed points on clean lanes (0 swaps).
    for p in 0..width {
        if perm[p] == NONE && !used_dst[p] {
            perm[p] = p as u16;
            used_dst[p] = true;
        }
    }
    // 2. Close clean 2-cycles (e.g. displaced live src -> clean dst: pair dst -> src for 1 swap).
    for s in 0..width {
        let d = perm[s];
        if d != NONE && (d as usize) != s && perm[d as usize] == NONE && !used_dst[s] {
            perm[d as usize] = s as u16;
            used_dst[s] = true;
        }
    }
    // 3. Pair any remaining unassigned clean sources with remaining unassigned clean destinations.
    let rem_src: Vec<usize> = (0..width).filter(|&p| perm[p] == NONE).collect();
    let rem_dst: Vec<u16> = (0..width).filter(|&p| !used_dst[p]).map(|p| p as u16).collect();
    assert_eq!(rem_src.len(), rem_dst.len());
    for (s, d) in rem_src.into_iter().zip(rem_dst.into_iter()) {
        perm[s] = d;
    }

    cuts::emit_perm_swaps(&perm, out);
}

fn live_logicals_item4_entry() -> Vec<u16> {
    let mut v = Vec::with_capacity(495);
    v.extend_from_slice(&I4_R_IN);
    v.extend_from_slice(&I4_Y_IN);
    v.extend_from_slice(&I4_PASS_IN);
    v.push(I4_SIGMA);
    assert_eq!(v.len(), 495);
    v
}

fn live_logicals_item12_entry() -> Vec<u16> {
    let mut v = Vec::with_capacity(497);
    v.extend_from_slice(&I12_R_IN);
    v.extend_from_slice(&I12_Y_IN);
    v.extend_from_slice(&I12_PASS_IN);
    v.push(I12_SIGMA);
    v.push(ITEM12_OP0_QUBIT); // q112 MUST remain live for ITEM 12 op-0 Hmr(112, b11869)!
    assert_eq!(v.len(), 497);
    v
}

fn all_logicals_except(excluded: &[u16]) -> Vec<u16> {
    (0..633u16).filter(|q| !excluded.contains(q)).collect()
}

fn assert_rows_under_width(tag: &str, rows: &[Row], width: usize) {
    for (i, &r) in rows.iter().enumerate() {
        if let Some(q) = cuts::row_max_qubit(r) {
            assert!(
                (q as usize) < width,
                "{}: row {} touches q={} >= width {} (row={:?})",
                tag, i, q, width, r
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Exact 32-segment seam adapters (all <= 628 Q)
// ---------------------------------------------------------------------------

/// `seg00` (`Patch(0)`): `633 Q -> 559 Q` (`clear_patch0_prefix`), verifying open `PushCondition(b768)`.
pub fn transform_patch0_628(rows: &mut [Row]) {
    assert_eq!(rows.len(), 23_371_274, "Patch(0) raw len mismatch");
    assert_eq!(
        rows[PATCH0_OPEN_B768_ROW],
        [15, 768, NONE, NONE],
        "Patch(0) missing outer PushCondition(b768) at row {}",
        PATCH0_OPEN_B768_ROW
    );
    cuts::clear_patch0_prefix(rows);
    assert_rows_under_width("Patch(0)", rows, 559);
}

/// Wave 7.1 compile-time default-on lever: replace `Patch(0)`'s `23,345,978`-op legacy classical precompute
/// (`0..PATCH0_OPEN_B768_ROW`, 0 quantum ops!) with exact `cl.rs v3` Montgomery-trick synthesis (`~5.3M` ops,
/// `-18M` exact FINAL ops at 100% post-pass retention, `max_q = 558`, 0 CCX, 0 failure, Q=620..599 compatible).
pub const LEVER_PATCH0_CL_SYNTH: bool = true;
/// Runtime override (`0` = default/env, `1` = force OFF reproducing exact `23,371,274` parent, `2` = force ON).
pub static PATCH0_CL_SYNTH_OVERRIDE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
/// Fault-injection break controls (`0` = exact, `1` = drop bit 0 from b768 OR, `2` = omit k28 write).
pub static DEV_PATCH0_CL_SYNTH_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[inline]
pub fn patch0_cl_synth_enabled() -> bool {
    match PATCH0_CL_SYNTH_OVERRIDE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => return false,
        2 => return true,
        _ => {}
    }
    match std::env::var("DEV_PATCH0_CL_SYNTH").as_deref() {
        Ok("0") => false,
        Ok("1") => true,
        _ => LEVER_PATCH0_CL_SYNTH,
    }
}

#[inline]
pub fn patch0_cl_synth_break() -> u8 {
    let r = DEV_PATCH0_CL_SYNTH_BREAK.load(std::sync::atomic::Ordering::Relaxed);
    if r != 0 { return r; }
    std::env::var("DEV_PATCH0_CL_SYNTH_BREAK").ok().and_then(|s| s.trim().parse().ok()).unwrap_or(0)
}

/// Replace `Patch(0)` classical prefix `[1028..PATCH0_OPEN_B768_ROW]` with exact `cl.rs v3` synthesis
/// when [`patch0_cl_synth_enabled()`] is true; preserves register declarations and `[PATCH0_OPEN_B768_ROW..]` verbatim!
pub fn compress_patch0_cl_620(rows: &mut Vec<Row>) {
    if !patch0_cl_synth_enabled() {
        return;
    }
    assert_eq!(rows.len(), 23_371_274, "compress_patch0_cl_620 expects raw Patch(0) len");
    assert_eq!(rows[PATCH0_OPEN_B768_ROW], [15, 768, NONE, NONE]);
    let mut hdr_end = 0usize;
    while hdr_end < PATCH0_OPEN_B768_ROW && matches!(rows[hdr_end][0], 1 | 2 | 18) {
        hdr_end += 1;
    }
    let brk = patch0_cl_synth_break();
    let mut out: Vec<Row> = Vec::with_capacity(6_500_000);
    out.extend_from_slice(&rows[..hdr_end]);

    // b768 = OR(b0..512) (1 iff (x, y) != (0, 0)):
    let b768_start = if brk == 1 { 1u16 } else { 0u16 };
    for i in b768_start..512u16 {
        out.push([5, 768, i, NONE]);
    }

    let write_word = |e: &mut Vec<Row>, dst_base: usize, src: &[u16], invert: bool| {
        debug_assert_eq!(src.len(), 256);
        for i in 0..256 {
            let d = (dst_base + i) as u16;
            e.push([3, d, src[i], NONE]);
            if invert { e.push([3, d, NONE, NONE]); }
        }
    };
    let write_xor = |e: &mut Vec<Row>, dst_base: usize, a: &[u16], b: &[u16]| {
        debug_assert_eq!(a.len(), 256);
        debug_assert_eq!(b.len(), 256);
        for i in 0..256 {
            let d = (dst_base + i) as u16;
            e.push([3, d, a[i], NONE]);
            e.push([3, d, b[i], NONE]);
        }
    };

    let mut cl = super::cl::Cl::new(10_000, 65_000);
    let x: Vec<u16> = (0..256u16).collect();
    let y: Vec<u16> = (256..512u16).collect();
    let m0 = cl.next;

    // 1. Direct x/y complements & constants:
    write_word(&mut out, 769 + 13 * 256, &x, true);
    write_word(&mut out, 769 + 30 * 256, &x, true);
    write_word(&mut out, 769 + 32 * 256, &x, true);
    write_word(&mut out, 769 + 15 * 256, &y, true);
    for i in 0..256 {
        out.push([5, (769 + 26 * 256 + i) as u16, NONE, NONE]);
        out.push([5, (769 + 27 * 256 + i) as u16, NONE, NONE]);
    }

    let mut emit_row = |r: Row| out.push(r);
    let two_x = cl.dbl_p(&mut emit_row, &x);
    let two_y = cl.dbl_p(&mut emit_row, &y);
    let neg_2x = cl.negp(&mut emit_row, &two_x);
    let neg_y = cl.negp(&mut emit_row, &y);
    let neg_x = cl.negp(&mut emit_row, &x);
    drop(emit_row);
    write_word(&mut out, 769 + 18 * 256, &neg_2x, true);
    write_word(&mut out, 769 + 19 * 256, &neg_y, true);
    write_word(&mut out, 769 + 33 * 256, &neg_y, true);

    // 2. k28 = (4*y^2 - 2*x)%p, k29 = (2*y*(k28 - x) - y)%p; reuse ty2 = 4*y^2 for l0!
    let m_ty2 = cl.next;
    let ty2 = {
        let mut e = |r: Row| out.push(r);
        let ty2_raw = cl.sqrp(&mut e, &two_y);
        cl.keep(&mut e, m_ty2, &ty2_raw)
    };
    let m_k28 = cl.next;
    {
        let (k28, k29) = {
            let mut e = |r: Row| out.push(r);
            let k28 = cl.addp(&mut e, &ty2, &neg_2x);
            let k28_mx = cl.addp(&mut e, &k28, &neg_x);
            let prod = cl.mulp(&mut e, &two_y, &k28_mx);
            let k29 = cl.addp(&mut e, &prod, &neg_y);
            (k28, k29)
        };
        if brk != 2 {
            write_word(&mut out, 769 + 28 * 256, &k28, false);
        }
        write_word(&mut out, 769 + 24 * 256, &k28, true);
        write_word(&mut out, 769 + 29 * 256, &k29, false);
        write_word(&mut out, 769 + 25 * 256, &k29, true);
        let mut e = |r: Row| out.push(r);
        cl.release(&mut e, m_k28);
    }

    // 3. Montgomery's trick: 1 Cl::inverse on (x * 2*y)
    let m_m = cl.next;
    let inv_x2y = {
        let mut e = |r: Row| out.push(r);
        let x2y = cl.mulp(&mut e, &x, &two_y);
        let inv_raw = cl.inverse(&mut e, &x2y);
        cl.keep(&mut e, m_m, &inv_raw)
    };

    // 4. Branch A: O + P degenerate coordinates (x0, y0)
    let m_a = cl.next;
    {
        let (x0, y0) = {
            let mut e = |r: Row| out.push(r);
            let two_y2 = cl.halve_p(&mut e, &ty2);
            let l0 = cl.mulp(&mut e, &two_y2, &inv_x2y);
            let l0_sq = cl.sqrp(&mut e, &l0);
            let x0 = cl.addp(&mut e, &l0_sq, &neg_x);
            let l0_x0 = cl.mulp(&mut e, &l0, &x0);
            let y0 = cl.negp(&mut e, &l0_x0);
            (x0, y0)
        };
        write_word(&mut out, 512, &y0, true);
        write_word(&mut out, 769 + 5 * 256, &x0, true);
        write_xor(&mut out, 769 + 16 * 256, &x0, &x);
        write_xor(&mut out, 769 + 17 * 256, &y0, &y);
        let mut e = |r: Row| out.push(r);
        cl.release(&mut e, m_a);
    }

    // 5. Branch B: 2*P doubling coordinates (x2, y2, lam - y)
    let m_b = cl.next;
    {
        let (x2, y2, lam_my) = {
            let mut e = |r: Row| out.push(r);
            let inv_2y = cl.mulp(&mut e, &x, &inv_x2y);
            let x_sq = cl.sqrp(&mut e, &x);
            let x_sq3 = cl.mul_small(&mut e, &x_sq, &super::cl::Big::from_u64(3));
            let lam = cl.mulp(&mut e, &x_sq3, &inv_2y);
            let lam_sq = cl.sqrp(&mut e, &lam);
            let x2 = cl.addp(&mut e, &lam_sq, &neg_2x);
            let neg_x2 = cl.negp(&mut e, &x2);
            let dx2 = cl.addp(&mut e, &x, &neg_x2);
            let lam_dx = cl.mulp(&mut e, &lam, &dx2);
            let y2 = cl.addp(&mut e, &lam_dx, &neg_y);
            let lam_my = cl.addp(&mut e, &lam, &neg_y);
            (x2, y2, lam_my)
        };
        write_word(&mut out, 769 + 20 * 256, &x2, true);
        write_word(&mut out, 769 + 21 * 256, &y2, true);
        write_xor(&mut out, 769 + 22 * 256, &neg_2x, &x2);
        write_xor(&mut out, 769 + 23 * 256, &neg_y, &y2);
        write_word(&mut out, 769 + 31 * 256, &lam_my, true);
        write_xor(&mut out, 769 + 35 * 256, &neg_y, &lam_my);
        let mut e = |r: Row| out.push(r);
        cl.release(&mut e, m_b);
    }

    // Clear all Cl scratch >= 10_000 (including carry) back to 0!
    {
        let mut e = |r: Row| out.push(r);
        cl.release(&mut e, m0);
    }
    for cbit in 10_000..m0 {
        out.push([4, cbit as u16, NONE, NONE]);
    }

    // Append verbatim post-b768 quantum suffix (`24,268` rows starting with `[15, 768, NONE, NONE]`):
    out.extend_from_slice(&rows[PATCH0_OPEN_B768_ROW..]);
    *rows = out;
}


/// and `9,474` clears (`b512..=9985`), and strips the `96`-row nonce tail (re-appended once via `post_pass::tail_rows()`).
pub fn prepare_patch15_628(rows: &mut Vec<Row>) {
    assert_eq!(rows.len(), 114_036, "Patch(15) raw len mismatch");
    assert_eq!(
        rows[PATCH15_CLOSE_B768_ROW],
        [16, NONE, NONE, NONE],
        "Patch(15)[104465] PopCondition mismatch"
    );
    let trim = rows.len() - TAIL;
    for &r in &rows[trim..] {
        assert!(r[0] == 6 && r[1] <= 1 && r[2] == NONE, "unexpected Patch(15) tail row {:?}", r);
    }
    rows.truncate(trim);
    assert_rows_under_width("Patch(15)", rows, 548);
}


/// `Patch(7, 9, 14)` to `WALK{2,3,4}_RAW_END` to keep peak RSS strictly `<= 16 GiB`.
pub fn decode_kept_patches_628() -> Vec<Vec<Row>> {
    let mut base: Vec<Row> = super::build_slots_for_hist::<Row>(&HIST_628);
    let g = gir::Girs::open(include_bytes!("data/patch.girs"));
    assert_eq!(g.blocks.len(), HIST_628.len());
    let mut patches: Vec<Vec<Row>> = vec![Vec::new(); HIST_628.len()];
    for b in (0..HIST_628.len()).rev() {
        let (f, n) = HIST_628[b];
        if b == 12 {
            // 100% replaced by ITEM 12 (`wired_12_with_spare`); skip decode completely.
            continue;
        }
        let mut out: Vec<Row> = Vec::new();
        g.decode_hist(b, &base[f..f + n], &mut out);
        match b {
            5 => {
                assert_eq!(out.len(), PATCH5_FULL_RAW_LEN);
                out = out.split_off(PATCH5_SEG9_SPLIT);
            }
            7 => {
                assert_eq!(out.len(), 313_276_417);
                out.truncate(WALK2_RAW_END);
            }
            9 => {
                assert_eq!(out.len(), 247_660_101);
                out.truncate(WALK3_RAW_END);
            }
            14 => {
                assert_eq!(out.len(), 307_322_084);
                out.truncate(WALK4_RAW_END);
            }
            _ => {}
        }
        out.shrink_to_fit();
        patches[b] = out;
        if n > 0 {
            base.truncate(f);
            base.shrink_to_fit();
        }
    }
    drop(base);
    patches
}

/// Low-RSS `Q = 626` patch decoder: decodes ONLY `Patch(0)` (`23.37M` rows) and `Patch(15)` (`114K` rows),
/// skipping all 14 replaced middle patches (`patches[1..=14]`) so peak RSS stays `~3-4 GiB << 12 GiB`!
pub fn decode_patch0_and_patch15_626() -> (Vec<Row>, Vec<Row>) {
    const HIST_P0_P15: [(usize, usize); 2] = [HIST_628[0], HIST_628[15]];
    let mut base: Vec<Row> = super::build_slots_for_hist::<Row>(&HIST_P0_P15);
    let g = gir::Girs::open(include_bytes!("data/patch.girs"));
    assert_eq!(g.blocks.len(), HIST_628.len());
    let mut p15: Vec<Row> = Vec::new();
    let (f15, n15) = HIST_628[15];
    g.decode_hist(15, &base[f15..f15 + n15], &mut p15);
    p15.shrink_to_fit();
    let (f0, n0) = HIST_628[0];
    base.truncate(f0 + n0);
    base.shrink_to_fit();
    let mut p0: Vec<Row> = Vec::new();
    g.decode_hist(0, &base[f0..f0 + n0], &mut p0);
    drop(base);
    p0.shrink_to_fit();
    (p0, p15)
}

/// Per-piece streaming telemetry summary returned by [`stream_circuit_628`].
#[derive(Clone, Debug)]
pub struct PieceStreamMetric {
    pub name: &'static str,
    pub raw_ops: usize,
    pub width_cap: usize,
}

#[derive(Clone, Debug)]
pub struct StreamCircuitReport {
    pub post: StreamPostStats,
    pub pieces: Vec<PieceStreamMetric>,
    pub use_r2_spare: bool,
    pub use_r3_spare: bool,
}


/// qubit IDs, checking exact scope balance via `finish()` before appending the untouched `96`-row tail).
pub struct AlgebraSink<F: FnMut(&[Row])> {
    reduce: Option<algebra::Reduce>,
    buf: Vec<Row>,
    out: Vec<Row>,
    max_width: usize,
    pub max_q: u16,
    pub max_bit: u16,
    sink: F,
}

pub const ALGEBRA_BLOCK: usize = 1 << 18;

impl<F: FnMut(&[Row])> AlgebraSink<F> {
    pub fn new(max_width: usize, sink: F) -> Self {
        Self {
            reduce: None,
            buf: Vec::with_capacity(ALGEBRA_BLOCK),
            out: Vec::with_capacity(ALGEBRA_BLOCK),
            max_width,
            max_q: 0,
            max_bit: 0,
            sink,
        }
    }

    fn flush_block(&mut self) {
        if self.buf.is_empty() {
            return;
        }
        if self.reduce.is_none() {
            let mut reg_q = Vec::with_capacity(512);
            for &[k, _r, t, _] in self.buf.iter().take(2000) {
                if k == 2 {
                    reg_q.push(t as usize);
                }
            }
            assert_eq!(
                reg_q.len(),
                512,
                "AlgebraSink: expected 512 declared qubit register inputs in prefix, got {}",
                reg_q.len()
            );
            self.reduce = Some(algebra::Reduce::new(&reg_q));
        }
        self.reduce.as_mut().unwrap().block(&self.buf, &mut self.out);
        for &r in &self.out {
            if let Some(q) = cuts::row_max_qubit(r) {
                assert!(
                    (q as usize) < self.max_width,
                    "AlgebraSink: emitted qubit {} >= max_width {} (row={:?})",
                    q, self.max_width, r
                );
                if q > self.max_q {
                    self.max_q = q;
                }
            }
            if let Some(b) = post_pass::row_max_bit(r) {
                if b > self.max_bit {
                    self.max_bit = b;
                }
            }
        }
        (self.sink)(&self.out);
        self.buf.clear();
    }

    pub fn push_slice(&mut self, rows: &[Row]) {
        let mut off = 0usize;
        while off < rows.len() {
            let take = (ALGEBRA_BLOCK - self.buf.len()).min(rows.len() - off);
            self.buf.extend_from_slice(&rows[off..off + take]);
            off += take;
            if self.buf.len() == ALGEBRA_BLOCK {
                self.flush_block();
            }
        }
    }

    pub fn finish(mut self) -> (algebra::Stats, u16, u16) {
        self.flush_block();
        let red = self.reduce.expect("AlgebraSink::finish on empty stream");
        red.finish();
        (red.stats, self.max_q, self.max_bit)
    }
}

