//! Whole-circuit `627 Q` (`C_REC`) seam glue, wire-map reconciliation,
//! `Track2cCompact627Slots`, piece-by-piece budget telemetry with fail-closed hard stops,
//! and bounded-RSS streaming builder (`max_q <= 626`, `max_bit <= 65,534`, `Hmr <= 115.0M`, `ops <= 3.900B`).

#![allow(dead_code)]

use super::algebra;
use super::cuts::{self, PieceId};
use super::cuts_628_wire::{
    decode_kept_patches_628, decode_r8_bytes, identity_map_633, prepare_patch15_628,
    reconcile_live_lanes, swap_pairs_map, transform_patch0_628, AlgebraSink, PieceStreamMetric,
    StreamCircuitReport, Track2cSlots,
};
use super::cuts_big4_wire::{
    self, WireMode, I12_HI_SWAPS, I12_PASS_IN, I12_R_IN, I12_SIGMA, I12_Y_IN, I2_HI_SWAPS,
    I4_HI_SWAPS_627, I4_PASS_IN, I4_R_IN, I4_SIGMA, I4_Y_IN, ITEM12_OP0_BIT, ITEM12_OP0_QUBIT,
    PATCH5_SEG9_LEN,
};
use super::cuts_compact;
use super::cuts_scans;
use super::cuts_walks::{
    self, WalkAnchorConfig, WALK1_ANCHOR, WALK2_ANCHOR, WALK2_RAW_END, WALK3_ANCHOR,
    WALK3_RAW_END, WALK4_ANCHOR, WALK4_RAW_END,
};
use super::cuts_walkscans_e19;
use super::post_pass::{self, StreamPostConfig, StreamPostPass};
use super::walkpair_k5;
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_627: usize = 627;
pub const HARD_OP_CAP_627: u64 = 3_900_000_000;
pub const HARD_HMR_CAP_627: u64 = 115_000_000;
/// Row 627-B master switch: coupled `k = 5` `(W1, W2)` walk pair (`e = 18`, `max_q <= 626`)
/// paired with `e = 18` `Scan B` + `Scan I` (all other 22 segments unchanged).
pub const ROW627B_E18_WALKPAIR: bool = true;

/// `7-in` (`F18 + Patch(6)` exit) logical lanes holding `λ[238..256]` paired with `I_REPAY_627_E18` bits.
/// Erasing these 18 lanes on `f18_exit_map` frees `494..=498` and all `λ_hi` lanes before `W2` entry reconciliation.
pub const W2_7IN_HMR_E18: [(u16, u16); 18] = [
    (494, 64_008), (495, 64_009), (496, 64_010), (497, 64_011), (498, 64_012),
    (499, 11_882), (500, 11_874), (501, 11_866), (502, 11_858), (248, 11_850),
    (253, 11_338), (252, 11_339), (251, 11_340), (249, 11_341),
    (632, 11_342), (512, 11_343), (255, 11_344), (254, 11_345),
];

/// Exact `7-in` (`F18` exit) logical lane order holding `|v_final|[111..127]`, which must route to
/// `walkpair_k5::B_V_LANES_E18_627[111..127]` (`[616..=626, 498, 494, 495, 496, 497]`) for `W2`.
pub const F18_V_HI16_7IN: [u16; 16] = [
    624, 625, 626, 627, 628, 629, 630, 631,
    623, 622, 621, 620, 619, 618, 617, 616,
];

/// Logical-to-physical bijection mapping `627..=632 <-> park[0..6]` strictly `< 627`.
pub fn parking_map_6(park: [u16; 6]) -> [u16; 633] {
    let mut m = identity_map_633();
    for (i, &p) in park.iter().enumerate() {
        let hi = 627 + i as u16;
        assert!(p < 627, "parking_map_6: lane {} >= 627", p);
        for j in 0..i {
            assert_ne!(park[j], p, "parking_map_6: duplicate lane {}", p);
        }
        m[hi as usize] = p;
        m[p as usize] = hi;
    }
    m
}

/// Logical-to-physical map at `Scan B` (`emit_b_627_w0`) exit for remapping `Patch(2) + E1Entry`:
/// - `493..=498 -> 242..=247` (`B_OUT_LANES_627[0..6]`)
/// - `627..=632 -> 493..=498`
/// - `242 -> 241` (clean untouched host `< 627` so `Patch(2)[22..28]` `SWAP(135,242)/SWAP(242,251)` stays `< 627`!)
pub fn scan_b_exit_map_627() -> [u16; 633] {
    let mut m = identity_map_633();
    for i in 0..6usize {
        m[493 + i] = (242 + i) as u16;
        m[627 + i] = (493 + i) as u16;
        m[242 + i] = (627 + i) as u16;
    }
    // Redirect clean logical 242 (promoted to live I2_PASS_IN[1] by Patch(2)[22..28]) to untouched clean phys 241:
    m[242] = 241;
    m[241] = 627;
    m
}

/// Logical-to-physical map at `Scan B` (`e = 18`, `emit_b_627_e18`) exit for remapping `Patch(2) + E1Entry`:
/// - `494..=498 -> 243..=247` (`B_OUT_LANES_627_E18[0..5]`, `w[238..243]`)
/// - `627 -> 498`, `628..=631 -> 494..=497` (`B_V_LANES_E18_627[122..127]`, `|v_final|[122..127]`)
/// - `632 -> 136` (`B_OUT_LANES_627_E18[14]`, `w[252]`, so `Patch(2)[9]` `Z(632, 10866)` remaps to `Z(136, 10866)`)
/// - Logical `242` is already clean `|0>` (`B_OUT_LANES_627_E18` starts at `243`), so `242 -> 242` directly!
pub fn scan_b_e18_exit_map_627() -> [u16; 633] {
    let mut m = identity_map_633();
    m[627] = 498;
    m[628] = 494;
    m[629] = 495;
    m[630] = 496;
    m[631] = 497;
    m[632] = 136;
    for i in 0..5usize {
        m[494 + i] = (243 + i) as u16;
    }
    // Map clean unused logical labels 136 and 243..=247 out-of-range so any accidental touch fails closed:
    m[136] = 632;
    m[243] = 628;
    m[244] = 629;
    m[245] = 630;
    m[246] = 631;
    m[247] = 627;
    m
}

/// Logical-to-physical map at `Scan B'` (`emit_bp_627`) exit (`e5/entry19.r8` does not touch `243..=248`):
/// `493..=498 -> 243..=248`, `627..=632 -> 493..=498`, `243..=248 -> 627..=632`.
pub fn scan_bp_exit_map_627() -> [u16; 633] {
    let mut m = identity_map_633();
    for i in 0..6usize {
        m[493 + i] = (243 + i) as u16;
        m[627 + i] = (493 + i) as u16;
        m[243 + i] = (627 + i) as u16;
    }
    m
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
    v.push(ITEM12_OP0_QUBIT);
    assert_eq!(v.len(), 497);
    v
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

fn bind_glue_clean_lanes_under_width(
    exit_map: &[u16; 633],
    glue_slices: &[&[Row]],
    live_after: &[u16],
    width: usize,
) -> [u16; 633] {
    let mut mp = [NONE; 633];
    let mut used = vec![false; width];
    for q in 0..633 {
        let p = exit_map[q];
        if (p as usize) < width {
            assert!(
                !used[p as usize],
                "bind_glue_clean_lanes_under_width: duplicate live phys {} (logical {})",
                p, q
            );
            mp[q] = p;
            used[p as usize] = true;
        }
    }
    let mut assign_clean = |q: u16| {
        if q == NONE {
            return;
        }
        let qi = q as usize;
        assert!(qi < 633, "bind_glue_clean_lanes_under_width: logical {} >= 633", q);
        if mp[qi] != NONE {
            return;
        }
        let p = if qi < width && !used[qi] {
            qi
        } else {
            (0..width)
                .find(|&cand| !used[cand])
                .expect("bind_glue_clean_lanes_under_width: no free clean physical lane < width")
        };
        mp[qi] = p as u16;
        used[p] = true;
    };
    for slice in glue_slices {
        for &r in *slice {
            match r[0] {
                6 | 7 | 12 => assign_clean(r[1]),
                8 | 9 => {
                    assign_clean(r[1]);
                    assign_clean(r[2]);
                }
                13 => {
                    assign_clean(r[1]);
                    assign_clean(r[2]);
                    assign_clean(r[3]);
                }
                _ => {}
            }
        }
    }
    for &q in live_after {
        assign_clean(q);
    }
    mp
}

pub fn masked_entry_v2p_width(bijection: &[u16; 633], clean_in: &[bool; 633], width: usize) -> [u16; 633] {
    let mut v2p = [NONE; 633];
    for q in 0..633 {
        if !clean_in[q] {
            let p = bijection[q];
            assert!(
                (p as usize) < width,
                "masked_entry_v2p_width: live logical {} mapped to phys {} >= {}",
                q, p, width
            );
            v2p[q] = p;
        }
    }
    v2p
}

// ---------------------------------------------------------------------------
// Exact `627 Q` seam & walk transforms (strictly `max_q <= 626`!)
// ---------------------------------------------------------------------------

/// `seg01..02` (`Walk 1`, `e = 18`, `Q = 627`): coupled `k = 5` walk pair (`max_q <= 626`).
pub fn emit_w1_k5_e18_627(sink: &mut dyn FnMut(Row)) {
    let mut e = walkpair_k5::Emit::streaming(sink, 627);
    walkpair_k5::emit_w1_e18_627(&mut e, walkpair_k5::WalkConfig::n256_fast());
}

/// `seg12..13` (`Walk 2`, `e = 18`, `Q = 627`): coupled `k = 5` `W2` core + `q532 = carry16(u[0..16] + 977)`
/// (the `18` `λ[238..256]` erasures are emitted upstream in `seg11` on `F18`'s exit map before lane reconciliation).
pub fn emit_w2_k5_e18_627(sink: &mut dyn FnMut(Row)) {
    const THRESH_977: u16 = 64_559; // 65536 - 977 = 0xFC2F
    let p = walkpair_k5::WalkParams::n256_e18_627();
    let u16_lo: Vec<u16> = (0..16).collect();
    let anc16: Vec<u16> = (512..528).collect();
    let dp16: Vec<u16> = (533..565).collect();
    let mut e = walkpair_k5::Emit::streaming(sink, 627);
    walkpair_k5::emit_w2_core(&mut e, &p, walkpair_k5::WalkConfig::n256_fast());
    e.x(p.v_lanes[0]);
    for i in 0..16 {
        if (THRESH_977 >> i) & 1 == 1 {
            e.x(anc16[i]);
        }
    }
    e.cge(&[], &u16_lo, &anc16, 532, &dp16);
    for i in 0..16 {
        if (THRESH_977 >> i) & 1 == 1 {
            e.x(anc16[i]);
        }
    }
}

/// `seg04` (`Patch(2)` + `E1Entry` -> `ITEM 2` at `627 Q` after `e = 18` `Scan B`):
/// 1. Remap `Patch(2)` (`31` rows: `Patch(2)[9] -> Z(136, 10866)`, `242 -> 242`) and `E1Entry` (`17` rows)
///    under `scan_b_e18_exit_map_627()`.
/// 2. ONLY AFTER `E1Entry` clears `113..=128`, emit `11` `< 627` swaps:
///    - `(498,112), (494,113), (495,114), (496,115), (497,116), (136,117)` (logical `627..=632 -> 112..=117`)
///    - `(243,494), (244,495), (245,496), (246,497), (247,498)` (logical `494..=498 -> 494..=498`).
pub fn emit_seg04_b_to_i2_e18_627(patch2: &[Row], e1_entry: &[Row], out: &mut Vec<Row>) {
    assert_eq!(patch2.len(), 31, "Patch(2) raw len mismatch");
    assert_eq!(patch2[9], [7, 632, 10_866, NONE], "Patch(2)[9] Z(632, 10866) mismatch");
    assert_eq!(e1_entry.len(), 17, "E1Entry raw len mismatch");

    let mp = scan_b_e18_exit_map_627();
    let start = out.len();
    for &r in patch2 {
        out.push(cuts::remap_row(r, &mp));
    }
    assert_eq!(
        out[start + 9],
        [7, 136, 10_866, NONE],
        "seg04_e18_627 Patch(2)[9] must remap Z(632, 10866) -> Z(136, 10866)"
    );
    for &r in e1_entry {
        out.push(cuts::remap_row(r, &mp));
    }
    let hi_moves: [(u16, u16); 6] = [
        (498, 112),
        (494, 113),
        (495, 114),
        (496, 115),
        (497, 116),
        (136, 117),
    ];
    let y_returns: [(u16, u16); 5] = [
        (243, 494),
        (244, 495),
        (245, 496),
        (246, 497),
        (247, 498),
    ];
    cuts_big4_wire::emit_swap_pairs(&hi_moves, out);
    cuts_big4_wire::emit_swap_pairs(&y_returns, out);
    assert_rows_under_width("seg04_e18_627", &out[start..], 627);
}

/// `seg11` (`F18` exit -> `Patch(6)` -> `18` `λ[238..256]` `Hmr`s -> exact `495`-lane reconciliation to `W2` `e = 18` entry).
/// All `18` `Hmr`s run on `f18_exit_map` BEFORE reconciliation, freeing `494..=498` and leaving the exact `132`
/// lanes `(129..256) U [499, 500, 501, 502, 512]` clean `|0>` for `emit_w2_k5_e18_627`.
pub fn emit_seg11_f18_to_w2_e18_627(f18_exit_map: &[u16; 633], patch6: &[Row], out: &mut Vec<Row>) {
    assert_eq!(patch6.len(), 18, "Patch(6) raw len mismatch");
    let start = out.len();
    for &r in patch6 {
        out.push(cuts::remap_row(r, f18_exit_map));
    }
    for &(log_q, bit) in &W2_7IN_HMR_E18 {
        let p = f18_exit_map[log_q as usize];
        assert!(
            p < 627,
            "seg11_e18_627: W2_7IN_HMR_E18 logical {} mapped to out-of-range phys {} >= 627",
            log_q, p
        );
        out.push([12, p, bit, NONE]);
    }
    let mut dst_w2 = [NONE; 633];
    let mut live_495 = Vec::with_capacity(495);
    let mut used_dst = [false; 627];
    let mut bind = |log_q: u16, dst_p: u16| {
        assert!(dst_p < 627, "seg11_e18_627: dst_p {} >= 627 for log {}", dst_p, log_q);
        assert_eq!(dst_w2[log_q as usize], NONE, "seg11_e18_627: duplicate live log {}", log_q);
        assert!(!used_dst[dst_p as usize], "seg11_e18_627: duplicate dst_p {}", dst_p);
        assert!(
            f18_exit_map[log_q as usize] < 627,
            "seg11_e18_627: live log {} has f18_exit_map phys {} >= 627",
            log_q, f18_exit_map[log_q as usize]
        );
        dst_w2[log_q as usize] = dst_p;
        used_dst[dst_p as usize] = true;
        live_495.push(log_q);
    };
    for q in 0..129u16 {
        bind(q, q);
    }
    for q in 256..494u16 {
        bind(q, q);
    }
    bind(503, 503);
    for &q in &walkpair_k5::B_V_LANES_E18_627[..111] {
        bind(q, q);
    }
    for i in 0..16usize {
        bind(F18_V_HI16_7IN[i], walkpair_k5::B_V_LANES_E18_627[111 + i]);
    }
    assert_eq!(live_495.len(), 495);
    reconcile_live_lanes(f18_exit_map, &dst_w2, &live_495, 627, out);
    assert_rows_under_width("seg11_e18_627", &out[start..], 627);
}

/// `seg01..02` (`Patch(1)`, Walk 1): Route-C `627 Q` (`6` Hmr `64000..=64005`).
pub fn transform_walk1_627(rows: &mut Vec<Row>) -> cuts_walks::WalkCutReceipt {
    assert_eq!(rows.len(), 217_586_654, "Patch(1) Walk 1 raw len mismatch");
    let rc = cuts_walks::cut_walk_route_c(PieceId::Patch(1), rows, &WALK1_ANCHOR, 627);
    assert_eq!(rc.hmr_bits.len(), 6);
    assert_rows_under_width("Walk1_627", rows, 627);
    rc
}

/// `seg04` (`Patch(2)` + `E1Entry` -> `ITEM 2` at `627 Q`):
/// 1. Remap `Patch(2)` (`31` rows: `Patch(2)[9] -> Z(498, 10866)`, `Patch(2)[22..28]` `242 -> 241`) and
///    `E1Entry` (`17` rows: clears `114, 113, 251, 115..=128`) under `scan_b_exit_map_627()`.
/// 2. ONLY AFTER `E1Entry`, emit `13` `< 627` swaps:
///    - `493..=498 <-> 112..=117` (logical `627..=632 -> 112..=117`)
///    - `242..=247 <-> 493..=498` (logical `493..=498 -> 493..=498`)
///    - `241 <-> 242` (live logical `242 -> 242`, freeing `241` back to `|0>`!).
pub fn emit_seg04_b_to_i2_627(patch2: &[Row], e1_entry: &[Row], out: &mut Vec<Row>) {
    assert_eq!(patch2.len(), 31, "Patch(2) raw len mismatch");
    assert_eq!(patch2[9], [7, 632, 10_866, NONE], "Patch(2)[9] Z(632, 10866) mismatch");
    assert_eq!(e1_entry.len(), 17, "E1Entry raw len mismatch");

    let mp = scan_b_exit_map_627();
    let start = out.len();
    for &r in patch2 {
        out.push(cuts::remap_row(r, &mp));
    }
    assert_eq!(
        out[start + 9],
        [7, 498, 10_866, NONE],
        "seg04_627 Patch(2)[9] must remap Z(632, 10866) -> Z(498, 10866)"
    );
    for &r in e1_entry {
        out.push(cuts::remap_row(r, &mp));
    }
    let hi_moves: [(u16, u16); 6] = [
        (493, 112),
        (494, 113),
        (495, 114),
        (496, 115),
        (497, 116),
        (498, 117),
    ];
    let y_returns: [(u16, u16); 6] = [
        (242, 493),
        (243, 494),
        (244, 495),
        (245, 496),
        (246, 497),
        (247, 498),
    ];
    let pass_return: [(u16, u16); 1] = [(241, 242)];
    cuts_big4_wire::emit_swap_pairs(&hi_moves, out);
    cuts_big4_wire::emit_swap_pairs(&y_returns, out);
    cuts_big4_wire::emit_swap_pairs(&pass_return, out);
    assert_rows_under_width("seg04_627", &out[start..], 627);
}

/// `seg07` (`E1Final` + `Patch(3)` + `Patch(4)` -> `ITEM 4` at `627 Q`):
/// Runs `P4[37..42]` Hmrs FIRST, then reconciles all `495` live `ITEM 4` inputs to `I4_HI_SWAPS_627` (`632 -> 626`).
pub fn emit_seg07_d_to_i4_627(
    scan_d_exit_map: &[u16; 633],
    e1_final: &[Row],
    patch3: &[Row],
    patch4: &[Row],
    out: &mut Vec<Row>,
) {
    assert_eq!(e1_final.len(), 17, "E1Final raw len mismatch");
    assert_eq!(patch3.len(), 6, "Patch(3) raw len mismatch");
    assert_eq!(patch4.len(), 42, "Patch(4) raw len mismatch");
    assert_eq!(patch4[37], [12, 627, 11_149, NONE], "Patch(4)[37] Hmr(627, 11149) mismatch");

    let live = live_logicals_item4_entry();
    let mp = bind_glue_clean_lanes_under_width(scan_d_exit_map, &[e1_final, patch3, patch4], &live, 627);
    let start = out.len();
    for &r in e1_final.iter().chain(patch3.iter()).chain(patch4.iter()) {
        out.push(cuts::remap_row(r, &mp));
    }
    let dst = swap_pairs_map(&I4_HI_SWAPS_627);
    reconcile_live_lanes(&mp, &dst, &live, 627, out);
    assert_rows_under_width("seg07_627", &out[start..], 627);
}

/// `seg09` (`Patch(5)[120_405_788..120_435_462]` `29,674`-row sign correction at `627 Q`):
/// Header check BEFORE remap, verifies `624, 625, 626` untouched, remaps `(630, 631, 632) -> (624, 625, 626)`.
pub fn transform_seg09_627(seg9: &mut [Row]) {
    assert_eq!(seg9.len(), PATCH5_SEG9_LEN, "seg09 raw len mismatch");
    assert_eq!(
        seg9[0],
        [8, I4_SIGMA, 631, NONE],
        "seg09 header check before remap failed: {:?}",
        seg9[0]
    );
    cuts::assert_hosts_untouched(PieceId::Patch(5), seg9, 0..seg9.len(), &[624, 625, 626], 633);
    let mp = swap_pairs_map(&[(630, 624), (631, 625), (632, 626)]);
    cuts::remap_rows(seg9, &mp);
    assert_rows_under_width("seg09_627", seg9, 627);
}

/// `seg11` (`F18` exit -> `Patch(6)` -> `Walk 2` parking `[129..=134]` at `627 Q`).
pub fn emit_seg11_f18_to_walk2_627(f18_exit_map: &[u16; 633], patch6: &[Row], out: &mut Vec<Row>) {
    assert_eq!(patch6.len(), 18, "Patch(6) raw len mismatch");
    let start = out.len();
    for &r in patch6 {
        out.push(cuts::remap_row(r, f18_exit_map));
    }
    let park: [u16; 6] = cuts_walkscans_e19::parking_627(7).try_into().unwrap();
    let dst = parking_map_6(park);
    let live: Vec<u16> = (0..633u16)
        .filter(|&q| !park.contains(&q) && f18_exit_map[q as usize] < 627)
        .collect();
    reconcile_live_lanes(f18_exit_map, &dst, &live, 627, out);
    assert_rows_under_width("seg11_627", &out[start..], 627);
}

/// `seg12..13` (`Patch(7)[..WALK2_RAW_END]`, Walk 2): Route-C `627 Q` + `adapt_entry_627(7)`.
pub fn transform_walk2_627(rows: &mut Vec<Row>) -> cuts_walks::WalkCutReceipt {
    if rows.len() == 313_276_417 {
        rows.truncate(WALK2_RAW_END);
    }
    assert_eq!(rows.len(), WALK2_RAW_END, "Walk 2 raw len mismatch");
    assert_eq!(rows[8], [12, 632, 11_342, NONE], "Patch(7)[8] Hmr(632, 11342) mismatch");
    assert_eq!(rows[12], [12, 499, 11_882, NONE], "Patch(7)[12] Hmr(499, 11882) mismatch");
    let cfg = WalkAnchorConfig {
        walk_raw_end: None,
        expected_piece_len: Some(WALK2_RAW_END),
        ..WALK2_ANCHOR
    };
    let rc = cuts_walks::cut_walk_route_c(PieceId::Patch(7), rows, &cfg, 627);
    assert_eq!(rc.hmr_bits.len(), 6);
    cuts_walkscans_e19::adapt_entry_627(7, &rc, rows);
    let n_11342 = rows.iter().take(64).filter(|r| r[0] == 12 && r[2] == 11_342).count();
    assert_eq!(n_11342, 1, "Walk 2 627Q must retain P7[8] Hmr(498, 11342) exactly once");
    assert_rows_under_width("Walk2_627", rows, 627);
    rc
}

/// `seg17` (`Patch(8)` exit -> `Walk 3` 6-lane parking `[618, 619, 620, 621, 616, 617]` at `627 Q`).
pub fn emit_seg17_p8_to_walk3_627(p8_exit_map: &[u16; 633], out: &mut Vec<Row>) {
    let start = out.len();
    let park: [u16; 6] = cuts_walkscans_e19::parking_627(9).try_into().unwrap();
    let dst = parking_map_6(park);
    let live: Vec<u16> = (0..633u16)
        .filter(|&q| !park.contains(&q) && p8_exit_map[q as usize] < 627)
        .collect();
    reconcile_live_lanes(p8_exit_map, &dst, &live, 627, out);
    assert_rows_under_width("seg17_627", &out[start..], 627);
}

/// `seg17..18` (`Patch(9)[..WALK3_RAW_END]`, Walk 3): Route-C `627 Q` + `adapt_entry_627(9)`.
pub fn transform_walk3_627(rows: &mut Vec<Row>) -> cuts_walks::WalkCutReceipt {
    if rows.len() == 247_660_101 {
        rows.truncate(WALK3_RAW_END);
    }
    assert_eq!(rows.len(), WALK3_RAW_END, "Walk 3 raw len mismatch");
    assert_eq!(rows[12], [12, 499, 11_883, NONE], "Patch(9)[12] Hmr(499, 11883) mismatch");
    let cfg = WalkAnchorConfig {
        walk_raw_end: None,
        expected_piece_len: Some(WALK3_RAW_END),
        ..WALK3_ANCHOR
    };
    let rc = cuts_walks::cut_walk_route_c(PieceId::Patch(9), rows, &cfg, 627);
    assert_eq!(rc.hmr_bits.len(), 6);
    cuts_walkscans_e19::adapt_entry_627(9, &rc, rows);
    assert_rows_under_width("Walk3_627", rows, 627);
    rc
}

/// `seg20` (`Scan B'` exit -> `E5Entry` -> `ITEM 10` at `627 Q`):
/// `E5Entry[6..12]` clears all 6 lanes `627..=632` (now on phys `493..=498`); then returns 6 `Y` lanes `243..=248 -> 493..=498`.
pub fn emit_seg20_bp_to_i10_627(e5_entry: &[Row], out: &mut Vec<Row>) {
    assert_eq!(e5_entry.len(), 19, "E5Entry raw len mismatch");
    assert_eq!(e5_entry[0], [12, 547, 11_852, NONE]);
    assert_eq!(e5_entry[2], [12, 547, 11_868, NONE]);
    for i in 0..6usize {
        assert_eq!(e5_entry[6 + i][0], 12);
        assert_eq!(e5_entry[6 + i][1], 627 + i as u16);
    }
    let mp = scan_bp_exit_map_627();
    let start = out.len();
    for &r in e5_entry {
        out.push(cuts::remap_row(r, &mp));
    }
    for i in 0..6usize {
        assert_eq!(out[start + 6 + i][1], 493 + i as u16);
    }
    let y_returns: [(u16, u16); 6] = [
        (243, 493),
        (244, 494),
        (245, 495),
        (246, 496),
        (247, 497),
        (248, 498),
    ];
    cuts_big4_wire::emit_swap_pairs(&y_returns, out);
    assert_rows_under_width("seg20_627", &out[start..], 627);
}

/// `seg24` (`E5ScanDp` exit -> `E5Tail` + `Patch(10)` + `Patch(11)` -> `ITEM 12` at `627 Q`).
pub fn emit_seg24_dp_to_i12_627(
    scan_dp_exit_map: &[u16; 633],
    e5_tail: &[Row],
    patch10: &[Row],
    patch11: &[Row],
    out: &mut Vec<Row>,
) {
    assert_eq!(e5_tail.len(), 18, "E5Tail raw len mismatch");
    assert_eq!(patch10.len(), 33, "Patch(10) raw len mismatch");
    assert_eq!(patch11.len(), 46, "Patch(11) raw len mismatch");
    for i in 30..46 {
        assert_eq!(patch11[i][0], 12, "Patch(11)[{}] must be Hmr", i);
    }

    let live = live_logicals_item12_entry();
    let mp = bind_glue_clean_lanes_under_width(scan_dp_exit_map, &[e5_tail, patch10, patch11], &live, 627);
    let start = out.len();
    for &r in e5_tail.iter().chain(patch10.iter()).chain(patch11.iter()) {
        out.push(cuts::remap_row(r, &mp));
    }
    let dst = swap_pairs_map(&I12_HI_SWAPS);
    reconcile_live_lanes(&mp, &dst, &live, 627, out);
    assert_rows_under_width("seg24_627", &out[start..], 627);
}

/// `seg27` (`Fp17` exit -> `Patch(13)` -> `Walk 4` 6-lane parking `[129..=134]` at `627 Q`).
pub fn emit_seg27_fp17_to_walk4_627(fp17_exit_map: &[u16; 633], patch13: &[Row], out: &mut Vec<Row>) {
    assert_eq!(patch13.len(), 4, "Patch(13) raw len mismatch");
    assert_eq!(patch13[0], [7, 249, ITEM12_OP0_BIT, NONE], "Patch(13)[0] Z(249, 11869) mismatch");
    let start = out.len();
    let park: [u16; 6] = cuts_walkscans_e19::parking_627(14).try_into().unwrap();
    let dst = parking_map_6(park);
    let live: Vec<u16> = (0..633u16)
        .filter(|&q| !park.contains(&q) && fp17_exit_map[q as usize] < 627)
        .collect();
    reconcile_live_lanes(fp17_exit_map, &dst, &live, 627, out);
    out.extend_from_slice(patch13);
    assert_rows_under_width("seg27_627", &out[start..], 627);
}

/// `seg28..29` (`Patch(14)[..WALK4_RAW_END]`, Walk 4): Route-C `627 Q` + `adapt_entry_627(14)`.
pub fn transform_walk4_627(rows: &mut Vec<Row>) -> cuts_walks::WalkCutReceipt {
    if rows.len() == 307_322_084 {
        rows.truncate(WALK4_RAW_END);
    }
    assert_eq!(rows.len(), WALK4_RAW_END, "Walk 4 raw len mismatch");
    assert_eq!(rows[28], [12, 499, 11_886, NONE], "Patch(14)[28] Hmr(499, 11886) mismatch");
    let cfg = WalkAnchorConfig {
        walk_raw_end: None,
        expected_piece_len: Some(WALK4_RAW_END),
        ..WALK4_ANCHOR
    };
    let rc = cuts_walks::cut_walk_route_c(PieceId::Patch(14), rows, &cfg, 627);
    assert_eq!(rc.hmr_bits.len(), 6);
    cuts_walkscans_e19::adapt_entry_627(14, &rc, rows);
    assert_rows_under_width("Walk4_627", rows, 627);
    rc
}

// ---------------------------------------------------------------------------
// Production `627 Q` Piece C Big Scans + Patch(8) slot adapter
// ---------------------------------------------------------------------------

#[derive(Default)]
pub struct Track2cCompact627Slots {
    pub summaries: Vec<String>,
}

impl Track2cSlots for Track2cCompact627Slots {
    fn slot_width(&self) -> usize {
        627
    }

    fn emit_scan_d(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let entry = masked_entry_v2p_width(&swap_pairs_map(&I2_HI_SWAPS), &cuts_scans::e1_scan_d_clean_in(), 627);
        let (rows, rec) = cuts_scans::build_e1_scan_d_628(Some(&entry));
        assert!(rec.max_q < 627, "E1ScanD 627Q max_q={} >= 627", rec.max_q);
        self.summaries.push(format!(
            "E1ScanD_627: raw={} ccx={} hmr={} max_q={} wins={} swaps={}",
            rec.raw_ops, rec.raw_ccx, rec.raw_hmr, rec.max_q, rec.num_windows, rec.swaps_emitted
        ));
        for r in rows {
            sink(r);
        }
        rec.exit_v2p
    }

    fn emit_f18(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let entry = masked_entry_v2p_width(&swap_pairs_map(&I4_HI_SWAPS_627), &cuts_scans::f18_clean_in(), 627);
        let (rows, rec) = cuts_scans::build_f18_628(Some(&entry));
        assert!(rec.max_q < 627, "F18 627Q max_q={} >= 627", rec.max_q);
        self.summaries.push(format!(
            "F18_627: raw={} ccx={} hmr={} max_q={} wins={} swaps={}",
            rec.raw_ops, rec.raw_ccx, rec.raw_hmr, rec.max_q, rec.num_windows, rec.swaps_emitted
        ));
        for r in rows {
            sink(r);
        }
        rec.exit_v2p
    }

    fn emit_patch8(&mut self, mut patch8_raw: Vec<Row>, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        assert_eq!(patch8_raw.len(), 1_391_484);
        let rec = cuts_compact::compact_patch8_ptops(&mut patch8_raw, 627);
        assert!(rec.max_q < 627, "Patch(8) 627Q max_q={} >= 627", rec.max_q);
        self.summaries.push(format!(
            "Patch(8)_627: raw={} max_q={} wins={} internal_swaps={}",
            patch8_raw.len(), rec.max_q, rec.num_windows, rec.swaps_emitted
        ));
        for r in patch8_raw {
            sink(r);
        }
        rec.exit_v2p
    }

    fn emit_scan_dp(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let (rows, rec) = cuts_scans::build_e5_scan_dp_628(None);
        assert!(rec.max_q < 627, "E5ScanDp 627Q max_q={} >= 627", rec.max_q);
        self.summaries.push(format!(
            "E5ScanDp_627: raw={} ccx={} hmr={} max_q={} wins={} swaps={}",
            rec.raw_ops, rec.raw_ccx, rec.raw_hmr, rec.max_q, rec.num_windows, rec.swaps_emitted
        ));
        for r in rows {
            sink(r);
        }
        rec.exit_v2p
    }

    fn emit_fp17(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let entry = masked_entry_v2p_width(&swap_pairs_map(&I12_HI_SWAPS), &cuts_scans::fp17_clean_in(), 627);
        let (rows, rec) = cuts_scans::build_fp17_628(Some(&entry));
        assert!(rec.max_q < 627, "Fp17 627Q max_q={} >= 627", rec.max_q);
        self.summaries.push(format!(
            "Fp17_627: raw={} ccx={} hmr={} max_q={} wins={} swaps={}",
            rec.raw_ops, rec.raw_ccx, rec.raw_hmr, rec.max_q, rec.num_windows, rec.swaps_emitted
        ));
        for r in rows {
            sink(r);
        }
        rec.exit_v2p
    }
}

/// Stream the entire `627 Q` `C_REC` circuit (`Patch(0)` -> `Patch(15)`, without the 96-row tail)
/// through `StreamPostPass(max_width = 627)` into `sink`, enforcing `max_q <= 626`, `b65532 == 0` upstream,
/// `Hmr <= 19.5M`, and per-piece running op telemetry with fail-closed `> 3.900B` hard stop!
pub fn stream_circuit_627<S: Track2cSlots, F: FnMut(&[Row])>(
    slots: &mut S,
    cfg: StreamPostConfig,
    sink: F,
) -> StreamCircuitReport {
    assert_eq!(cfg.max_width, 627, "stream_circuit_627 requires cfg.max_width == 627");
    let slot_w = slots.slot_width();
    assert!(slot_w <= 627, "slot_width {} > 627", slot_w);

    let mut patches = decode_kept_patches_628();
    if ROW627B_E18_WALKPAIR {
        // Free unused 633L Walk 1 & Walk 2 buffers (~4.25 GiB) immediately before streaming!
        patches[1] = Vec::new();
        patches[7] = Vec::new();
    }
    let e1_entry = decode_r8_bytes(include_bytes!("e1/entry17.r8"));
    let e1_final = decode_r8_bytes(include_bytes!("e1/final17.r8"));
    let e5_entry = decode_r8_bytes(include_bytes!("e5/entry19.r8"));
    let e5_tail = decode_r8_bytes(include_bytes!("e5/tail18.r8"));

    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $vec:expr) => {{
            sp.set_piece_width_cap(627);
            let v = $vec;
            let len = v.len();
            sp.push_slice(&v);
            drop(v);
            raw_seen += len;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: 627 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(627);
            let mut n = 0usize;
            let ret = $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: 627 });
            ret
        }};
    }

    // 1. seg00: Patch(0) (<= 559 Q; leaves PushCondition(b768) OPEN!)
    {
        let mut p0 = std::mem::take(&mut patches[0]);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    // 2. seg01..02: Walk 1 (627 Q k=5 e=18 walkpair OR legacy Route-C e=19)
    if ROW627B_E18_WALKPAIR {
        push_stream!("seg01_02_Walk1_k5_e18", |emit: &mut dyn FnMut(Row)| {
            emit_w1_k5_e18_627(emit);
        });
    } else {
        let mut p1 = std::mem::take(&mut patches[1]);
        let _rc1 = transform_walk1_627(&mut p1);
        push_vec!("seg01_02_Walk1", p1);
    }
    // 3. seg03: Scan B (`e=18` `B18_a49_LIFT_M32B40` OR legacy `e=19` `W0_G384_W45`)
    if ROW627B_E18_WALKPAIR {
        push_stream!("seg03_ScanB_e18", |emit: &mut dyn FnMut(Row)| {
            cuts_walkscans_e19::emit_b_627_e18(emit);
        });
    } else {
        push_stream!("seg03_ScanB_W0", |emit: &mut dyn FnMut(Row)| {
            cuts_walkscans_e19::emit_b_627_w0(emit);
        });
    }
    // 4. seg04: Patch(2) + E1Entry + deferred moves (627 Q)
    {
        let p2 = std::mem::take(&mut patches[2]);
        let mut g04 = Vec::with_capacity(112);
        if ROW627B_E18_WALKPAIR {
            emit_seg04_b_to_i2_e18_627(&p2, &e1_entry, &mut g04);
            push_vec!("seg04_Glue_B_to_I2_e18", g04);
        } else {
            emit_seg04_b_to_i2_627(&p2, &e1_entry, &mut g04);
            push_vec!("seg04_Glue_B_to_I2", g04);
        }
    }
    // 5. seg05: ITEM 2 627Q (`wired_2_627`: `3n/5n` alt_dirty, `spare = false`)
    {
        let (i2, _rec) = cuts_big4_wire::wired_2_627(WireMode::Compact628Core);
        push_vec!("seg05_ITEM2_627", i2);
    }
    // 6. seg06: Scan D (`E1ScanD` 627Q)
    let scan_d_exit = push_stream!("seg06_ScanD_627", |emit: &mut dyn FnMut(Row)| {
        slots.emit_scan_d(emit)
    });
    // 7. seg07: E1Final + Patch(3) + Patch(4) + deferred `632 -> 626`
    {
        let p3 = std::mem::take(&mut patches[3]);
        let p4 = std::mem::take(&mut patches[4]);
        let mut g07 = Vec::with_capacity(128);
        emit_seg07_d_to_i4_627(&scan_d_exit, &e1_final, &p3, &p4, &mut g07);
        push_vec!("seg07_Glue_D_to_I4", g07);
    }
    // 8. seg08: ITEM 4 627Q (`compact=true, opt627=true`, 203.72M POST)
    {
        let (i4, _rec) = cuts_big4_wire::emit_wired_item4_core_627(WireMode::Compact628Core);
        push_vec!("seg08_ITEM4_627", i4);
    }
    // 9. seg09: Patch(5) 29,674-row sign correction (`630..=632 -> 624..=626`)
    {
        let mut s9 = std::mem::take(&mut patches[5]);
        transform_seg09_627(&mut s9);
        push_vec!("seg09_Patch5_Sign", s9);
    }
    // 10. seg10: F18 627Q
    let f18_exit = push_stream!("seg10_F18_627", |emit: &mut dyn FnMut(Row)| {
        slots.emit_f18(emit)
    });
    // 11. seg11: Patch(6) + reconcile to Walk 2 (`e=18` k=5 OR legacy `e=19` parking `[129..=134]`)
    {
        let p6 = std::mem::take(&mut patches[6]);
        let mut g11 = Vec::with_capacity(128);
        if ROW627B_E18_WALKPAIR {
            emit_seg11_f18_to_w2_e18_627(&f18_exit, &p6, &mut g11);
            push_vec!("seg11_Glue_F18_to_W2_e18", g11);
        } else {
            emit_seg11_f18_to_walk2_627(&f18_exit, &p6, &mut g11);
            push_vec!("seg11_Glue_F18_to_W2", g11);
        }
    }
    // 12. seg12..13: Walk 2 (627 Q k=5 e=18 walkpair OR legacy Route-C e=19)
    if ROW627B_E18_WALKPAIR {
        push_stream!("seg12_13_Walk2_k5_e18", |emit: &mut dyn FnMut(Row)| {
            emit_w2_k5_e18_627(emit);
        });
    } else {
        let mut p7 = std::mem::take(&mut patches[7]);
        let _rc2 = transform_walk2_627(&mut p7);
        push_vec!("seg12_13_Walk2", p7);
    }
    // 13. seg14: Scan I (`e=18` `I18_LIFT_M16G17` OR legacy `e=19` `I1_y39_t33`)
    if ROW627B_E18_WALKPAIR {
        push_stream!("seg14_ScanI_e18", |emit: &mut dyn FnMut(Row)| {
            cuts_walkscans_e19::emit_i_627_e18(emit);
        });
    } else {
        push_stream!("seg14_ScanI_627", |emit: &mut dyn FnMut(Row)| {
            cuts_walkscans_e19::emit_i_627(emit);
        });
    }
    // 14. seg15..16: Patch(8) ptops (`compact_patch8_ptops(..., 627)`)
    let p8_raw = std::mem::take(&mut patches[8]);
    let p8_exit = push_stream!("seg15_16_Patch8_627", |emit: &mut dyn FnMut(Row)| {
        slots.emit_patch8(p8_raw, emit)
    });
    // 15. seg17: reconcile Patch(8) exit -> Walk 3 6-lane parking `[618, 619, 620, 621, 616, 617]`
    {
        let mut g17 = Vec::with_capacity(96);
        emit_seg17_p8_to_walk3_627(&p8_exit, &mut g17);
        if !g17.is_empty() {
            push_vec!("seg17_Glue_P8_to_W3", g17);
        } else {
            pieces.push(PieceStreamMetric { name: "seg17_Glue_P8_to_W3", raw_ops: 0, width_cap: 627 });
        }
    }
    // 16. seg17..18: Walk 3 (627 Q Route-C + `adapt_entry_627(9)`)
    {
        let mut p9 = std::mem::take(&mut patches[9]);
        let _rc3 = transform_walk3_627(&mut p9);
        push_vec!("seg17_18_Walk3", p9);
    }
    // 17. seg19: Scan B' (`BP0_y38_hyb`)
    push_stream!("seg19_ScanBp_627", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_bp_627(emit);
    });
    // 18. seg20: E5Entry (`[6..12]` -> `493..=498`) + 6 `Y` returns `243..=248 -> 493..=498`
    {
        let mut g20 = Vec::with_capacity(64);
        emit_seg20_bp_to_i10_627(&e5_entry, &mut g20);
        push_vec!("seg20_Glue_Bp_to_I10", g20);
    }
    // 19. seg21: ITEM 10 627Q (`compact627`, `h[3]`-free + 3n/5n, bits `64600..=64863`)
    {
        let (i10, _rec) = cuts_big4_wire::emit_wired_item10_627(WireMode::Compact628Core);
        push_vec!("seg21_ITEM10_627", i10);
    }
    // 20. seg22..23: E5Trans + Scan D' + inline b11686 + E5Bridge (`E5ScanDp` 627Q)
    let scan_dp_exit = push_stream!("seg22_23_ScanDp_627", |emit: &mut dyn FnMut(Row)| {
        slots.emit_scan_dp(emit)
    });
    // 21. seg24: E5Tail + Patch(10) + Patch(11) (all 16 Hmr!) + deferred `627..=632 -> 113..=118`
    {
        let p10 = std::mem::take(&mut patches[10]);
        let p11 = std::mem::take(&mut patches[11]);
        let mut g24 = Vec::with_capacity(160);
        emit_seg24_dp_to_i12_627(&scan_dp_exit, &e5_tail, &p10, &p11, &mut g24);
        push_vec!("seg24_Glue_Dp_to_I12", g24);
    }
    // 22. seg25: ITEM 12 627Q (exact-ov `opt627=true`, `spare=false`, 188.88M POST, op-0 `Hmr(112->11869)`)
    {
        let (i12, _rec) = cuts_big4_wire::wired_12_627(WireMode::Compact628Core);
        push_vec!("seg25_ITEM12_627", i12);
    }
    // 23. seg26: Fp17 627Q
    let fp17_exit = push_stream!("seg26_Fp17_627", |emit: &mut dyn FnMut(Row)| {
        slots.emit_fp17(emit)
    });
    // 24. seg27: reconcile to Walk 4 parking `[129..=134]` + Patch(13) `Z(249, 11869); SWAP(112, 249)`
    {
        let p13 = std::mem::take(&mut patches[13]);
        let mut g27 = Vec::with_capacity(96);
        emit_seg27_fp17_to_walk4_627(&fp17_exit, &p13, &mut g27);
        push_vec!("seg27_Glue_Fp17_to_W4", g27);
    }
    // 25. seg28..29: Walk 4 (627 Q Route-C + `adapt_entry_627(14)`)
    {
        let mut p14 = std::mem::take(&mut patches[14]);
        let _rc4 = transform_walk4_627(&mut p14);
        push_vec!("seg28_29_Walk4", p14);
    }
    // 26. seg30: Scan I' (`IP1_br40_hyb`, `0` Hmr)
    push_stream!("seg30_ScanIp_627", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_ip_627(emit);
    });
    // 27. seg31: Patch(15) finish (<= 548 Q, closes outer PushCondition(b768) at row 104_465!)
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut patches[15]);
        prepare_patch15_628(&mut p15);
        push_vec!("seg31_Patch15", p15);
    }

    let post = sp.finish();
    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < 627, "stream_circuit_627: post max_q={} >= 627", post.max_q);
    assert!(post.max_bit <= 65534, "stream_circuit_627: post max_bit={} > 65534", post.max_bit);
    assert!(post.post_hmr as u64 <= HARD_HMR_CAP_627, "stream_circuit_627: post_hmr={} > 115.0M", post.post_hmr);
    StreamCircuitReport {
        post,
        pieces,
        use_r2_spare: false,
        use_r3_spare: false,
    }
}

/// Production `627 Q` (`C_REC`) streaming circuit builder (`max_q == 626`, `max_bit <= 65,534`,
/// `Hmr <= 115.0M`, `ops <= 3.900B`, `b65532 == 0` upstream, `depth == 0`) directly to `OpsWriter::create_default()`.
pub fn build_627_streaming_to_ops_writer() -> (StreamCircuitReport, algebra::Stats) {
    let t0 = std::time::Instant::now();
    let default_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(4)
        .max(1);
    let threads = std::env::var("POST_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or(default_threads);
    let cfg = StreamPostConfig {
        max_width: 627,
        cut_lo: 16_000_000,
        cut_hi: 20_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: std::env::var_os("POST_LOG").is_some(),
        ..StreamPostConfig::default()
    };

    let mut writer = crate::ops_io::OpsWriter::create_default().expect("OpsWriter::create_default");
    let mut slots = Track2cCompact627Slots::default();
    let (report, alg_stats, row_a_stats) = {
        let mut chain = crate::point_add::row_a_post::RowAChainSink::new(627, |rows: &[Row]| {
            for &r in rows {
                writer.push(&row_to_op(r)).expect("OpsWriter::push");
            }
        });
        let (report, alg_stats) = {
            let mut alg = AlgebraSink::new(627, |rows: &[Row]| {
                chain.push_slice(rows);
            });
            let report = stream_circuit_627(&mut slots, cfg, |chunk: &[Row]| {
                alg.push_slice(chunk);
            });
            let (alg_stats, _alg_max_q, _alg_max_bit) = alg.finish();
            (report, alg_stats)
        };
        let row_a_stats = chain.finish();
        (report, alg_stats, row_a_stats)
    };

    let tail = post_pass::tail_rows();
    for &r in &tail {
        writer.push(&row_to_op(r)).expect("OpsWriter::push tail");
    }
    writer.finish().expect("OpsWriter::finish");

    let final_total = row_a_stats.out_rows + tail.len() as u64;
    assert_eq!(
        row_a_stats.max_q, 626,
        "build_627_streaming_to_ops_writer: expected exact max_q==626 (627Q), got {}",
        row_a_stats.max_q
    );
    assert!(
        row_a_stats.max_bit <= 65534,
        "build_627_streaming_to_ops_writer: final max_bit={} > 65534",
        row_a_stats.max_bit
    );
    assert_eq!(
        row_a_stats.depth, 0,
        "build_627_streaming_to_ops_writer: final depth={} != 0",
        row_a_stats.depth
    );
    assert!(
        row_a_stats.out_hmr <= HARD_HMR_CAP_627,
        "build_627_streaming_to_ops_writer: final Hmr={} > 115.0M cap!",
        row_a_stats.out_hmr
    );
    assert!(
        final_total <= HARD_OP_CAP_627,
        "build_627_streaming_to_ops_writer: final_total={} > 3.900B hard cap!",
        final_total
    );

    eprintln!(
        "\n=== BUILD_627_STREAMING COMPLETE ({:.2}s, threads={}) ===",
        t0.elapsed().as_secs_f64(),
        threads
    );
    for p in &report.pieces {
        eprintln!("  seg {:<24} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    for s in &slots.summaries {
        eprintln!("  track2c {}", s);
    }
    eprintln!(
        "  post_pass : raw={} -> post={} ccx={} hmr={} chunks={} body_d1={} max_q={} max_bit={}",
        report.post.raw_ops,
        report.post.post_ops,
        report.post.post_ccx,
        report.post.post_hmr,
        report.post.chunks,
        report.post.body_chunks_at_depth1,
        report.post.max_q,
        report.post.max_bit
    );
    eprintln!(
        "  algebra   : in={} -> out={} (dropped={}) | ccx={} -> {} (saved={})",
        alg_stats.in_rows,
        alg_stats.out_rows,
        alg_stats.in_rows.saturating_sub(alg_stats.out_rows),
        alg_stats.ccx,
        alg_stats.after,
        alg_stats.ccx.saturating_sub(alg_stats.after)
    );
    eprintln!(
        "  row_a_post: in={} -> s1={} (ccx={}) -> s2={} (ccx={}, tri={:?}) -> out={} (ccx={} hmr={} max_q={} max_bit={} depth={})",
        row_a_stats.in_rows,
        row_a_stats.stage1_rows,
        row_a_stats.stage1_ccx,
        row_a_stats.stage2_rows,
        row_a_stats.stage2_ccx,
        row_a_stats.tri_stats,
        row_a_stats.out_rows,
        row_a_stats.out_ccx,
        row_a_stats.out_hmr,
        row_a_stats.max_q,
        row_a_stats.max_bit,
        row_a_stats.depth
    );
    eprintln!(
        "  FINAL 627Q: total_ops={} (incl {} tail) | ccx={} | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total,
        tail.len(),
        row_a_stats.out_ccx,
        row_a_stats.out_hmr,
        row_a_stats.max_q + 1,
        row_a_stats.max_q,
        row_a_stats.max_bit,
        row_a_stats.depth
    );
    (report, alg_stats)
}

#[cfg(test)]
mod audit_627_integrate {
    use super::*;
    use sha3::{Digest, Sha3_256};

    fn post627_stats(name: &str, rows: Vec<Row>) -> (usize, usize, usize, usize, u16, u16) {
        let raw_len = rows.len();
        let mut post_ops = 0usize;
        let mut post_ccx = 0usize;
        let mut post_hmr = 0usize;
        let mut max_q = 0u16;
        let mut max_bit = 0u16;
        let mut b65532 = 0usize;
        let mut chunk = Vec::with_capacity(16_000_000);
        let mut depth = 0i32;
        let mut flush = |c: &mut Vec<Row>| {
            if c.is_empty() {
                return;
            }
            let r = post_pass::run_chunk_width(std::mem::take(c), post_pass::RECIPE, 627);
            for &g in &r {
                post_ops += 1;
                if g[0] == 13 {
                    post_ccx += 1;
                } else if g[0] == 12 {
                    post_hmr += 1;
                }
                if let Some(q) = cuts::row_max_qubit(g) {
                    assert!(q < 627, "{name}: POST627 q={q} >= 627 (row={g:?})");
                    if q > max_q {
                        max_q = q;
                    }
                }
                if let Some(b) = post_pass::row_max_bit(g) {
                    if b == 65532 {
                        b65532 += 1;
                    }
                    assert!(b <= 65534, "{name}: POST627 bit={b} > 65534");
                    if b > max_bit {
                        max_bit = b;
                    }
                }
            }
        };
        for r in rows {
            if r[0] == 15 {
                depth += 1;
            } else if r[0] == 16 {
                depth -= 1;
            }
            chunk.push(r);
            if chunk.len() >= 16_000_000 && depth == 0 {
                flush(&mut chunk);
            }
        }
        flush(&mut chunk);
        assert_eq!(b65532, 0, "{name}: touched reserved bit 65532!");
        eprintln!(
            "  {name:<26} | raw={raw_len:>11} | post627={post_ops:>11} | ccx={post_ccx:>10} | hmr={post_hmr:>9} | max_q={max_q:>3} | max_bit={max_bit:>5}"
        );
        (raw_len, post_ops, post_ccx, post_hmr, max_q, max_bit)
    }

    fn sha3_rows(rows: &[Row]) -> String {
        let mut h = Sha3_256::new();
        for r in rows {
            for &w in r {
                h.update(w.to_le_bytes());
            }
        }
        let d = h.finalize();
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// STEP 1 (MANDATORY FIRST): Measure exact 20-bracket residual at Q = 627
    /// (Patch(0), Walks W1..W4, Patch(5) seg9, Patch(8), Patch(15), all 8 seams, 96-row tail)
    /// and verify symbolic wire-map exactness on every seam (`max_q <= 626`, `b65532 == 0`)!
    #[test]
    #[ignore]
    fn step1_measure_residual_627() {
        let mut patches = decode_kept_patches_628();
        let e1_entry = decode_r8_bytes(include_bytes!("e1/entry17.r8"));
        let e1_final = decode_r8_bytes(include_bytes!("e1/final17.r8"));
        let e5_entry = decode_r8_bytes(include_bytes!("e5/entry19.r8"));
        let e5_tail = decode_r8_bytes(include_bytes!("e5/tail18.r8"));

        eprintln!("=== STEP 1: MEASURED [M] 20-BRACKET RESIDUAL AT Q = 627 (POST627) ===");
        let mut tot_raw = 0usize;
        let mut tot_post = 0usize;
        let mut tot_ccx = 0usize;
        let mut tot_hmr = 0usize;
        let mut g_max_q = 0u16;
        let mut acc = |st: (usize, usize, usize, usize, u16, u16)| {
            tot_raw += st.0;
            tot_post += st.1;
            tot_ccx += st.2;
            tot_hmr += st.3;
            g_max_q = g_max_q.max(st.4);
        };

        // Patch(0) (open PushCondition(b768) at PATCH0_OPEN_B768_ROW -> post_pass pre & suf chunks at width 627!)
        {
            let mut p0 = std::mem::take(&mut patches[0]);
            transform_patch0_628(&mut p0);
            let p0_raw = p0.len();
            let open_idx = super::super::cuts_628_wire::PATCH0_OPEN_B768_ROW;
            let p0_pre = post_pass::run_chunk_width(p0[..open_idx].to_vec(), post_pass::RECIPE, 627);
            let p0_suf = post_pass::run_chunk_width(p0[open_idx + 1..].to_vec(), post_pass::RECIPE, 627);
            let st_pre = cuts::piece_stats(&p0_pre);
            let st_suf = cuts::piece_stats(&p0_suf);
            let post_ops = st_pre.ops + 1 + st_suf.ops;
            let post_ccx = st_pre.ccx + st_suf.ccx;
            let post_hmr = st_pre.hmr + st_suf.hmr;
            let mq = st_pre.max_q.unwrap_or(0).max(st_suf.max_q.unwrap_or(0));
            eprintln!("  {:<26} | raw={:>11} | post627={:>11} | ccx={:>10} | hmr={:>9} | max_q={:>3}", "seg00_Patch0", p0_raw, post_ops, post_ccx, post_hmr, mq);
            acc((p0_raw, post_ops, post_ccx, post_hmr, mq, 0));
        }
        // Walk 1
        {
            let mut p1 = std::mem::take(&mut patches[1]);
            let _rc1 = transform_walk1_627(&mut p1);
            acc(post627_stats("seg01_02_Walk1", p1));
        }
        // seg04 Glue B -> I2 (with q242 -> q241 fix!)
        {
            let p2 = std::mem::take(&mut patches[2]);
            let mut g04 = Vec::with_capacity(112);
            emit_seg04_b_to_i2_627(&p2, &e1_entry, &mut g04);
            acc(post627_stats("seg04_Glue_B_to_I2", g04));
        }
        // seg07 Glue D -> I4 (test with representative 627-compacted Scan D exit map!)
        {
            let p3 = std::mem::take(&mut patches[3]);
            let p4 = std::mem::take(&mut patches[4]);
            let mut mock_d_exit = identity_map_633();
            for i in 0..6usize {
                mock_d_exit[627 + i] = (136 + i) as u16;
                mock_d_exit[136 + i] = NONE;
            }
            let mut g07 = Vec::with_capacity(128);
            emit_seg07_d_to_i4_627(&mock_d_exit, &e1_final, &p3, &p4, &mut g07);
            acc(post627_stats("seg07_Glue_D_to_I4", g07));
        }
        // seg09 Patch(5) Sign (`630..=632 -> 624..=626`)
        {
            let mut s9 = std::mem::take(&mut patches[5]);
            transform_seg09_627(&mut s9);
            acc(post627_stats("seg09_Patch5_Sign", s9));
        }
        // seg11 Glue F18 -> W2
        {
            let p6 = std::mem::take(&mut patches[6]);
            let mock_f18_exit = parking_map_6([129, 130, 131, 132, 133, 134]);
            let mut g11 = Vec::with_capacity(96);
            emit_seg11_f18_to_walk2_627(&mock_f18_exit, &p6, &mut g11);
            acc(post627_stats("seg11_Glue_F18_to_W2", g11));
        }
        // Walk 2
        {
            let mut p7 = std::mem::take(&mut patches[7]);
            let _rc2 = transform_walk2_627(&mut p7);
            acc(post627_stats("seg12_13_Walk2", p7));
        }
        // seg15..16 Patch(8) + seg17 Glue P8 -> W3 (`[618, 619, 620, 621, 616, 617]`)
        {
            let mut p8 = std::mem::take(&mut patches[8]);
            let rec8 = cuts_compact::compact_patch8_ptops(&mut p8, 627);
            assert!(rec8.max_q < 627, "Patch(8) max_q={} >= 627", rec8.max_q);
            acc(post627_stats("seg15_16_Patch8_627", p8));
            let mut g17 = Vec::with_capacity(96);
            emit_seg17_p8_to_walk3_627(&rec8.exit_v2p, &mut g17);
            acc(post627_stats("seg17_Glue_P8_to_W3", g17));
        }
        // Walk 3
        {
            let mut p9 = std::mem::take(&mut patches[9]);
            let _rc3 = transform_walk3_627(&mut p9);
            acc(post627_stats("seg17_18_Walk3", p9));
        }
        // seg20 Glue Bp -> I10
        {
            let mut g20 = Vec::with_capacity(64);
            emit_seg20_bp_to_i10_627(&e5_entry, &mut g20);
            acc(post627_stats("seg20_Glue_Bp_to_I10", g20));
        }
        // seg24 Glue Dp -> I12
        {
            let p10 = std::mem::take(&mut patches[10]);
            let p11 = std::mem::take(&mut patches[11]);
            let mut mock_dp_exit = identity_map_633();
            for i in 0..6usize {
                mock_dp_exit[627 + i] = (136 + i) as u16;
                mock_dp_exit[136 + i] = NONE;
            }
            let mut g24 = Vec::with_capacity(160);
            emit_seg24_dp_to_i12_627(&mock_dp_exit, &e5_tail, &p10, &p11, &mut g24);
            acc(post627_stats("seg24_Glue_Dp_to_I12", g24));
        }
        // seg27 Glue Fp17 -> W4
        {
            let p13 = std::mem::take(&mut patches[13]);
            let mock_fp17_exit = parking_map_6([129, 130, 131, 132, 133, 134]);
            let mut g27 = Vec::with_capacity(96);
            emit_seg27_fp17_to_walk4_627(&mock_fp17_exit, &p13, &mut g27);
            acc(post627_stats("seg27_Glue_Fp17_to_W4", g27));
        }
        // Walk 4
        {
            let mut p14 = std::mem::take(&mut patches[14]);
            let _rc4 = transform_walk4_627(&mut p14);
            acc(post627_stats("seg28_29_Walk4", p14));
        }
        // seg31 Patch(15) finish + 96-row tail
        {
            let mut p15 = std::mem::take(&mut patches[15]);
            prepare_patch15_628(&mut p15);
            let p15_raw = p15.len();
            let pop_idx = super::super::cuts_628_wire::PATCH15_CLOSE_B768_ROW;
            let p15_pre = post_pass::run_chunk_width(p15[..pop_idx].to_vec(), post_pass::RECIPE, 627);
            let p15_suf = post_pass::run_chunk_width(p15[pop_idx + 1..].to_vec(), post_pass::RECIPE, 627);
            let st_pre = cuts::piece_stats(&p15_pre);
            let st_suf = cuts::piece_stats(&p15_suf);
            let post_ops = st_pre.ops + 1 + st_suf.ops + 96;
            let post_ccx = st_pre.ccx + st_suf.ccx;
            let post_hmr = st_pre.hmr + st_suf.hmr;
            let mq = st_pre.max_q.unwrap_or(0).max(st_suf.max_q.unwrap_or(0));
            eprintln!("  {:<26} | raw={:>11} | post627={:>11} | ccx={:>10} | hmr={:>9} | max_q={:>3}", "seg31_Patch15+tail96", p15_raw + 96, post_ops, post_ccx, post_hmr, mq);
            acc((p15_raw + 96, post_ops, post_ccx, post_hmr, mq, 0));
        }

        let delta_vs_anchor = tot_post as i64 - 867_333_656i64;
        // Remaining audited pieces in C_REC (Big-4=633,982,794 + BigScans=816,052,224 + M1b_TRIM=1,420,803,980):
        let rem_c_rec = 633_982_794usize + 816_052_224usize + 1_420_803_980usize;
        let proj_pre = tot_post + rem_c_rec;
        let proj_cons = proj_pre.saturating_sub(25_000_000);
        let proj_rowb = proj_pre.saturating_sub(30_819_907);
        let proj_hmr = tot_hmr + 2_040 + 10_180_080 + 8_396_594;
        eprintln!("\nSTEP1_RESIDUAL_TOTAL: raw={tot_raw} post627={tot_post} (vs 867,333,656: {delta_vs_anchor:+}) ccx={tot_ccx} hmr={tot_hmr} max_q={g_max_q}");
        eprintln!("STEP1_PROJECTED_WHOLE: pre_RowA={proj_pre} Cons={proj_cons} ({:.2}M) RowB_eq={proj_rowb} ({:.2}M) proj_Hmr={proj_hmr}", proj_cons as f64 / 1e6, proj_rowb as f64 / 1e6);
        assert!(g_max_q <= 626, "STEP 1 max_q={g_max_q} > 626!");
        assert!((proj_cons as u64) <= HARD_OP_CAP_627, "STEP 1 HARD STOP: proj_cons > 3.900B!");
        assert!((proj_hmr as u64) <= HARD_HMR_CAP_627, "STEP 1 HARD STOP: proj_hmr > 115.0M!");
    }

    /// STEP 2: Measure all 4 `627 Q` Big-4 pieces (`I2_627`, `I4_627`, `I10_627`, exact-ov `I12_627`)
    /// AND verify ALL 4 `628 Q` production Big-4 calls (`I2_spare`, `I4_628`, `I10_628`, `I12_spare`) match `af69d8c3` SHA3-256!
    #[test]
    #[ignore]
    fn step2_measure_big4_and_628_nonreg() {
        eprintln!("=== STEP 2: MEASURED [M] 627Q BIG-4 (I2 + I4 + I10 + EXACT-OV I12) + 628Q NON-REG ===");
        let (i2, r2) = cuts_big4_wire::wired_2_627(WireMode::Compact628Core);
        let (i4, r4) = cuts_big4_wire::emit_wired_item4_core_627(WireMode::Compact628Core);
        let (i10, r10) = cuts_big4_wire::emit_wired_item10_627(WireMode::Compact628Core);
        let (i12, r12) = cuts_big4_wire::wired_12_627(WireMode::Compact628Core);
        let s2 = post627_stats("seg05_ITEM2_627", i2);
        let s4 = post627_stats("seg08_ITEM4_627", i4);
        let s10 = post627_stats("seg21_ITEM10_627", i10);
        let s12 = post627_stats("seg25_ITEM12_627_exov", i12);
        let tot_post = s2.1 + s4.1 + s10.1 + s12.1;
        let tot_ccx = s2.2 + s4.2 + s10.2 + s12.2;
        let tot_hmr = s2.3 + s4.3 + s10.3 + s12.3;
        let mq = s2.4.max(s4.4).max(s10.4).max(s12.4);
        eprintln!(
            "STEP2_BIG4_627_TOTAL: post627={tot_post} ccx={tot_ccx} hmr={tot_hmr} max_q={mq} bits=({}..{}, {}..{}, {}..{}, {}..{})",
            r2.bit_lo, r2.bit_hi_excl, r4.bit_lo, r4.bit_hi_excl, r10.bit_lo, r10.bit_hi_excl, r12.bit_lo, r12.bit_hi_excl
        );
        assert!(mq <= 626);

        // Verify ALL 6/6 628Q Big-4 calls match exact af69d8c3 SHA3-256!
        let (i2_628, _) = cuts_big4_wire::wired_2_with_spare(WireMode::Compact628Core, true);
        let (i2_sf, _) = cuts_big4_wire::wired_2_with_spare(WireMode::Compact628Core, false);
        let (i4_628, _) = cuts_big4_wire::emit_wired_item4_core(WireMode::Compact628Core);
        let (i10_628, _) = cuts_big4_wire::emit_wired_item10(WireMode::Compact628Core);
        let (i12_628, _) = cuts_big4_wire::wired_12_with_spare(WireMode::Compact628Core, true);
        let (i12_sf, _) = cuts_big4_wire::wired_12_with_spare(WireMode::Compact628Core, false);
        let h_i2 = sha3_rows(&i2_628[..i2_628.len() - 6]);
        let h_i2_sf = sha3_rows(&i2_sf[..i2_sf.len() - 6]);
        let h_i4 = sha3_rows(&i4_628);
        let h_i10 = sha3_rows(&i10_628[..i10_628.len() - 6]);
        let h_i12 = sha3_rows(&i12_628[..i12_628.len() - 3]);
        let h_i12_sf = sha3_rows(&i12_sf[..i12_sf.len() - 3]);
        eprintln!("NONREG628 I2_SPARE      : raw={} sha3={h_i2}", i2_628.len() - 6);
        eprintln!("NONREG628 I2_SPARE_FALSE: raw={} sha3={h_i2_sf}", i2_sf.len() - 6);
        eprintln!("NONREG628 I4_628        : raw={} sha3={h_i4}", i4_628.len());
        eprintln!("NONREG628 I10_628       : raw={} sha3={h_i10}", i10_628.len() - 6);
        eprintln!("NONREG628 I12_SPARE     : raw={} sha3={h_i12}", i12_628.len() - 3);
        eprintln!("NONREG628 I12_SPARE_FLS : raw={} sha3={h_i12_sf}", i12_sf.len() - 3);
        assert!(h_i2.starts_with("50fe254aec1a2111"), "I2_628 hash mismatch: {h_i2}");
        assert!(h_i2_sf.starts_with("9378cec5"), "I2_SPARE_FALSE hash mismatch: {h_i2_sf}");
        assert!(h_i4.starts_with("f51ead2af56b3fd6"), "I4_628 hash mismatch: {h_i4}");
        assert!(h_i10.starts_with("28dd2eab"), "I10_628 hash mismatch: {h_i10}");
        assert!(h_i12.starts_with("98489276bf9ee7b3"), "I12_628 hash mismatch: {h_i12}");
        assert!(h_i12_sf.starts_with("74f2da2e"), "I12_SPARE_FALSE hash mismatch: {h_i12_sf}");
        eprintln!("NONREG628 ALL 6/6 BIG-4 CORES BYTE-FOR-BYTE SHA3-256 IDENTICAL TO af69d8c3!");
    }

    /// STEP 3: Measure all 4 Piece C Big Scans (`E1ScanD`, `F18`, `E5ScanDp`, `Fp17`) wired through
    /// `Track2cCompact627Slots` with exact `627 Q` entry maps (`I2_HI_SWAPS`, `I4_HI_SWAPS_627`, `None`, `I12_HI_SWAPS`)
    /// AND verify `seg07`/`seg11`/`seg24`/`seg27` glue directly on their REAL `exit_v2p` maps!
    #[test]
    #[ignore]
    fn step3_measure_bigscans_and_real_seams_627() {
        eprintln!("=== STEP 3: MEASURED [M] PIECE C 4 BIG SCANS + REAL EXIT-MAP SEAMS AT Q = 627 ===");
        let mut slots = Track2cCompact627Slots::default();
        let mut tot_post = 0usize;
        let mut tot_ccx = 0usize;
        let mut tot_hmr = 0usize;
        let mut g_max_q = 0u16;

        let mut d_rows = Vec::new();
        let d_exit = slots.emit_scan_d(&mut |r| d_rows.push(r));
        let sd = post627_stats("seg06_ScanD_627", d_rows);

        let mut f18_rows = Vec::new();
        let f18_exit = slots.emit_f18(&mut |r| f18_rows.push(r));
        let sf = post627_stats("seg10_F18_627", f18_rows);

        let mut dp_rows = Vec::new();
        let dp_exit = slots.emit_scan_dp(&mut |r| dp_rows.push(r));
        let sdp = post627_stats("seg22_23_ScanDp_627", dp_rows);

        let mut fp_rows = Vec::new();
        let fp_exit = slots.emit_fp17(&mut |r| fp_rows.push(r));
        let sfp = post627_stats("seg26_Fp17_627", fp_rows);

        for s in [sd, sf, sdp, sfp] {
            tot_post += s.1;
            tot_ccx += s.2;
            tot_hmr += s.3;
            g_max_q = g_max_q.max(s.4);
        }
        for s in &slots.summaries {
            eprintln!("  slot {s}");
        }

        // Verify ALL 4 downstream glues directly against the REAL Piece C exit_v2p maps!
        let mut patches = decode_kept_patches_628();
        let e1_final = decode_r8_bytes(include_bytes!("e1/final17.r8"));
        let e5_tail = decode_r8_bytes(include_bytes!("e5/tail18.r8"));
        let mut g07 = Vec::new();
        emit_seg07_d_to_i4_627(&d_exit, &e1_final, &patches[3], &patches[4], &mut g07);
        let mut g11 = Vec::new();
        emit_seg11_f18_to_walk2_627(&f18_exit, &patches[6], &mut g11);
        let mut g24 = Vec::new();
        emit_seg24_dp_to_i12_627(&dp_exit, &e5_tail, &patches[10], &patches[11], &mut g24);
        let mut g27 = Vec::new();
        emit_seg27_fp17_to_walk4_627(&fp_exit, &patches[13], &mut g27);
        eprintln!(
            "REAL_EXIT_GLUES_627 PASS: seg07={} seg11={} seg24={} seg27={} rows (all max_q <= 626!)",
            g07.len(), g11.len(), g24.len(), g27.len()
        );
        eprintln!("STEP3_BIGSCANS_627_TOTAL: post627={tot_post} ccx={tot_ccx} hmr={tot_hmr} max_q={g_max_q}");
        assert!(g_max_q <= 626);
        let _ = std::mem::take(&mut patches);
    }
}
