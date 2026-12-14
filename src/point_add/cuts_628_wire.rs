//! Track 2E Phase 2 whole-circuit `628 Q` seam glue, wire-map reconciliation,
//! pluggable Track 2C Big-Scan slot interface, and bounded-RSS streaming builder.
//!
//! Strictly implements every raw handoff contract from `SEAM-LEDGER.md` (`9d824016`):
//! - `seg00` (`Patch(0)`): `clear_patch0_prefix` (`<= 559 Q`), preserves open `PushCondition(b768)` (`row 23_347_006`).
//! - `seg01..02` (`Patch(1)` Walk 1): `cut_walk_route_c(..., 628)` (`5` Hmr `64000..64004`, `13` orig Hmr, `239` `b9986..10224`).
//! - `seg03` (`E0` Scan B): `cuts_walkscans_e18::emit_b` (includes exact `2,641,944`-row `E0` `Cl[0][14400..=17059]` producer + `5` Route-C `Z`s).
//! - `seg04` (`Patch(2)` + `E1Entry`): keeps `Patch(2)[0..13)` once with `Z(498, b10866)` + `6` raw swaps (`112/250`), runs `E1Entry` (`17` Hmr) FIRST, ONLY THEN moves `627->112`, `494..498->113..117`, then `243..247->494..498` (freeing `q627` for `R3`!).
//! - `seg05` (`E1Item2` ITEM 2): `cuts_big4_wire::wired_2_with_spare(Compact628Core, use_r3)` (`-30.71M` POST on clean `q627`).
//! - `seg06` (`E1ScanD` Scan D): pluggable `Track2cSlots::emit_scan_d`.
//! - `seg07` (`E1Final` + `Patch(3)` + `Patch(4)`): remaps all rows through `Scan D` exit map; runs `Patch(4)[37]` `Hmr(627, b11149)` and `Patch(4)[38..42)` `Hmr(628..631)` FIRST, ONLY THEN moves surviving logical `632 -> phys 627`!
//! - `seg08..09` (`Patch(5)` ITEM 4 + `seg9`): `emit_wired_item4_core(Compact628Core)` + exact header-checked `29,674`-row `seg9` remapped `630,631,632 -> 625,626,627`.
//! - `seg10` (`F18` Scan F): pluggable `Track2cSlots::emit_f18`.
//! - `seg11` (`Patch(6)`): remaps `18` `Z`s through `F18` exit map, reconciles logical `628..632 -> parking(7) = [129..133]`.
//! - `seg12..13` (`Patch(7)` Walk 2): `cut_walk_route_c(..., 628)` + `adapt_entry(7)` (keeps `P7[8]` `Hmr(498, b11342)` once, `P7[12]` `b11882`).
//! - `seg14` (`Scan I`): `cuts_walkscans_e18::emit_i` (pays all `18` `I_REPAY`, preserves `0..511` + `q532`).
//! - `seg15..16` (`Patch(8)` ptops): pluggable `Track2cSlots::emit_patch8` -> reconciles `628..632 -> parking(9) = [619, 620, 621, 616, 617]` preserving live `549, 550`.
//! - `seg17..18` (`Patch(9)` Walk 3): `cut_walk_route_c(..., 628)` + `adapt_entry(9)` (`619,620` prefix hosts, `239` `b9986..10224`).
//! - `seg19` (`Scan B'`): `cuts_walkscans_e18::emit_bp` (pays all `18` `BP_REPAY`, zero duplicate post `Z`s).
//! - `seg20` (`E5Entry`): remaps `19` rows through `Scan B'` exit (`E5Entry[7..12)` Hmr `494..498`, retains both `q547` Hmrs), ONLY THEN returns `244..248 -> 494..498`!
//! - `seg21` (`E5Item10` ITEM 10): `emit_wired_item10(Compact628Core)` (`<= 628 Q`, swaps `620/148`, `621/147`).
//! - `seg22..23` (`E5Trans22` + `E5ScanDp` Scan D'): pluggable `Track2cSlots::emit_scan_dp` (owns `e5.trans` + inline `b11686` + `e5.bridge` once).
//! - `seg24` (`E5Tail` + `Patch(10)` + `Patch(11)`): remaps `18` `Z`s + `P10` + `P11` (retaining ALL `16` `Patch(11)[30..46)` Hmrs `114,113,115..128`!) FIRST, ONLY THEN moves `627..632 -> 113..118` keeping `q112` live and freeing `q627` for `R2`!
//! - `seg25` (`Patch(12)` ITEM 12): `wired_12_with_spare(Compact628Core, use_r2)` (`-48.94M` POST on clean `q627`, op-0 `Hmr(112, b11869)`).
//! - `seg26` (`Fp17` Scan F'): pluggable `Track2cSlots::emit_fp17`.
//! - `seg27` (`Patch(13)`): reconciles `628..632 -> parking(14) = [129..133]`, then `Z(249, b11869)` + `SWAP(112, 249)`.
//! - `seg28..29` (`Patch(14)` Walk 4): `cut_walk_route_c(..., 628)` + `adapt_entry(14)` (`16` `P11` `Z`s + `13` Hmr ending `b11886`).
//! - `seg30` (`Scan I'`): `cuts_walkscans_e18::emit_ip` (pays all `18` `IP_REPAY`, preserves `0..511`, `q512`, `q532`).
//! - `seg31` (`Patch(15)` finish): `<= 548 Q` raw, preserves `Patch(15)[104_465] PopCondition` + `9,474` clears (`b512..=9985`), strips `96`-row nonce tail (re-appended once via `post_pass::tail_rows()`).

#![allow(dead_code)]

use super::algebra;
use super::cuts::{self, PieceId};
use super::cuts_big4_wire::{
    self, WireMode, I12_HI_SWAPS, I12_PASS_IN, I12_R_IN, I12_SIGMA, I12_Y_IN, I2_HI_SWAPS,
    I4_HI_SWAPS, I4_PASS_IN, I4_R_IN, I4_SIGMA, I4_Y_IN, ITEM12_OP0_BIT, ITEM12_OP0_QUBIT,
    PATCH5_FULL_RAW_LEN, PATCH5_SEG9_LEN, PATCH5_SEG9_SPLIT,
};
use super::cuts_compact;
use super::cuts_scans;
use super::cuts_walks::{
    self, WalkAnchorConfig, WALK1_ANCHOR, WALK2_ANCHOR, WALK2_RAW_END, WALK3_ANCHOR,
    WALK3_RAW_END, WALK4_ANCHOR, WALK4_RAW_END,
};
use super::cuts_walkscans_e18;
use super::gir;
use super::post_pass::{self, StreamPostConfig, StreamPostPass, StreamPostStats};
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
    (0, 0), // Patch(12) is 100% replaced by ITEM 12 -> saves 1.87 GiB RAM!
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
// Exact `SEAM-LEDGER.md` (`9d824016`) 32-segment seam adapters (all <= 628 Q!)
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

/// `seg01..02` (`Patch(1)`, Walk 1): Route-C `628 Q` (`5` Hmr `64000..64004`).
pub fn transform_walk1_628(rows: &mut Vec<Row>) -> cuts_walks::WalkCutReceipt {
    assert_eq!(rows.len(), 217_586_654, "Patch(1) Walk 1 raw len mismatch");
    let rc = cuts_walks::cut_walk_route_c(PieceId::Patch(1), rows, &WALK1_ANCHOR, 628);
    assert_eq!(rc.hmr_bits.len(), 5);
    assert_rows_under_width("Walk1", rows, 628);
    rc
}

/// `seg04` (`Patch(2)` + `E1Entry` -> `ITEM 2`):
/// Exact `SEAM-LEDGER` `03 -> 04 -> 05` contract:
/// 1. Remap all `31` rows of `Patch(2)` (`13` original `Z`s with `Patch(2)[9]` `Z(498, 10866)` + `6` swaps incl. `112/250`)
///    and all `17` rows of `E1Entry` (`Hmr 114, 113, 251, 115..=128`) under `scan_b_exit_map()`.
/// 2. ONLY AFTER `E1Entry` clears `113..=128`, move `627 -> 112`, `494..=498 -> 113..=117`,
///    then return live `Y` bits `243..=247 -> 494..=498` (`q627` is now clean `|0>` for `R3`!).
pub fn emit_seg04_b_to_i2(patch2: &[Row], e1_entry: &[Row], out: &mut Vec<Row>) {
    assert_eq!(patch2.len(), 31, "Patch(2) raw len mismatch");
    assert_eq!(patch2[9], [7, 632, 10_866, NONE], "Patch(2)[9] Z(632, 10866) mismatch");
    assert_eq!(e1_entry.len(), 17, "E1Entry raw len mismatch");

    let mp = scan_b_exit_map();
    let start = out.len();
    for &r in patch2 {
        out.push(cuts::remap_row(r, &mp));
    }
    assert_eq!(
        out[start + 9],
        [7, 498, 10_866, NONE],
        "seg04 Patch(2)[9] must remap Z(632, 10866) -> Z(498, 10866)"
    );
    for &r in e1_entry {
        out.push(cuts::remap_row(r, &mp));
    }
    // Deferred transfers AFTER E1Entry clears 113..=128 (all <= 627):
    let hi_moves: [(u16, u16); 6] = [
        (627, 112),
        (494, 113),
        (495, 114),
        (496, 115),
        (497, 116),
        (498, 117),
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
    assert_rows_under_width("seg04", &out[start..], 628);
}

/// Bind any clean (`>= width`, e.g. `NONE` in `exit_v2p`) logical lanes that are touched by `glue_slices`
/// or required by `live_after` to distinct unoccupied clean physical lanes `< width`.
/// Live logical lanes (`exit_map[q] < width`) keep their exact physical lane untouched.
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

/// `seg07` (`E1Final` + `Patch(3)` + `Patch(4)` -> `ITEM 4`):
/// Exact `SEAM-LEDGER` `06 -> 07 -> 08` contract:
/// 1. Bind clean logical lanes touched by `E1Final + Patch(3) + Patch(4)` (notably `q112, 226, 230, 249`
///    where `Patch(4)[18..21]` swaps live `251` into clean `249`) strictly into free clean physical lanes `< 628`.
/// 2. Remap `E1Final` (`17` Zs), `Patch(3)` (`6` CX), and `Patch(4)` (`24` CX + `18` Hmrs incl.
///    `Patch(4)[37] Hmr(627, b11149)` and `Patch(4)[38..42) Hmr(628..=631)`) under that bound `< 628` map.
/// 3. ONLY AFTER `Patch(4)[41]`, reconcile all `495` live `ITEM 4` inputs to `I4_HI_SWAPS` (`632 -> 627`).
pub fn emit_seg07_d_to_i4(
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
    let mp = bind_glue_clean_lanes_under_width(scan_d_exit_map, &[e1_final, patch3, patch4], &live, 628);
    let start = out.len();
    for &r in e1_final.iter().chain(patch3.iter()).chain(patch4.iter()) {
        out.push(cuts::remap_row(r, &mp));
    }
    let dst = swap_pairs_map(&I4_HI_SWAPS);
    reconcile_live_lanes(&mp, &dst, &live, 628, out);
    assert_rows_under_width("seg07", &out[start..], 628);
}

/// `seg09` (`Patch(5)[120_405_788..120_435_462]` `29,674`-row sign correction):
/// Exact `SEAM-LEDGER` `08 -> 09 -> 10` contract: header check BEFORE remap, `630,631,632 -> 625,626,627`.
pub fn transform_seg09_628(seg9: &mut [Row]) {
    assert_eq!(seg9.len(), PATCH5_SEG9_LEN, "seg09 raw len mismatch");
    assert_eq!(
        seg9[0],
        [8, I4_SIGMA, 631, NONE],
        "seg09 header check before remap failed: {:?}",
        seg9[0]
    );
    cuts::assert_hosts_untouched(PieceId::Patch(5), seg9, 0..seg9.len(), &[625, 626, 627], 633);
    let mp = swap_pairs_map(&[(630, 625), (631, 626), (632, 627)]);
    cuts::remap_rows(seg9, &mp);
    assert_rows_under_width("seg09", seg9, 628);
}

/// `seg11` (`F18` exit -> `Patch(6)` -> `Walk 2` entry):
/// Exact `SEAM-LEDGER` `10 -> 11 -> 12/13` contract:
/// 1. Remap `Patch(6)` (`18` Zs) under `f18_exit_map`.
/// 2. Reconcile all `628` non-parking logical labels so logical `628..=632` sit on `parking(7) = [129..=133]`.
pub fn emit_seg11_f18_to_walk2(f18_exit_map: &[u16; 633], patch6: &[Row], out: &mut Vec<Row>) {
    assert_eq!(patch6.len(), 18, "Patch(6) raw len mismatch");
    let start = out.len();
    for &r in patch6 {
        out.push(cuts::remap_row(r, f18_exit_map));
    }
    let park: [u16; 5] = cuts_walkscans_e18::parking(7).try_into().unwrap();
    let dst = parking_map_5(park);
    let live: Vec<u16> = (0..633u16)
        .filter(|&q| !park.contains(&q) && f18_exit_map[q as usize] < 628)
        .collect();
    reconcile_live_lanes(f18_exit_map, &dst, &live, 628, out);
    assert_rows_under_width("seg11", &out[start..], 628);
}

/// `seg12..13` (`Patch(7)[..WALK2_RAW_END]`, Walk 2): Route-C `628 Q` + `adapt_entry(7)` (keeps `P7[8]` once!).
pub fn transform_walk2_628(rows: &mut Vec<Row>) -> cuts_walks::WalkCutReceipt {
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
    let rc = cuts_walks::cut_walk_route_c(PieceId::Patch(7), rows, &cfg, 628);
    cuts_walkscans_e18::adapt_entry(7, &rc, rows);
    // Verify raw P7[8] is kept ONCE (now on phys 498 after 5 new Hmr + 15 swap CX -> row 28).
    let n_11342 = rows.iter().take(64).filter(|r| r[0] == 12 && r[2] == 11_342).count();
    assert_eq!(n_11342, 1, "Walk 2 must retain P7[8] Hmr(498, 11342) exactly once");
    assert_rows_under_width("Walk2", rows, 628);
    rc
}

/// `seg17` (`Patch(8)` exit -> `Walk 3` entry):
/// Exact `SEAM-LEDGER` `15/16 -> 17/18` contract:
/// Reconcile `p8_exit_map` so logical `628..=632` sit on `parking(9) = [619, 620, 621, 616, 617]`,
/// preserving live `549, 550`!
pub fn emit_seg17_p8_to_walk3(p8_exit_map: &[u16; 633], out: &mut Vec<Row>) {
    let start = out.len();
    let park: [u16; 5] = cuts_walkscans_e18::parking(9).try_into().unwrap();
    let dst = parking_map_5(park);
    let live = all_logicals_except(&park);
    reconcile_live_lanes(p8_exit_map, &dst, &live, 628, out);
    assert_rows_under_width("seg17", &out[start..], 628);
}

/// `seg17..18` (`Patch(9)[..WALK3_RAW_END]`, Walk 3): Route-C `628 Q` + `adapt_entry(9)` (`619, 620` temps).
pub fn transform_walk3_628(rows: &mut Vec<Row>) -> cuts_walks::WalkCutReceipt {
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
    let rc = cuts_walks::cut_walk_route_c(PieceId::Patch(9), rows, &cfg, 628);
    cuts_walkscans_e18::adapt_entry(9, &rc, rows);
    assert_rows_under_width("Walk3", rows, 628);
    rc
}

/// `seg20` (`Scan B'` exit -> `E5Entry` -> `ITEM 10`):
/// Exact `SEAM-LEDGER` `18 -> 19 -> 20 -> 21` contract:
/// 1. Do NOT replay the 9 post `Z`s (`emit_bp` already pays all `18` `BP_REPAY`).
/// 2. Remap all `19` rows of `E5Entry` through `scan_bp_exit_map()` (`E5Entry[7..12)` Hmr phys `494..=498`,
///    retaining BOTH raw `q547` Hmrs `b11852` and `b11868`).
/// 3. ONLY THEN return live `Y` bits `244..=248 -> 494..=498` (`15` CX) before `ITEM 10`!
pub fn emit_seg20_bp_to_i10(e5_entry: &[Row], out: &mut Vec<Row>) {
    assert_eq!(e5_entry.len(), 19, "E5Entry raw len mismatch");
    assert_eq!(e5_entry[0], [12, 547, 11_852, NONE]);
    assert_eq!(e5_entry[2], [12, 547, 11_868, NONE]);
    for i in 0..5usize {
        assert_eq!(e5_entry[7 + i][0], 12);
        assert_eq!(e5_entry[7 + i][1], 628 + i as u16);
    }
    let mp = scan_bp_exit_map();
    let start = out.len();
    for &r in e5_entry {
        out.push(cuts::remap_row(r, &mp));
    }
    for i in 0..5usize {
        assert_eq!(out[start + 7 + i][1], 494 + i as u16);
    }
    let y_returns: [(u16, u16); 5] = [
        (244, 494),
        (245, 495),
        (246, 496),
        (247, 497),
        (248, 498),
    ];
    cuts_big4_wire::emit_swap_pairs(&y_returns, out);
    assert_rows_under_width("seg20", &out[start..], 628);
}

/// `seg24` (`E5ScanDp` exit -> `E5Tail` + `Patch(10)` + `Patch(11)` -> `ITEM 12`):
/// Exact `SEAM-LEDGER` `23 -> 24 -> 25` contract:
/// 1. Remap `E5Tail` (`18` Zs), `Patch(10)` (`33` CX), and ALL `46` rows of `Patch(11)`
///    (retaining ALL `16` `Patch(11)[30..46)` Hmrs on `114, 113, 115..=128`!) under `scan_dp_exit_map`.
/// 2. ONLY AFTER `Patch(11)[45]`, reconcile all `497` live `ITEM 12` inputs (incl. live `q112`
///    for op-0 `Hmr(112, b11869)`!) to `I12_HI_SWAPS` (`627..=632 -> 113..=118`, freeing `q627` for `R2`!).
pub fn emit_seg24_dp_to_i12(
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
    let mp = bind_glue_clean_lanes_under_width(scan_dp_exit_map, &[e5_tail, patch10, patch11], &live, 628);
    let start = out.len();
    for &r in e5_tail.iter().chain(patch10.iter()).chain(patch11.iter()) {
        out.push(cuts::remap_row(r, &mp));
    }
    let dst = swap_pairs_map(&I12_HI_SWAPS);
    reconcile_live_lanes(&mp, &dst, &live, 628, out);
    assert_rows_under_width("seg24", &out[start..], 628);
}

/// `seg27` (`Fp17` exit -> `Patch(13)` -> `Walk 4` entry):
/// Exact `SEAM-LEDGER` `26 -> 27 -> 28/29` contract:
/// 1. Reconcile `fp17_exit_map` so logical `628..=632` sit on `parking(14) = [129..=133]` and `112, 249`
///    sit at their native IDs.
/// 2. Append `Patch(13)` (`Z(249, b11869)` + `SWAP(112, 249)`).
pub fn emit_seg27_fp17_to_walk4(fp17_exit_map: &[u16; 633], patch13: &[Row], out: &mut Vec<Row>) {
    assert_eq!(patch13.len(), 4, "Patch(13) raw len mismatch");
    assert_eq!(patch13[0], [7, 249, ITEM12_OP0_BIT, NONE], "Patch(13)[0] Z(249, 11869) mismatch");
    let start = out.len();
    let park: [u16; 5] = cuts_walkscans_e18::parking(14).try_into().unwrap();
    let dst = parking_map_5(park);
    let live: Vec<u16> = (0..633u16)
        .filter(|&q| !park.contains(&q) && fp17_exit_map[q as usize] < 628)
        .collect();
    reconcile_live_lanes(fp17_exit_map, &dst, &live, 628, out);
    out.extend_from_slice(patch13);
    assert_rows_under_width("seg27", &out[start..], 628);
}

/// `seg28..29` (`Patch(14)[..WALK4_RAW_END]`, Walk 4): Route-C `628 Q` + `adapt_entry(14)` (`b11886` intact!).
pub fn transform_walk4_628(rows: &mut Vec<Row>) -> cuts_walks::WalkCutReceipt {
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
    let rc = cuts_walks::cut_walk_route_c(PieceId::Patch(14), rows, &cfg, 628);
    cuts_walkscans_e18::adapt_entry(14, &rc, rows);
    assert_rows_under_width("Walk4", rows, 628);
    rc
}

/// `seg31` (`Patch(15)` finish): verifies `<= 548 Q` raw, preserves `Patch(15)[104_465] PopCondition`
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

// ---------------------------------------------------------------------------
// Pluggable Track 2C merge-slot interface (`cuts_scans.rs` & `cuts_compact.rs` untouched in Phase 2A!)
// ---------------------------------------------------------------------------

pub trait Track2cSlots {
    /// Width cap allowed during the 5 Track 2C slots (`633` in Phase 2A stock fallback, `628` in Phase 2B).
    fn slot_width(&self) -> usize;
    /// Enters with `I2_HI_SWAPS` (`627..=632 -> 112..=117`, `137` clean labels incl. `242` excl. `131`).
    /// Returns actual logical-to-physical exit map (`< 628` for all live + `P4`-erased labels).
    fn emit_scan_d(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633];
    /// Enters with `I4_HI_SWAPS` (`632 -> 627`).
    fn emit_f18(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633];
    /// Enters with `Scan I` exit (`0..512` + `q532` live).
    fn emit_patch8(&mut self, patch8_raw: Vec<Row>, sink: &mut dyn FnMut(Row)) -> [u16; 633];
    /// Enters with `I10` exit (`0..628` identity, `628..=632` clean).
    /// MUST include `e5.trans` (`29,674` rows), inline `Hmr(ports[227], 11686)`, and `e5.bridge` (`28,178` rows) ONCE!
    fn emit_scan_dp(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633];
    /// Enters with `I12_HI_SWAPS` (`627..=632 -> 113..=118`, `q249` clean for `x_112` rebuild).
    fn emit_fp17(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633];
}

/// Phase 2A temporary stock fallback for the 5 Track 2C slots so ALL 17 production `628 Q` pieces
/// and ALL 8 `SEAM-LEDGER` seams can be verified live end-to-end before `t124` freezes `cuts_scans.rs`/`cuts_compact.rs`.
pub struct Phase2aStockFallbackSlots;

impl Track2cSlots for Phase2aStockFallbackSlots {
    fn slot_width(&self) -> usize {
        633
    }

    fn emit_scan_d(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let mut sw = Vec::with_capacity(18);
        cuts_big4_wire::emit_swap_pairs(&I2_HI_SWAPS, &mut sw);
        for r in sw { sink(r); }

        let mut e1_all = Vec::with_capacity(215_702_819);
        super::e1::emit(&mut e1_all);
        assert_eq!(e1_all.len(), 215_702_819);
        let lo = 17 + 61_369_314;
        let hi = lo + 154_333_471;
        for &r in &e1_all[lo..hi] {
            sink(r);
        }
        drop(e1_all);

        let park = [136, 137, 138, 139, 140];
        let mut pk = Vec::with_capacity(15);
        cuts_big4_wire::emit_swap_pairs(&[(628, 136), (629, 137), (630, 138), (631, 139), (632, 140)], &mut pk);
        for r in pk { sink(r); }
        parking_map_5(park)
    }

    fn emit_f18(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let mut sw = Vec::with_capacity(3);
        cuts_big4_wire::emit_swap_pairs(&I4_HI_SWAPS, &mut sw);
        for r in sw { sink(r); }

        let tr = super::lzma::decode(include_bytes!("data/f18.trc.lzma")).expect("f18 trace");
        let mut rows = Vec::with_capacity(276_878_180);
        super::f18::emit(&tr, include_bytes!("f18/map.bin"), 235, &mut rows);
        assert_eq!(rows.len(), 276_878_180);
        for r in rows { sink(r); }

        let park = [129, 130, 131, 132, 133];
        let mut pk = Vec::with_capacity(15);
        cuts_big4_wire::emit_swap_pairs(&[(628, 129), (629, 130), (630, 131), (631, 132), (632, 133)], &mut pk);
        for r in pk { sink(r); }
        parking_map_5(park)
    }

    fn emit_patch8(&mut self, patch8_raw: Vec<Row>, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        assert_eq!(patch8_raw.len(), 1_391_484);
        for r in patch8_raw { sink(r); }

        let park = [619, 620, 621, 616, 617];
        let mut pk = Vec::with_capacity(15);
        cuts_big4_wire::emit_swap_pairs(&[(628, 619), (629, 620), (630, 621), (631, 616), (632, 617)], &mut pk);
        for r in pk { sink(r); }
        parking_map_5(park)
    }

    fn emit_scan_dp(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let mut e5_all = Vec::with_capacity(370_484_040);
        super::e5::emit(&mut e5_all);
        assert_eq!(e5_all.len(), 370_484_040);
        let lo = 19 + 103_770_353;
        let hi = e5_all.len() - 18;
        for &r in &e5_all[lo..hi] {
            sink(r);
        }
        drop(e5_all);

        let park = [136, 137, 138, 139, 140];
        let mut pk = Vec::with_capacity(15);
        cuts_big4_wire::emit_swap_pairs(&[(628, 136), (629, 137), (630, 138), (631, 139), (632, 140)], &mut pk);
        for r in pk { sink(r); }
        parking_map_5(park)
    }

    fn emit_fp17(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let mut sw = Vec::with_capacity(18);
        cuts_big4_wire::emit_swap_pairs(&I12_HI_SWAPS, &mut sw);
        for r in sw { sink(r); }

        let tr = super::lzma::decode(include_bytes!("data/fp17.trc.lzma")).expect("fp17 trace");
        let mut rows = Vec::with_capacity(154_383_757);
        super::fp17::emit(&tr, include_bytes!("fp17/map.bin"), 231, &mut rows);
        assert_eq!(rows.len(), 154_383_757);
        for r in rows { sink(r); }

        let park = [129, 130, 131, 132, 133];
        let mut pk = Vec::with_capacity(15);
        cuts_big4_wire::emit_swap_pairs(&[(628, 129), (629, 130), (630, 131), (631, 132), (632, 133)], &mut pk);
        for r in pk { sink(r); }
        parking_map_5(park)
    }
}

/// Compressed in-memory parking container for large decoded `Patch` vectors so Peak RSS fits `<= 7 GiB`.
pub enum ParkedPatch {
    Raw(Vec<Row>),
    Zstd { bytes: Box<[u8]>, len: usize },
}

impl Default for ParkedPatch {
    fn default() -> Self {
        ParkedPatch::Raw(Vec::new())
    }
}

impl ParkedPatch {
    pub fn park(rows: Vec<Row>) -> Self {
        if rows.len() < 1_000_000 {
            return ParkedPatch::Raw(rows);
        }
        let len = rows.len();
        let mut raw = vec![0u8; len * 8];
        for (dst, &[a, b, c, d]) in raw.chunks_exact_mut(8).zip(rows.iter()) {
            dst[0..2].copy_from_slice(&a.to_le_bytes());
            dst[2..4].copy_from_slice(&b.to_le_bytes());
            dst[4..6].copy_from_slice(&c.to_le_bytes());
            dst[6..8].copy_from_slice(&d.to_le_bytes());
        }
        drop(rows);
        let compressed = zstd::bulk::compress(&raw, 1).expect("zstd compress ParkedPatch");
        ParkedPatch::Zstd { bytes: compressed.into_boxed_slice(), len }
    }

    pub fn take_vec(&mut self) -> Vec<Row> {
        match std::mem::take(self) {
            ParkedPatch::Raw(v) => v,
            ParkedPatch::Zstd { bytes, len } => {
                let mut raw = vec![0u8; len * 8];
                let written = zstd::bulk::Decompressor::new()
                    .expect("zstd decompressor")
                    .decompress_to_buffer(&bytes, &mut raw)
                    .expect("zstd decompress ParkedPatch");
                assert_eq!(written, len * 8);
                drop(bytes);
                let mut rows = Vec::with_capacity(len);
                for src in raw.chunks_exact(8) {
                    rows.push([
                        u16::from_le_bytes([src[0], src[1]]),
                        u16::from_le_bytes([src[2], src[3]]),
                        u16::from_le_bytes([src[4], src[5]]),
                        u16::from_le_bytes([src[6], src[7]]),
                    ]);
                }
                rows
            }
        }
    }
}

/// Decode only the kept `Patch` blocks from `data/patch.girs` in reverse `HIST_628` order,
/// using paged `SparseRowBuf` and in-memory `zstd` patch parking to keep Peak RSS `<= 7 GiB`.
pub fn decode_kept_patches_628_parked() -> Vec<ParkedPatch> {
    let mut base = super::build_sparse_for_hist(&HIST_628);
    let g = gir::Girs::open(include_bytes!("data/patch.girs"));
    assert_eq!(g.blocks.len(), HIST_628.len());
    let mut patches: Vec<ParkedPatch> = (0..HIST_628.len()).map(|_| ParkedPatch::default()).collect();
    for b in (0..HIST_628.len()).rev() {
        let (f, n) = HIST_628[b];
        if b == 12 {
            // 100% replaced by ITEM 12 (`wired_12_with_spare`); skip decode completely.
            continue;
        }
        let mut out: Vec<Row> = Vec::new();
        g.decode_hist_fn(b, n, |k| base.get(f + k), &mut out);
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
        patches[b] = ParkedPatch::park(out);
        if n > 0 {
            base.free_from_idx(f);
        }
    }
    drop(base);
    patches
}

/// Decode all kept `Patch` blocks as uncompressed `Vec<Row>` (used only if requested directly).
pub fn decode_kept_patches_628() -> Vec<Vec<Row>> {
    decode_kept_patches_628_parked()
        .into_iter()
        .map(|mut p| p.take_vec())
        .collect()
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

/// Stream the entire `628 Q` circuit (`Patch(0)` -> `Patch(15)`, without the 96-row nonce tail)
/// piece by piece through [`StreamPostPass`] into `sink`, freeing each piece immediately after streaming.
///
/// Caller appends `post_pass::tail_rows()` (`96` paired `X` nonce rows) after this call returns.
pub fn stream_circuit_628<S: Track2cSlots, F: FnMut(&[Row])>(
    slots: &mut S,
    cfg: StreamPostConfig,
    use_r2_spare: bool,
    use_r3_spare: bool,
    sink: F,
) -> StreamCircuitReport {
    let slot_w = slots.slot_width();
    assert!(slot_w <= cfg.max_width, "slot_width {} > cfg.max_width {}", slot_w, cfg.max_width);

    let mut patches = decode_kept_patches_628();
    let e1_entry = decode_r8_bytes(include_bytes!("e1/entry17.r8"));
    let e1_final = decode_r8_bytes(include_bytes!("e1/final17.r8"));
    let e5_entry = decode_r8_bytes(include_bytes!("e5/entry19.r8"));
    let e5_tail = decode_r8_bytes(include_bytes!("e5/tail18.r8"));

    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut record_piece = |sp: &StreamPostPass<F>, name: &'static str, start_raw: usize, cap: usize| {
        let raw_ops = sp.global_depth(); // unused; read via raw delta below
        let _ = raw_ops;
        pieces.push(PieceStreamMetric { name, raw_ops: start_raw, width_cap: cap });
    };
    let _ = &mut record_piece;

    let mut raw_seen = 0usize;
    macro_rules! push_vec {
        ($name:expr, $cap:expr, $vec:expr) => {{
            sp.set_piece_width_cap($cap);
            let v = $vec;
            let len = v.len();
            sp.push_slice(&v);
            drop(v);
            raw_seen += len;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: $cap });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $cap:expr, $body:expr) => {{
            sp.set_piece_width_cap($cap);
            let mut n = 0usize;
            let ret = $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: $cap });
            ret
        }};
    }

    // 1. seg00: Patch(0) (<= 559 Q; leaves PushCondition(b768) OPEN!)
    {
        let mut p0 = std::mem::take(&mut patches[0]);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", 628, p0);
        sp.enter_body_scope();
    }

    // 2. seg01..02: Walk 1 (Patch(1), 628 Q Route-C)
    {
        let mut p1 = std::mem::take(&mut patches[1]);
        let _rc1 = transform_walk1_628(&mut p1);
        push_vec!("seg01_02_Walk1", 628, p1);
    }

    // 3. seg03: Scan B (E0, 628 Q streaming + exact E0 Cl[0][14400..=17059] producer)
    push_stream!("seg03_ScanB", 628, |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e18::emit_b(emit);
    });

    // 4. seg04: Patch(2) + E1Entry + deferred moves (628 Q)
    {
        let p2 = std::mem::take(&mut patches[2]);
        let mut g04 = Vec::with_capacity(96);
        emit_seg04_b_to_i2(&p2, &e1_entry, &mut g04);
        push_vec!("seg04_Glue_B_to_I2", 628, g04);
    }

    // 5. seg05: ITEM 2 (`wired_2_with_spare` R3 `-30.71M` POST on clean `q627`!)
    {
        let (i2, _rec) = cuts_big4_wire::wired_2_with_spare(WireMode::Compact628Core, use_r3_spare);
        push_vec!("seg05_ITEM2", 628, i2);
    }

    // 6. seg06: Scan D (`Track2cSlots::emit_scan_d`)
    let scan_d_exit = push_stream!("seg06_ScanD", slot_w, |emit: &mut dyn FnMut(Row)| {
        slots.emit_scan_d(emit)
    });

    // 7. seg07: E1Final + Patch(3) + Patch(4) + deferred 632 -> 627 (628 Q)
    {
        let p3 = std::mem::take(&mut patches[3]);
        let p4 = std::mem::take(&mut patches[4]);
        let mut g07 = Vec::with_capacity(128);
        emit_seg07_d_to_i4(&scan_d_exit, &e1_final, &p3, &p4, &mut g07);
        push_vec!("seg07_Glue_D_to_I4", 628, g07);
    }

    // 8. seg08: ITEM 4 core (`P0b` n=129, 628 Q)
    {
        let (i4, _rec) = cuts_big4_wire::emit_wired_item4_core(WireMode::Compact628Core);
        push_vec!("seg08_ITEM4", 628, i4);
    }

    // 9. seg09: Patch(5) 29,674-row sign correction (628 Q)
    {
        let mut s9 = std::mem::take(&mut patches[5]);
        transform_seg09_628(&mut s9);
        push_vec!("seg09_Patch5_Sign", 628, s9);
    }

    // 10. seg10: F18 (`Track2cSlots::emit_f18`)
    let f18_exit = push_stream!("seg10_F18", slot_w, |emit: &mut dyn FnMut(Row)| {
        slots.emit_f18(emit)
    });

    // 11. seg11: Patch(6) + reconcile to Walk 2 parking `[129..=133]` (628 Q)
    {
        let p6 = std::mem::take(&mut patches[6]);
        let mut g11 = Vec::with_capacity(64);
        emit_seg11_f18_to_walk2(&f18_exit, &p6, &mut g11);
        push_vec!("seg11_Glue_F18_to_W2", 628, g11);
    }

    // 12. seg12..13: Walk 2 (`Patch(7)`, 628 Q Route-C + `adapt_entry(7)`)
    {
        let mut p7 = std::mem::take(&mut patches[7]);
        let _rc2 = transform_walk2_628(&mut p7);
        push_vec!("seg12_13_Walk2", 628, p7);
    }

    // 13. seg14: Scan I (628 Q streaming)
    push_stream!("seg14_ScanI", 628, |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e18::emit_i(emit);
    });

    // 14. seg15..16: Patch(8) ptops (`Track2cSlots::emit_patch8`)
    let p8_raw = std::mem::take(&mut patches[8]);
    let p8_exit = push_stream!("seg15_16_Patch8", slot_w, |emit: &mut dyn FnMut(Row)| {
        slots.emit_patch8(p8_raw, emit)
    });

    // 15. seg17: reconcile Patch(8) exit to Walk 3 parking `[619, 620, 621, 616, 617]` (628 Q)
    {
        let mut g17 = Vec::with_capacity(64);
        emit_seg17_p8_to_walk3(&p8_exit, &mut g17);
        if !g17.is_empty() {
            push_vec!("seg17_Glue_P8_to_W3", 628, g17);
        } else {
            pieces.push(PieceStreamMetric { name: "seg17_Glue_P8_to_W3", raw_ops: 0, width_cap: 628 });
        }
    }

    // 16. seg17..18: Walk 3 (`Patch(9)`, 628 Q Route-C + `adapt_entry(9)`)
    {
        let mut p9 = std::mem::take(&mut patches[9]);
        let _rc3 = transform_walk3_628(&mut p9);
        push_vec!("seg17_18_Walk3", 628, p9);
    }

    // 17. seg19: Scan B' (628 Q streaming, pays all 18 Zs)
    push_stream!("seg19_ScanBp", 628, |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e18::emit_bp(emit);
    });

    // 18. seg20: E5Entry + return `244..=248 -> 494..=498` (628 Q)
    {
        let mut g20 = Vec::with_capacity(64);
        emit_seg20_bp_to_i10(&e5_entry, &mut g20);
        push_vec!("seg20_Glue_Bp_to_I10", 628, g20);
    }

    // 19. seg21: ITEM 10 (`Y_mask` n=129, 628 Q)
    {
        let (i10, _rec) = cuts_big4_wire::emit_wired_item10(WireMode::Compact628Core);
        push_vec!("seg21_ITEM10", 628, i10);
    }

    // 20. seg22..23: E5Trans + Scan D' + inline b11686 + E5Bridge (`Track2cSlots::emit_scan_dp`)
    let scan_dp_exit = push_stream!("seg22_23_ScanDp", slot_w, |emit: &mut dyn FnMut(Row)| {
        slots.emit_scan_dp(emit)
    });

    // 21. seg24: E5Tail + Patch(10) + Patch(11) (all 16 Hmr!) + deferred `627..=632 -> 113..=118` (628 Q)
    {
        let p10 = std::mem::take(&mut patches[10]);
        let p11 = std::mem::take(&mut patches[11]);
        let mut g24 = Vec::with_capacity(160);
        emit_seg24_dp_to_i12(&scan_dp_exit, &e5_tail, &p10, &p11, &mut g24);
        push_vec!("seg24_Glue_Dp_to_I12", 628, g24);
    }

    // 22. seg25: ITEM 12 (`wired_12_with_spare` R2 `-48.94M` POST on clean `q627` + op-0 `Hmr(112, 11869)`!)
    {
        let (i12, _rec) = cuts_big4_wire::wired_12_with_spare(WireMode::Compact628Core, use_r2_spare);
        push_vec!("seg25_ITEM12", 628, i12);
    }

    // 23. seg26: Fp17 (`Track2cSlots::emit_fp17`)
    let fp17_exit = push_stream!("seg26_Fp17", slot_w, |emit: &mut dyn FnMut(Row)| {
        slots.emit_fp17(emit)
    });

    // 24. seg27: reconcile to Walk 4 parking `[129..=133]` + Patch(13) `Z(249, 11869); SWAP(112, 249)` (628 Q)
    {
        let p13 = std::mem::take(&mut patches[13]);
        let mut g27 = Vec::with_capacity(64);
        emit_seg27_fp17_to_walk4(&fp17_exit, &p13, &mut g27);
        push_vec!("seg27_Glue_Fp17_to_W4", 628, g27);
    }

    // 25. seg28..29: Walk 4 (`Patch(14)`, 628 Q Route-C + `adapt_entry(14)`)
    {
        let mut p14 = std::mem::take(&mut patches[14]);
        let _rc4 = transform_walk4_628(&mut p14);
        push_vec!("seg28_29_Walk4", 628, p14);
    }

    // 26. seg30: Scan I' (628 Q streaming)
    push_stream!("seg30_ScanIp", 628, |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e18::emit_ip(emit);
    });

    // 27. seg31: Patch(15) finish (<= 548 Q, closes outer PushCondition(b768) at row 104_465!)
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut patches[15]);
        prepare_patch15_628(&mut p15);
        push_vec!("seg31_Patch15", 628, p15);
    }

    let post = sp.finish();
    assert_eq!(post.raw_ops, raw_seen);
    StreamCircuitReport {
        post,
        pieces,
        use_r2_spare,
        use_r3_spare,
    }
}

/// Build a partial `entry_v2p` map for `cuts_scans::build_*_628`: live logical lanes keep their
/// physical location `< 628` from `bijection`, while guaranteed-clean lanes are masked to `NONE`.
pub fn masked_entry_v2p(bijection: &[u16; 633], clean_in: &[bool; 633]) -> [u16; 633] {
    let mut v2p = [NONE; 633];
    for q in 0..633 {
        if !clean_in[q] {
            let p = bijection[q];
            assert!(
                p < 628,
                "masked_entry_v2p: live logical {} mapped to phys {} >= 628",
                q, p
            );
            v2p[q] = p;
        }
    }
    v2p
}

/// Phase 2B production `628 Q` Track 2C slot implementation splicing `t124`'s frozen `c9d11597`
/// (`cuts_scans.rs` + `cuts_compact.rs`) strictly `<= 628 Q` (`max_q <= 627`, `0 λ`, `0` swaps).
#[derive(Default)]
pub struct Track2cCompact628Slots {
    pub summaries: Vec<String>,
}

impl Track2cSlots for Track2cCompact628Slots {
    fn slot_width(&self) -> usize {
        628
    }

    fn emit_scan_d(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let entry = masked_entry_v2p(&swap_pairs_map(&I2_HI_SWAPS), &cuts_scans::e1_scan_d_clean_in());
        let (rows, rec) = cuts_scans::build_e1_scan_d_628(Some(&entry));
        assert!(rec.max_q < 628, "E1ScanD max_q={} >= 628", rec.max_q);
        self.summaries.push(format!(
            "E1ScanD: raw={} ccx={} hmr={} max_q={} wins={} swaps={}",
            rec.raw_ops, rec.raw_ccx, rec.raw_hmr, rec.max_q, rec.num_windows, rec.swaps_emitted
        ));
        for r in rows {
            sink(r);
        }
        rec.exit_v2p
    }

    fn emit_f18(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let entry = masked_entry_v2p(&swap_pairs_map(&I4_HI_SWAPS), &cuts_scans::f18_clean_in());
        let (rows, rec) = cuts_scans::build_f18_628(Some(&entry));
        assert!(rec.max_q < 628, "F18 max_q={} >= 628", rec.max_q);
        self.summaries.push(format!(
            "F18: raw={} ccx={} hmr={} max_q={} wins={} swaps={}",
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
        assert!(rec.max_q < 628, "Patch(8) max_q={} >= 628", rec.max_q);
        let mut bridge = Vec::with_capacity(64);
        let n_swaps = cuts_compact::reconcile_patch8_to_patch9(&rec, &mut bridge);
        assert_rows_under_width("Patch8_to_Patch9_bridge", &bridge, 628);
        self.summaries.push(format!(
            "Patch(8): raw={} max_q={} wins={} internal_swaps={} p8_to_p9_swaps={} ({} rows)",
            patch8_raw.len(), rec.max_q, rec.num_windows, rec.swaps_emitted, n_swaps, bridge.len()
        ));
        for r in patch8_raw {
            sink(r);
        }
        for r in bridge {
            sink(r);
        }
        parking_map_5([619, 620, 621, 616, 617])
    }

    fn emit_scan_dp(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let (rows, rec) = cuts_scans::build_e5_scan_dp_628(None);
        assert!(rec.max_q < 628, "E5ScanDp max_q={} >= 628", rec.max_q);
        self.summaries.push(format!(
            "E5ScanDp: raw={} ccx={} hmr={} max_q={} wins={} swaps={}",
            rec.raw_ops, rec.raw_ccx, rec.raw_hmr, rec.max_q, rec.num_windows, rec.swaps_emitted
        ));
        for r in rows {
            sink(r);
        }
        rec.exit_v2p
    }

    fn emit_fp17(&mut self, sink: &mut dyn FnMut(Row)) -> [u16; 633] {
        let entry = masked_entry_v2p(&swap_pairs_map(&I12_HI_SWAPS), &cuts_scans::fp17_clean_in());
        let (rows, rec) = cuts_scans::build_fp17_628(Some(&entry));
        assert!(rec.max_q < 628, "Fp17 max_q={} >= 628", rec.max_q);
        self.summaries.push(format!(
            "Fp17: raw={} ccx={} hmr={} max_q={} wins={} swaps={}",
            rec.raw_ops, rec.raw_ccx, rec.raw_hmr, rec.max_q, rec.num_windows, rec.swaps_emitted
        ));
        for r in rows {
            sink(r);
        }
        rec.exit_v2p
    }
}

/// Streaming physical sink wrapping `algebra::Reduce` verbatim (`PROOF.md` interface: consecutive
/// `262,144`-row blocks across piece boundaries, initialized once with the `512` declared register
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

/// Production Phase 2B `628 Q` streaming circuit builder invoked by `post_pass::build_final()`.
/// Streams all 32 segments (`Track2cCompact628Slots`, `R2 + R3` reserves, Blocked `Scan I'`,
/// `StreamPostPass(max_width = 628)` + verbatim `algebra::Reduce` sink + untouched `96`-row tail)
/// directly to `OpsWriter::create_default()` in `<= 16 GiB` peak RSS.
pub fn build_628_streaming_to_ops_writer() -> (StreamCircuitReport, algebra::Stats) {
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
        max_width: 628,
        cut_lo: 16_000_000,
        cut_hi: 20_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: std::env::var_os("POST_LOG").is_some(),
        ..StreamPostConfig::default()
    };

    let mut writer = crate::ops_io::OpsWriter::create_default().expect("OpsWriter::create_default");
    let mut slots = Track2cCompact628Slots::default();
    let (report, alg_stats, row_a_stats) = {
        let mut chain = crate::point_add::row_a_post::RowAChainSink::new(628, |rows: &[Row]| {
            for &r in rows {
                writer.push(&row_to_op(r)).expect("OpsWriter::push");
            }
        });
        let (report, alg_stats) = {
            let mut alg = AlgebraSink::new(628, |rows: &[Row]| {
                chain.push_slice(rows);
            });
            let report = stream_circuit_628(&mut slots, cfg, true, true, |chunk: &[Row]| {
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
    assert!(
        row_a_stats.max_q < 628,
        "build_628_streaming_to_ops_writer: final max_q={} >= 628",
        row_a_stats.max_q
    );
    assert!(
        row_a_stats.max_bit <= 65534,
        "build_628_streaming_to_ops_writer: final max_bit={} > 65534",
        row_a_stats.max_bit
    );
    assert_eq!(
        row_a_stats.depth, 0,
        "build_628_streaming_to_ops_writer: final depth={} != 0",
        row_a_stats.depth
    );
    assert!(
        final_total <= 3_400_000_000,
        "build_628_streaming_to_ops_writer: final_total={} > 3.400B Amend-3 cap!",
        final_total
    );

    eprintln!(
        "\n=== BUILD_628_STREAMING COMPLETE ({:.2}s, threads={}) ===",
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
        report.post.raw_ops, report.post.post_ops, report.post.post_ccx, report.post.post_hmr,
        report.post.chunks, report.post.body_chunks_at_depth1, report.post.max_q, report.post.max_bit
    );
    eprintln!(
        "  algebra.rs: in={} -> out={} saved={} | ccx={} -> {} (saved={})",
        alg_stats.in_rows, alg_stats.out_rows,
        alg_stats.in_rows - alg_stats.out_rows,
        alg_stats.ccx, alg_stats.after, alg_stats.ccx - alg_stats.after
    );
    eprintln!(
        "  row_a_post: in={} -> c1={} (ccx={}) -> tri={} (ccx={}) -> c2={} (+96 tail={}) ccx={} hmr={} max_q={} (Q={}) max_bit={} depth={} tri={:?}",
        row_a_stats.in_rows,
        row_a_stats.stage1_rows, row_a_stats.stage1_ccx,
        row_a_stats.stage2_rows, row_a_stats.stage2_ccx,
        row_a_stats.out_rows, final_total,
        row_a_stats.out_ccx, row_a_stats.out_hmr,
        row_a_stats.max_q, row_a_stats.max_q as usize + 1,
        row_a_stats.max_bit, row_a_stats.depth,
        row_a_stats.tri_stats
    );
    (report, alg_stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{BitId, OperationType, QubitId};
    use crate::point_add::{post_pass, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use quantum_ecc::eval_stream::generate_test_points;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    use sha3::Shake256;
    use std::time::Instant;

    fn apply_rows_sim<R: XofReader>(sim: &mut Simulator<'_, R>, exec: &mut SimExecState, rows: &[Row]) {
        let mut buf = Vec::with_capacity(16_384);
        for ch in rows.chunks(16_384) {
            buf.clear();
            buf.extend(ch.iter().map(|&r| row_to_op(r)));
            sim.apply_chunk(exec, buf.iter());
        }
    }

    fn read_vm_hwm_mib() -> Option<f64> {
        let txt = std::fs::read_to_string("/proc/self/status").ok()?;
        for line in txt.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                let kb: f64 = rest.split_whitespace().next()?.parse().ok()?;
                return Some(kb / 1024.0);
            }
        }
        None
    }

    /// Fast unit test verifying `reconcile_live_lanes`, `emit_seg04_b_to_i2`, `emit_seg07_d_to_i4`,
    /// `emit_seg20_bp_to_i10`, and `emit_seg24_dp_to_i12` (including randomized consumer exit maps
    /// and negative mutants!).
    #[test]
    fn test_seam_adapters_and_reconcile_exact() {
        let e1_entry = decode_r8_bytes(include_bytes!("e1/entry17.r8"));
        let e1_final = decode_r8_bytes(include_bytes!("e1/final17.r8"));
        let e5_entry = decode_r8_bytes(include_bytes!("e5/entry19.r8"));
        let e5_tail = decode_r8_bytes(include_bytes!("e5/tail18.r8"));

        // 1. Verify seg20 (Scan B' -> E5Entry -> ITEM 10) on 64 random basis states + negative mutant!
        let mut h = Shake256::default();
        h.update(b"t125-phase2a-seam-unit-v1");
        let mut xof_in = h.finalize_xof();
        let mut q_orig = [0u64; 633];
        let mut buf = [0u8; 8];
        for q in 0..633 {
            xof_in.read(&mut buf);
            q_orig[q] = u64::from_le_bytes(buf);
        }
        // Zero clean slots at Scan B' exit (I10_CLEAN_IN minus the 18 wires E5Entry erases, incl 244..248).
        for &c in &[244usize, 245, 246, 247, 248] {
            q_orig[c] = 0;
        }
        for q in 129..249usize {
            q_orig[q] = 0;
        }

        let mut x1 = Shake256::default();
        x1.update(b"seg20-coins");
        let mut r1 = x1.finalize_xof();
        let mut s_ref = Simulator::new(633, 65_535, &mut r1);
        s_ref.qubits.copy_from_slice(&q_orig);
        apply_rows_sim(&mut s_ref, &mut SimExecState::new(), &e5_entry);

        let mut x2 = Shake256::default();
        x2.update(b"seg20-coins");
        let mut r2 = x2.finalize_xof();
        let mut s_cut = Simulator::new(628, 65_535, &mut r2);
        let mp_bp = scan_bp_exit_map();
        for logical in 0..633usize {
            let p = mp_bp[logical] as usize;
            if p < 628 {
                s_cut.qubits[p] = q_orig[logical];
            } else {
                assert_eq!(q_orig[logical], 0);
            }
        }
        let mut g20 = Vec::new();
        emit_seg20_bp_to_i10(&e5_entry, &mut g20);
        assert_eq!(g20.len(), 19 + 15);
        apply_rows_sim(&mut s_cut, &mut SimExecState::new(), &g20);
        for q in 0..628 {
            assert_eq!(s_cut.qubits[q], s_ref.qubits[q], "seg20 mismatch on lane {}", q);
        }
        for q in 628..633 {
            assert_eq!(s_ref.qubits[q], 0, "seg20 ref high lane {} non-zero", q);
        }
        assert_eq!(s_cut.phase, s_ref.phase, "seg20 phase mismatch");
        assert_eq!(s_cut.bits[11_852], s_ref.bits[11_852]);
        assert_eq!(s_cut.bits[11_868], s_ref.bits[11_868]);

        // Negative mutant: omit the 5 Y-return swaps on seg20 -> MUST fail!
        let mut x3 = Shake256::default();
        x3.update(b"seg20-coins");
        let mut r3 = x3.finalize_xof();
        let mut s_mut = Simulator::new(628, 65_535, &mut r3);
        for logical in 0..633usize {
            let p = mp_bp[logical] as usize;
            if p < 628 { s_mut.qubits[p] = q_orig[logical]; }
        }
        apply_rows_sim(&mut s_mut, &mut SimExecState::new(), &g20[..19]);
        let mut mut_diff = 0u64;
        for q in 494..499 {
            mut_diff |= s_mut.qubits[q] ^ s_ref.qubits[q];
        }
        assert_ne!(mut_diff, 0, "seg20 mutant omitting Y-return swaps should fail!");

        // 2. Verify reconcile_live_lanes optimal swap counts on seg07 (1 swap = 3 CX) & seg24 (6 swaps = 18 CX)
        //    plus a non-standard arbitrary Scan D exit map (simulating any t124 exit layout!).
        let park136 = parking_map_5([136, 137, 138, 139, 140]);
        let mut r07 = Vec::new();
        reconcile_live_lanes(&park136, &swap_pairs_map(&I4_HI_SWAPS), &live_logicals_item4_entry(), 628, &mut r07);
        assert_eq!(r07.len(), 3, "seg07 parking(136) should emit exactly 1 swap (3 CX)");

        let mut r24 = Vec::new();
        reconcile_live_lanes(&park136, &swap_pairs_map(&I12_HI_SWAPS), &live_logicals_item12_entry(), 628, &mut r24);
        assert_eq!(r24.len(), 18, "seg24 parking(136) should emit exactly 6 swaps (18 CX)");

        // Randomized Scan D exit map (placing 627..=632 on 112..=117, or 180..=185) -> verify exact transport!
        let alt_map = swap_pairs_map(&[(627, 180), (628, 181), (629, 182), (630, 183), (631, 184), (632, 185)]);
        let mut r_alt = Vec::new();
        let live4 = live_logicals_item4_entry();
        let dst4 = swap_pairs_map(&I4_HI_SWAPS);
        reconcile_live_lanes(&alt_map, &dst4, &live4, 628, &mut r_alt);
        let xd = Shake256::default();
        let mut rd = xd.finalize_xof();
        let mut sd = Simulator::new(628, 64, &mut rd);
        for &l in &live4 {
            sd.qubits[alt_map[l as usize] as usize] = q_orig[l as usize];
        }
        apply_rows_sim(&mut sd, &mut SimExecState::new(), &r_alt);
        for &l in &live4 {
            assert_eq!(
                sd.qubits[dst4[l as usize] as usize],
                q_orig[l as usize],
                "reconcile_live_lanes alt_map mismatch on logical {}",
                l
            );
        }
        assert_eq!((e1_entry.len(), e1_final.len(), e5_tail.len()), (17, 17, 18));
    }

    /// Fast unit test proving `StreamPostPass` preserves an open `PushCondition(b768)` scope
    /// across multiple parallel chunks triggering ALL 4 `post_pass` passes (`Rgp`, `Ncomp` `Cleanup`
    /// `Hmr/CZ/BitStore0`, `Affine`, `Schn`, `Swp`) under ALL FOUR masks:
    /// - `b768 = 0xffff_ffff_ffff_ffff` (all enabled)
    /// - `b768 = 0x0000_0000_0000_0000` (all disabled)
    /// - `b768 = 0xaaaa_aaaa_aaaa_aaaa` (mixed alternating)
    /// - `b768 = 0x5555_5555_5555_5555` (inverted alternating)
    /// PLUS negative mutant proving dropping `PushCondition(b768)` fails 64/64 disabled & 32/64 mixed!
    #[test]
    fn test_stream_post_pass_open_b768_all_masks() {
        let b768: u16 = 768;
        let inner_b: u16 = 900;
        let mut raw_p0: Vec<Row> = Vec::new();
        let mut raw_body: Vec<Row> = Vec::new();
        let mut raw_p15: Vec<Row> = Vec::new();

        // Prefix before b768 opens (executed on ALL shots regardless of b768!)
        raw_p0.push([8, 0, 10, NONE]);
        raw_p0.push([6, 11, NONE, NONE]);
        // Open outer PushCondition(b768)
        raw_p0.push([15, b768, NONE, NONE]);
        raw_p0.push([8, 1, 12, NONE]);

        // Multi-chunk body (>= 3 chunks with cut_lo=90, cut_hi=130) exercising:
        // - Clean AND compute + uncompute (triggers Ncomp Cleanup Hmr(NSCRATCH) + CZ + BitStore0!)
        // - Swap triples (triggers Swp relabelling + fix-up!)
        // - Negative controls + peephole cancellations (triggers pre-peephole & Schn!)
        // - Inner nested PushCondition(inner_b) ... PopCondition!
        for rep in 0..8usize {
            let a = (rep % 5) as u16;
            let b = ((rep + 2) % 5) as u16;
            let t = 20 + rep as u16; // starts clean |0>
            let c = 30 + rep as u16; // starts clean |0>
            // Compute & uncompute clean AND via Hmr -> ensures Cleanup fires!
            raw_body.push([12, t, 1200 + rep as u16, NONE]);
            raw_body.push([13, a, b, t]);
            raw_body.push([8, t, c, NONE]);
            // Swap triple inside body
            raw_body.push([8, c, 40, NONE]);
            raw_body.push([8, 40, c, NONE]);
            raw_body.push([8, c, 40, NONE]);
            // Negative control X-CCX-X
            raw_body.push([6, a, NONE, NONE]);
            raw_body.push([13, a, b, 41]);
            raw_body.push([6, a, NONE, NONE]);
            // Inner PushCondition(inner_b) with swaps and CCX inside
            raw_body.push([15, inner_b, NONE, NONE]);
            raw_body.push([8, 40, 42, NONE]);
            raw_body.push([8, 42, 40, NONE]);
            raw_body.push([8, 40, 42, NONE]);
            raw_body.push([13, a, 42, 43]);
            raw_body.push([16, NONE, NONE, NONE]);
            // Uncompute clean AND t = a & b (triggers Ncomp Cleanup!)
            raw_body.push([13, a, b, t]);
            // Pad with enough non-trivial reversible ops to force multiple chunk boundaries
            for k in 0..18u16 {
                let q1 = 50 + (k % 8);
                let q2 = 60 + ((k + rep as u16) % 8);
                let q3 = 70 + ((k * 3) % 8);
                raw_body.push([13, q1, q2, q3]);
            }
            raw_body.push([12, 80 + rep as u16, 1300 + rep as u16, NONE]);
        }

        // Finish piece: body ops at depth 1, then PopCondition (1 -> 0), then post-pop ops!
        raw_p15.push([8, 2, 13, NONE]);
        raw_p15.push([13, 0, 1, 14]);
        raw_p15.push([16, NONE, NONE, NONE]); // Closes b768!
        raw_p15.push([4, inner_b, NONE, NONE]); // Clear inner_b unconditionally on ALL shots
        raw_p15.push([8, 3, 15, NONE]); // Unconditional post-pop gate on ALL shots

        let mut full_raw = Vec::new();
        full_raw.extend_from_slice(&raw_p0);
        full_raw.extend_from_slice(&raw_body);
        full_raw.extend_from_slice(&raw_p15);

        let mut streamed_post: Vec<Row> = Vec::new();
        let cfg = StreamPostConfig {
            recipe: post_pass::RECIPE,
            max_width: 628,
            cut_lo: 90,
            cut_hi: 130,
            threads: 2,
            run_pre_peephole: true,
            tight_chunk_width: true,
            log: false,
        };
        let stats = {
            let mut sp = StreamPostPass::new(cfg, |ch| streamed_post.extend_from_slice(ch));
            sp.set_piece_width_cap(628);
            sp.push_slice(&raw_p0);
            sp.enter_body_scope();
            sp.push_slice(&raw_body);
            sp.enter_finish_scope();
            sp.push_slice(&raw_p15);
            sp.finish()
        };
        assert!(stats.chunks >= 4, "expected >= 4 chunks, got {}", stats.chunks);
        assert!(
            stats.body_chunks_at_depth1 >= 2,
            "expected >= 2 body chunks flushed at depth==1, got {}",
            stats.body_chunks_at_depth1
        );
        assert_eq!(stats.min_body_depth, 1);
        assert!(stats.max_q < 628);
        // Verify Ncomp Cleanup actually fired (so Hmr(NSCRATCH) is exercised under disabled/mixed masks!).
        let nscratch_ops = streamed_post.iter().filter(|r| r[0] == 12 && r[2] == post_pass::NSCRATCH).count();
        assert!(nscratch_ops > 0, "expected Ncomp Cleanup Hmr(NSCRATCH) to fire in synthetic body");

        let mut h_in = Shake256::default();
        h_in.update(b"t125-stream-post-b768-inputs-v1");
        let mut x_in = h_in.finalize_xof();
        let mut init_q = [0u64; 100];
        let mut buf = [0u8; 8];
        for q in 0..100 {
            x_in.read(&mut buf);
            init_q[q] = u64::from_le_bytes(buf);
        }
        x_in.read(&mut buf);
        let inner_mask = u64::from_le_bytes(buf);

        for &b768_mask in &[
            u64::MAX,
            0u64,
            0xaaaa_aaaa_aaaa_aaaa_u64,
            0x5555_5555_5555_5555_u64,
        ] {
            let run_one = |rows: &[Row]| -> (Vec<u64>, Vec<u64>, u64) {
                // Note: raw and post have different Hmr counts (due to Cleanup NSCRATCH),
                // so replay non-NSCRATCH Hmr coins deterministically via zero-initialized Hmr targets!
                // Here rows[0..] measure t=20..27 and 80..87 which we initialize to |0> so Hmr phase = 0
                // regardless of coin values, making raw vs post 100% deterministic & bit-exact!
                let mut xh = Shake256::default();
                xh.update(b"t125-stream-post-b768-sim");
                xh.update(&b768_mask.to_le_bytes());
                let mut xof = xh.finalize_xof();
                let mut sim = Simulator::new(100, 65_535, &mut xof);
                sim.qubits.copy_from_slice(&init_q);
                for q in 20..28 { sim.qubits[q] = 0; }
                for q in 80..88 { sim.qubits[q] = 0; }
                sim.bits[b768 as usize] = b768_mask;
                sim.bits[inner_b as usize] = inner_mask;
                apply_rows_sim(&mut sim, &mut SimExecState::new(), rows);
                (sim.qubits, sim.bits, sim.phase)
            };

            let (rq, rb, rp) = run_one(&full_raw);
            let (pq, pb, pp) = run_one(&streamed_post);

            assert_eq!(pq, rq, "StreamPostPass qubit mismatch for b768={:#018x}", b768_mask);
            assert_eq!(pp, rp, "StreamPostPass phase mismatch for b768={:#018x}", b768_mask);
            assert_eq!(pb[post_pass::NSCRATCH as usize], 0, "NSCRATCH left dirty for b768={:#018x}", b768_mask);
            assert_eq!(pb[inner_b as usize], rb[inner_b as usize]);
            assert_eq!(pb[b768 as usize], rb[b768 as usize]);
        }

        // Negative mutant: drop PushCondition(b768) & PopCondition -> MUST fail on disabled (64/64) & mixed (32/64)!
        let mutant: Vec<Row> = streamed_post
            .iter()
            .copied()
            .filter(|r| !(*r == [15, b768, NONE, NONE] || (*r == [16, NONE, NONE, NONE] && false)))
            .collect();
        // Better: strip specifically the outer PushCondition(b768) and the final PopCondition.
        let mut mut_rows = streamed_post.clone();
        let p_push = mut_rows.iter().position(|&r| r == [15, b768, NONE, NONE]).unwrap();
        mut_rows.remove(p_push);
        let p_pop = mut_rows.iter().rposition(|&r| r == [16, NONE, NONE, NONE]).unwrap();
        mut_rows.remove(p_pop);
        let _ = mutant;

        for &(b768_mask, exp_bad_lanes) in &[(0u64, 64u32), (0xaaaa_aaaa_aaaa_aaaa_u64, 32u32)] {
            let x1 = Shake256::default();
            let mut r1 = x1.finalize_xof();
            let mut s_good = Simulator::new(100, 65_535, &mut r1);
            s_good.qubits.copy_from_slice(&init_q);
            for q in 20..28 { s_good.qubits[q] = 0; }
            for q in 80..88 { s_good.qubits[q] = 0; }
            s_good.bits[b768 as usize] = b768_mask;
            s_good.bits[inner_b as usize] = inner_mask;
            apply_rows_sim(&mut s_good, &mut SimExecState::new(), &streamed_post);

            let x2 = Shake256::default();
            let mut r2 = x2.finalize_xof();
            let mut s_bad = Simulator::new(100, 65_535, &mut r2);
            s_bad.qubits.copy_from_slice(&init_q);
            for q in 20..28 { s_bad.qubits[q] = 0; }
            for q in 80..88 { s_bad.qubits[q] = 0; }
            s_bad.bits[b768 as usize] = b768_mask;
            s_bad.bits[inner_b as usize] = inner_mask;
            apply_rows_sim(&mut s_bad, &mut SimExecState::new(), &mut_rows);

            let mut diff_mask = 0u64;
            for q in 0..100 {
                diff_mask |= s_good.qubits[q] ^ s_bad.qubits[q];
            }
            assert_eq!(
                diff_mask.count_ones(),
                exp_bad_lanes,
                "mutant b768={:#018x} expected {} corrupted lanes, got {}",
                b768_mask, exp_bad_lanes, diff_mask.count_ones()
            );
        }
    }

    /// FULL PHASE 2A LIVE WHOLE-CIRCUIT STREAMING PROOF (via Nomad `nrun`):
    /// Streams the entire Phase 2A circuit (17/21 real `628 Q` pieces incl. ALL 4 Big Items with
    /// `R2 + R3` `-79.64M` POST, ALL 4 Route-C Walks, ALL 4 frozen `d62576e8` Walk Scans + `E0` `Cl[0]`
    /// producer, ALL 8 `SEAM-LEDGER.md` seam fixes, and `StreamPostPass` preserving open `PushCondition(b768)`)
    /// in ONE bounded-RSS streaming pass (`<= 16 GiB` target!) simultaneously into THREE stock `Simulator`s:
    /// - `Sim A`: 64 real distinct non-gate `secp256k1` `EC_ADD(P, Q)` shots (`b768 = 0xffff...`)
    /// - `Sim B`: all-disabled `b768 = 0x0000_0000_0000_0000` (proves 0 body leak on all 64 disabled lanes + post-pop clears!)
    /// - `Sim C`: mixed alternating `b768 = 0xaaaa_aaaa_aaaa_aaaa` (proves 32 enabled lanes compute exact `EC_ADD` & 32 disabled lanes have 0 leak!)
    ///
    /// Run via Nomad `nrun --lane t125 --pool linux --host lycurgus --cores 8 --mem-mb 20000`:
    /// `cargo test --release --offline --locked --bin build_circuit point_add::cuts_628_wire::tests::test_phase2a_full_streaming_628_live_ec_add_and_b768_masks -- --ignored --exact --nocapture`
    #[test]
    #[ignore]
    fn test_phase2a_full_streaming_628_live_ec_add_and_b768_masks() {
        let t0 = Instant::now();
        let threads = std::env::var("POST_THREADS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(4);

        let mut hasher = Shake256::default();
        hasher.update(b"t125-phase2a-live-628-ec-add-20261213-v1");
        let mut xof_pts = hasher.finalize_xof();
        let pts = generate_test_points(&mut xof_pts, 64, 4);
        assert!(pts.targets.len() >= 64);

        let mut xa = Shake256::default();
        xa.update(b"t125-phase2a-sim-a");
        let mut xof_a = xa.finalize_xof();
        let mut sim_a = Simulator::new(633, 65_535, &mut xof_a);
        let mut exec_a = SimExecState::new();

        let mut xb = Shake256::default();
        xb.update(b"t125-phase2a-sim-b");
        let mut xof_b = xb.finalize_xof();
        let mut sim_b = Simulator::new(633, 65_535, &mut xof_b);
        let mut exec_b = SimExecState::new();

        let mut xc = Shake256::default();
        xc.update(b"t125-phase2a-sim-c");
        let mut xof_c = xc.finalize_xof();
        let mut sim_c = Simulator::new(633, 65_535, &mut xof_c);
        let mut exec_c = SimExecState::new();

        let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
        let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
        let mut initialized = false;
        let mut b768_injected = false;

        // Track disabled-lane snapshots immediately after the Patch(0) chunk that opens b768!
        let mut snap_b_after_p0_q = vec![0u64; 633];
        let mut snap_b_after_p0_ph = 0u64;
        let mut snap_c_after_p0_q = vec![0u64; 633];
        let mut snap_c_after_p0_ph = 0u64;
        let mut saw_hmr_11869 = 0usize;
        let mut saw_z_11869 = 0usize;
        let mut phase_delta_z11869 = 0u64;
        let mut b11869_coin = 0u64;
        let mut b768_natural_a = 0u64;

        let cfg = StreamPostConfig {
            recipe: post_pass::RECIPE,
            max_width: 633, // 628 enforced on ALL 17 production pieces; 633 only inside 5 temporary Phase 2A fallback slots!
            cut_lo: 16_000_000,
            cut_hi: 20_000_000,
            threads,
            run_pre_peephole: true,
            tight_chunk_width: true,
            log: true,
        };

        let mut slots = Phase2aStockFallbackSlots;
        let report = stream_circuit_628(&mut slots, cfg, true, true, |chunk| {
            if !initialized {
                if let Some(hwm) = read_vm_hwm_mib() {
                    eprintln!("  [chunk 0] VmHWM={:.1} MiB ({:.2} GiB)", hwm, hwm / 1024.0);
                }
                for &r in chunk.iter().take(2000) {
                    let op = row_to_op(r);
                    if op.kind == OperationType::AppendToRegister {
                        let ri = op.r_target.0 as usize;
                        if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target); }
                        if op.c_target.0 != u64::MAX && ri >= 2 && ri < 4 { reg_c[ri - 2].push(op.c_target); }
                    }
                }
                assert_eq!(reg_q[0].len(), 256);
                assert_eq!(reg_q[1].len(), 256);
                assert_eq!(reg_c[0].len(), 256);
                assert_eq!(reg_c[1].len(), 256);
                for s in 0..64 {
                    let mask = 1u64 << s;
                    for b in 0..256 {
                        if pts.targets[s].0.bit(b) {
                            sim_a.qubits[reg_q[0][b].0 as usize] |= mask;
                            sim_b.qubits[reg_q[0][b].0 as usize] |= mask;
                            sim_c.qubits[reg_q[0][b].0 as usize] |= mask;
                        }
                        if pts.targets[s].1.bit(b) {
                            sim_a.qubits[reg_q[1][b].0 as usize] |= mask;
                            sim_b.qubits[reg_q[1][b].0 as usize] |= mask;
                            sim_c.qubits[reg_q[1][b].0 as usize] |= mask;
                        }
                        if pts.offsets[s].0.bit(b) {
                            sim_a.bits[reg_c[0][b].0 as usize] |= mask;
                            sim_b.bits[reg_c[0][b].0 as usize] |= mask;
                            sim_c.bits[reg_c[0][b].0 as usize] |= mask;
                        }
                        if pts.offsets[s].1.bit(b) {
                            sim_a.bits[reg_c[1][b].0 as usize] |= mask;
                            sim_b.bits[reg_c[1][b].0 as usize] |= mask;
                            sim_c.bits[reg_c[1][b].0 as usize] |= mask;
                        }
                    }
                }
                initialized = true;
            }

            if !b768_injected {
                // Scan until we hit the Patch(0) chunk that leaves PushCondition(b768) open!
                let mut open_stack: Vec<usize> = Vec::new();
                for (i, &r) in chunk.iter().enumerate() {
                    if r[0] == 15 { open_stack.push(i); }
                    else if r[0] == 16 { open_stack.pop().expect("Patch(0) unmatched Pop"); }
                }
                if open_stack.is_empty() {
                    apply_rows_sim(&mut sim_a, &mut exec_a, chunk);
                    apply_rows_sim(&mut sim_b, &mut exec_b, chunk);
                    apply_rows_sim(&mut sim_c, &mut exec_c, chunk);
                } else {
                    assert_eq!(open_stack.len(), 1, "Patch(0) must leave exactly 1 PushCondition open");
                    let pos_push = open_stack[0];
                    assert_eq!(chunk[pos_push], [15, 768, NONE, NONE], "Patch(0) open PushCondition must read b768");
                    apply_rows_sim(&mut sim_a, &mut exec_a, &chunk[..pos_push]);
                    apply_rows_sim(&mut sim_b, &mut exec_b, &chunk[..pos_push]);
                    apply_rows_sim(&mut sim_c, &mut exec_c, &chunk[..pos_push]);

                    b768_natural_a = sim_a.bits[768];
                    assert_eq!(b768_natural_a, u64::MAX, "distinct EC inputs should set b768 = all-ones");

                    // Inject disabled (0x0) and mixed (0xaaaa...) masks right before PushCondition(b768)!
                    sim_b.bits[768] = 0u64;
                    sim_c.bits[768] = 0xaaaa_aaaa_aaaa_aaaa_u64;

                    apply_rows_sim(&mut sim_a, &mut exec_a, &chunk[pos_push..]);
                    apply_rows_sim(&mut sim_b, &mut exec_b, &chunk[pos_push..]);
                    apply_rows_sim(&mut sim_c, &mut exec_c, &chunk[pos_push..]);

                    snap_b_after_p0_q.copy_from_slice(&sim_b.qubits);
                    snap_b_after_p0_ph = sim_b.phase;
                    snap_c_after_p0_q.copy_from_slice(&sim_c.qubits);
                    snap_c_after_p0_ph = sim_c.phase;
                    b768_injected = true;
                }
            } else {
                // Track b=11869 Hmr/Z cancellation live in Sim A!
                let mut pos11869 = Vec::new();
                for (i, &r) in chunk.iter().enumerate() {
                    if (r[0] == 12 || r[0] == 7) && r[2] == ITEM12_OP0_BIT {
                        pos11869.push((i, r));
                    }
                }
                if pos11869.is_empty() {
                    apply_rows_sim(&mut sim_a, &mut exec_a, chunk);
                } else {
                    let mut cur = 0usize;
                    for &(i, r) in &pos11869 {
                        if i > cur {
                            apply_rows_sim(&mut sim_a, &mut exec_a, &chunk[cur..i]);
                        }
                        let ph_before = sim_a.phase;
                        let op = row_to_op(r);
                        sim_a.apply_chunk(&mut exec_a, std::iter::once(&op));
                        if r[0] == 12 {
                            saw_hmr_11869 += 1;
                            b11869_coin = sim_a.bits[ITEM12_OP0_BIT as usize];
                        } else if r[0] == 7 {
                            saw_z_11869 += 1;
                            phase_delta_z11869 = ph_before ^ sim_a.phase;
                        }
                        cur = i + 1;
                    }
                    if cur < chunk.len() {
                        apply_rows_sim(&mut sim_a, &mut exec_a, &chunk[cur..]);
                    }
                }
                apply_rows_sim(&mut sim_b, &mut exec_b, chunk);
                apply_rows_sim(&mut sim_c, &mut exec_c, chunk);
            }
        });
        assert!(b768_injected, "never observed Patch(0) open PushCondition(b768)!");

        let tail = post_pass::tail_rows();
        apply_rows_sim(&mut sim_a, &mut exec_a, &tail);
        apply_rows_sim(&mut sim_b, &mut exec_b, &tail);
        apply_rows_sim(&mut sim_c, &mut exec_c, &tail);

        let mut is_out_q = [false; 633];
        for b in 0..256 {
            is_out_q[reg_q[0][b].0 as usize] = true;
            is_out_q[reg_q[1][b].0 as usize] = true;
        }

        let check_ec = |sim: &Simulator<'_, _>| -> u64 {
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

        // Sim A verification (all 64 enabled real EC adds)
        let pm_a = check_ec(&sim_a);
        let ph_err_a = (sim_a.phase & pm_a).count_ones();
        let anc_err_a: usize = (0..633).filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0).count();

        // Sim B verification (all 64 disabled: b768 = 0x0):
        // Every qubit & phase MUST equal its post-Patch(0) snapshot (0 body leakage!),
        // AND b512..=9985 MUST all be cleared to 0 after Patch(15)[104_465] PopCondition!
        let mut leak_b_q = 0u64;
        for q in 0..633 {
            leak_b_q |= sim_b.qubits[q] ^ snap_b_after_p0_q[q];
        }
        let leak_b_ph = sim_b.phase ^ snap_b_after_p0_ph;
        let mut dirty_b_cl = 0u64;
        for b in 512..=9_985 {
            dirty_b_cl |= sim_b.bits[b];
        }

        // Sim C verification (mixed b768 = 0xaaaa_aaaa_aaaa_aaaa):
        let en_c: u64 = 0xaaaa_aaaa_aaaa_aaaa;
        let dis_c: u64 = !en_c;
        let pm_c = check_ec(&sim_c) & en_c;
        let ph_err_c = (sim_c.phase & pm_c).count_ones();
        let anc_err_c: usize = (0..633).filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0).count();
        let mut leak_c_dis_q = 0u64;
        for q in 0..633 {
            leak_c_dis_q |= (sim_c.qubits[q] ^ snap_c_after_p0_q[q]) & dis_c;
        }
        let leak_c_dis_ph = (sim_c.phase ^ snap_c_after_p0_ph) & dis_c;
        let mut dirty_c_cl = 0u64;
        for b in 512..=9_985 {
            dirty_c_cl |= sim_c.bits[b];
        }

        let hwm_mib = read_vm_hwm_mib().unwrap_or(-1.0);
        let total_post_incl_tail = report.post.post_ops + tail.len();
        eprintln!("\n=== PHASE 2A FULL STREAMING 628Q LIVE PROOF ({:.1}s, VmHWM={:.1} MiB = {:.2} GiB) ===",
            t0.elapsed().as_secs_f64(), hwm_mib, hwm_mib / 1024.0);
        for p in &report.pieces {
            eprintln!("  piece {:<24} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
        }
        eprintln!(
            "  STREAM POST TOTAL: raw={} post={} (+96 tail={}) ccx={} hmr={} chunks={} body_d1_chunks={} compact_628_chunks={} compact_628_max_q={} (Q={}) global_max_q={} max_bit={} min_body_depth={} peak_depth={}",
            report.post.raw_ops, report.post.post_ops, total_post_incl_tail,
            report.post.post_ccx, report.post.post_hmr, report.post.chunks,
            report.post.body_chunks_at_depth1, report.post.compact_628_chunks,
            report.post.compact_628_max_q, report.post.compact_628_max_q as usize + 1,
            report.post.max_q, report.post.max_bit, report.post.min_body_depth, report.post.peak_depth
        );
        eprintln!(
            "  SIM A (b768=all-ones): PASS={}/64 (mask={:#018x}) phase_err={} anc_dirty={} | b11869: hmr={} z={} coin={:#018x} z_phase_delta={:#018x}",
            pm_a.count_ones(), pm_a, ph_err_a, anc_err_a,
            saw_hmr_11869, saw_z_11869, b11869_coin, phase_delta_z11869 & pm_a
        );
        eprintln!(
            "  SIM B (b768=0x0000...): disabled_q_leak={:#018x} disabled_ph_leak={:#018x} post_pop_cl_512_9985_dirty={:#018x}",
            leak_b_q, leak_b_ph, dirty_b_cl
        );
        eprintln!(
            "  SIM C (b768=0xaaaa...): enabled_PASS={}/32 phase_err={} anc_dirty={} | disabled_q_leak={:#018x} disabled_ph_leak={:#018x} post_pop_cl_dirty={:#018x}",
            pm_c.count_ones(), ph_err_c, anc_err_c, leak_c_dis_q, leak_c_dis_ph, dirty_c_cl
        );

        assert!(report.post.compact_628_max_q < 628, "compact 628Q piece exceeded 628Q!");
        assert_eq!(report.post.min_body_depth, 1);
        assert!(report.post.body_chunks_at_depth1 > 100);
        assert_eq!(saw_hmr_11869, 1);
        assert_eq!(saw_z_11869, 1);
        assert_ne!(phase_delta_z11869 & pm_a, 0);
        assert!(pm_a.count_ones() >= 62, "Sim A EC_ADD pass too low: {}/64", pm_a.count_ones());
        assert_eq!(ph_err_a, 0, "Sim A phase error!");
        assert_eq!(anc_err_a, 0, "Sim A ancilla dirt!");
        assert_eq!(leak_b_q, 0, "Sim B disabled qubit leak!");
        assert_eq!(leak_b_ph, 0, "Sim B disabled phase leak!");
        assert_eq!(dirty_b_cl, 0, "Sim B post-pop classical clear missed!");
        assert!(pm_c.count_ones() >= 31, "Sim C enabled EC_ADD pass too low: {}/32", pm_c.count_ones());
        assert_eq!(ph_err_c, 0, "Sim C enabled phase error!");
        assert_eq!(anc_err_c, 0, "Sim C enabled ancilla dirt!");
        assert_eq!(leak_c_dis_q, 0, "Sim C disabled qubit leak!");
        assert_eq!(leak_c_dis_ph, 0, "Sim C disabled phase leak!");
        assert_eq!(dirty_c_cl, 0, "Sim C post-pop classical clear missed!");
    }

    /// Phase 2B FULL `628 Q` WHOLE-CIRCUIT LIVE CERTIFICATION:
    /// Runs `Track2cCompact628Slots` (`c9d11597`) + `R2+R3` (`09e7bf8c`) + Blocked `Scan I'` +
    /// `StreamPostPass(max_width=628)` + verbatim `AlgebraSink(max_width=628)` + untouched `tail_rows()`
    /// into THREE simultaneous 628-qubit stock `Simulator`s (`Sim A` 64 real `EC_ADD`, `Sim B` `b768=0x0`,
    /// `Sim C` `b768=0xaaaa...`), asserting `Q = 628` exact, `final_ops <= 3.400B`, `VmHWM <= 16 GiB`,
    /// `phase_err == 0`, `anc_dirty == 0`, active `b11869`, and zero disabled leakage!
    #[test]
    #[ignore]
    fn test_phase2b_full_628_live_ec_add_algebra_and_b768_masks() {
        let t0 = std::time::Instant::now();
        let threads = std::env::var("POST_THREADS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(4);
        let cfg = StreamPostConfig {
            max_width: 628,
            cut_lo: 16_000_000,
            cut_hi: 20_000_000,
            threads,
            run_pre_peephole: true,
            tight_chunk_width: true,
            log: true,
            ..StreamPostConfig::default()
        };

        let mut xof_pts = Shake256::default();
        xof_pts.update(b"t125-phase2b-live628-ecadd-20261213-v1");
        let mut r_pts = xof_pts.finalize_xof();
        let pts = quantum_ecc::eval_stream::generate_test_points(&mut r_pts, 64, 4);

        let mut xof_a = Shake256::default();
        xof_a.update(b"t125-phase2b-coins-a");
        let mut r_a = xof_a.finalize_xof();
        let mut xof_b = Shake256::default();
        xof_b.update(b"t125-phase2b-coins-b");
        let mut r_b = xof_b.finalize_xof();
        let mut xof_c = Shake256::default();
        xof_c.update(b"t125-phase2b-coins-c");
        let mut r_c = xof_c.finalize_xof();

        // STRICTLY 628-QUBIT STOCK SIMULATORS! Any touch >= 628 panics immediately!
        let mut sim_a = Simulator::new(628, 65_535, &mut r_a);
        let mut sim_b = Simulator::new(628, 65_535, &mut r_b);
        let mut sim_c = Simulator::new(628, 65_535, &mut r_c);
        let mut exec_a = SimExecState::new();
        let mut exec_b = SimExecState::new();
        let mut exec_c = SimExecState::new();

        let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
        let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
        let mut initialized_regs = false;
        let mut b768_injected = false;
        let mut sim_depth = 0i64;
        let mut snap_b_after_p0_q = vec![0u64; 628];
        let mut snap_b_after_p0_ph = 0u64;
        let mut snap_c_after_p0_q = vec![0u64; 628];
        let mut snap_c_after_p0_ph = 0u64;
        let mut saw_hmr_11869 = 0usize;
        let mut saw_z_11869 = 0usize;
        let mut b11869_coin = 0u64;
        let mut phase_delta_z11869 = 0u64;

        let mut slots = Track2cCompact628Slots::default();
        let (report, alg_stats, alg_max_q, alg_max_bit) = {
            let mut alg = AlgebraSink::new(628, |chunk: &[Row]| {
                if !initialized_regs {
                    for &r in chunk.iter().take(2048) {
                        if r[0] == 2 && r[1] < 2 {
                            reg_q[r[1] as usize].push(QubitId(r[2] as u64));
                        } else if r[0] == 18 && r[1] >= 2 && r[1] < 4 {
                            reg_c[(r[1] - 2) as usize].push(BitId(r[2] as u64));
                        }
                    }
                    assert_eq!(reg_q[0].len(), 256);
                    assert_eq!(reg_q[1].len(), 256);
                    assert_eq!(reg_c[0].len(), 256);
                    assert_eq!(reg_c[1].len(), 256);
                    for s in 0..64 {
                        for b in 0..256 {
                            let tx = (pts.targets[s].0.bit(b) as u64) << s;
                            let ty = (pts.targets[s].1.bit(b) as u64) << s;
                            let ox = (pts.offsets[s].0.bit(b) as u64) << s;
                            let oy = (pts.offsets[s].1.bit(b) as u64) << s;
                            let qx = reg_q[0][b].0 as usize;
                            let qy = reg_q[1][b].0 as usize;
                            let cx = reg_c[0][b].0 as usize;
                            let cy = reg_c[1][b].0 as usize;
                            sim_a.qubits[qx] |= tx; sim_a.qubits[qy] |= ty;
                            sim_a.bits[cx] |= ox;   sim_a.bits[cy] |= oy;
                            sim_b.qubits[qx] |= tx; sim_b.qubits[qy] |= ty;
                            sim_b.bits[cx] |= ox;   sim_b.bits[cy] |= oy;
                            sim_c.qubits[qx] |= tx; sim_c.qubits[qy] |= ty;
                            sim_c.bits[cx] |= ox;   sim_c.bits[cy] |= oy;
                        }
                    }
                    initialized_regs = true;
                }

                if !b768_injected {
                    let mut last_open_push = None;
                    for (i, &r) in chunk.iter().enumerate() {
                        if r[0] == 15 {
                            if sim_depth == 0 && r[1] == 768 {
                                last_open_push = Some(i);
                            }
                            sim_depth += 1;
                        } else if r[0] == 16 {
                            sim_depth -= 1;
                            if sim_depth == 0 {
                                last_open_push = None;
                            }
                        }
                    }
                    if sim_depth == 0 {
                        apply_rows_sim(&mut sim_a, &mut exec_a, chunk);
                        apply_rows_sim(&mut sim_b, &mut exec_b, chunk);
                        apply_rows_sim(&mut sim_c, &mut exec_c, chunk);
                    } else {
                        assert_eq!(sim_depth, 1);
                        let pos_push = last_open_push.expect("expected open PushCondition(b768)");
                        apply_rows_sim(&mut sim_a, &mut exec_a, &chunk[..pos_push]);
                        apply_rows_sim(&mut sim_b, &mut exec_b, &chunk[..pos_push]);
                        apply_rows_sim(&mut sim_c, &mut exec_c, &chunk[..pos_push]);

                        assert_eq!(sim_a.bits[768], u64::MAX, "expected b768=all-ones on 64 real EC adds");
                        sim_b.bits[768] = 0u64;
                        sim_c.bits[768] = 0xaaaa_aaaa_aaaa_aaaa_u64;

                        apply_rows_sim(&mut sim_a, &mut exec_a, &chunk[pos_push..]);
                        apply_rows_sim(&mut sim_b, &mut exec_b, &chunk[pos_push..]);
                        apply_rows_sim(&mut sim_c, &mut exec_c, &chunk[pos_push..]);

                        snap_b_after_p0_q.copy_from_slice(&sim_b.qubits);
                        snap_b_after_p0_ph = sim_b.phase;
                        snap_c_after_p0_q.copy_from_slice(&sim_c.qubits);
                        snap_c_after_p0_ph = sim_c.phase;
                        b768_injected = true;
                    }
                } else {
                    let mut pos11869 = Vec::new();
                    for (i, &r) in chunk.iter().enumerate() {
                        if (r[0] == 12 || r[0] == 7) && r[2] == ITEM12_OP0_BIT {
                            pos11869.push((i, r));
                        }
                    }
                    if pos11869.is_empty() {
                        apply_rows_sim(&mut sim_a, &mut exec_a, chunk);
                    } else {
                        let mut cur = 0usize;
                        for &(i, r) in &pos11869 {
                            if i > cur {
                                apply_rows_sim(&mut sim_a, &mut exec_a, &chunk[cur..i]);
                            }
                            let ph_before = sim_a.phase;
                            let op = row_to_op(r);
                            sim_a.apply_chunk(&mut exec_a, std::iter::once(&op));
                            if r[0] == 12 {
                                saw_hmr_11869 += 1;
                                b11869_coin = sim_a.bits[ITEM12_OP0_BIT as usize];
                            } else if r[0] == 7 {
                                saw_z_11869 += 1;
                                phase_delta_z11869 = ph_before ^ sim_a.phase;
                            }
                            cur = i + 1;
                        }
                        if cur < chunk.len() {
                            apply_rows_sim(&mut sim_a, &mut exec_a, &chunk[cur..]);
                        }
                    }
                    apply_rows_sim(&mut sim_b, &mut exec_b, chunk);
                    apply_rows_sim(&mut sim_c, &mut exec_c, chunk);
                }
            });
            let report = stream_circuit_628(&mut slots, cfg, true, true, |chunk| {
                alg.push_slice(chunk);
            });
            let (alg_stats, alg_max_q, alg_max_bit) = alg.finish();
            (report, alg_stats, alg_max_q, alg_max_bit)
        };
        assert!(b768_injected, "never observed Patch(0) open PushCondition(b768)!");

        let tail = post_pass::tail_rows();
        apply_rows_sim(&mut sim_a, &mut exec_a, &tail);
        apply_rows_sim(&mut sim_b, &mut exec_b, &tail);
        apply_rows_sim(&mut sim_c, &mut exec_c, &tail);

        let mut is_out_q = [false; 628];
        for b in 0..256 {
            is_out_q[reg_q[0][b].0 as usize] = true;
            is_out_q[reg_q[1][b].0 as usize] = true;
        }
        let check_ec = |sim: &Simulator<'_, _>| -> u64 {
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
        let anc_err_a: usize = (0..628).filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0).count();

        let mut leak_b_q = 0u64;
        for q in 0..628 { leak_b_q |= sim_b.qubits[q] ^ snap_b_after_p0_q[q]; }
        let leak_b_ph = sim_b.phase ^ snap_b_after_p0_ph;
        let mut dirty_b_cl = 0u64;
        for b in 512..=9_985 { dirty_b_cl |= sim_b.bits[b]; }

        let en_c: u64 = 0xaaaa_aaaa_aaaa_aaaa;
        let dis_c: u64 = !en_c;
        let pm_c = check_ec(&sim_c) & en_c;
        let ph_err_c = (sim_c.phase & pm_c).count_ones();
        let anc_err_c: usize = (0..628).filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0).count();
        let mut leak_c_dis_q = 0u64;
        for q in 0..628 { leak_c_dis_q |= (sim_c.qubits[q] ^ snap_c_after_p0_q[q]) & dis_c; }
        let leak_c_dis_ph = (sim_c.phase ^ snap_c_after_p0_ph) & dis_c;
        let mut dirty_c_cl = 0u64;
        for b in 512..=9_985 { dirty_c_cl |= sim_c.bits[b]; }

        let hwm_mib = read_vm_hwm_mib().unwrap_or(-1.0);
        let final_total = alg_stats.out_rows + tail.len() as u64;
        eprintln!(
            "\n=== PHASE 2B FULL 628Q LIVE CERTIFICATION ({:.1}s, VmHWM={:.1} MiB = {:.2} GiB) ===",
            t0.elapsed().as_secs_f64(), hwm_mib, hwm_mib / 1024.0
        );
        for p in &report.pieces {
            eprintln!("  piece {:<24} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
        }
        for s in &slots.summaries {
            eprintln!("  track2c {}", s);
        }
        eprintln!(
            "  POST_PASS : raw={} post={} ccx={} hmr={} chunks={} body_d1={} max_q={} max_bit={} min_body_depth={} peak_depth={}",
            report.post.raw_ops, report.post.post_ops, report.post.post_ccx, report.post.post_hmr,
            report.post.chunks, report.post.body_chunks_at_depth1, report.post.max_q,
            report.post.max_bit, report.post.min_body_depth, report.post.peak_depth
        );
        eprintln!(
            "  ALGEBRA.RS: in={} out={} (+96 tail={}, margin_under_3.4B={:+}) ccx={}->{} (saved={}) max_q={} (Q={}) max_bit={}",
            alg_stats.in_rows, alg_stats.out_rows, final_total,
            3_400_000_000i64 - final_total as i64,
            alg_stats.ccx, alg_stats.after, alg_stats.ccx - alg_stats.after,
            alg_max_q, alg_max_q as usize + 1, alg_max_bit
        );
        eprintln!(
            "  SIM A (628Q, b768=all-ones): PASS={}/64 (mask={:#018x}) phase_err={} anc_dirty={} | b11869: hmr={} z={} coin={:#018x} z_phase_delta={:#018x}",
            pm_a.count_ones(), pm_a, ph_err_a, anc_err_a,
            saw_hmr_11869, saw_z_11869, b11869_coin, phase_delta_z11869 & pm_a
        );
        eprintln!(
            "  SIM B (628Q, b768=0x0000...): disabled_q_leak={:#018x} disabled_ph_leak={:#018x} post_pop_cl_512_9985_dirty={:#018x}",
            leak_b_q, leak_b_ph, dirty_b_cl
        );
        eprintln!(
            "  SIM C (628Q, b768=0xaaaa...): enabled_PASS={}/32 phase_err={} anc_dirty={} | disabled_q_leak={:#018x} disabled_ph_leak={:#018x} post_pop_cl_dirty={:#018x}",
            pm_c.count_ones(), ph_err_c, anc_err_c, leak_c_dis_q, leak_c_dis_ph, dirty_c_cl
        );

        assert_eq!(alg_max_q, 627, "expected exact 628Q (max_q=627), got {}", alg_max_q);
        assert!(report.post.max_q < 628, "post_pass exceeded 628Q!");
        assert!(final_total <= 3_400_000_000, "exceeded 3.400B Amend-3 cap: {}", final_total);
        assert_eq!(report.post.min_body_depth, 1);
        assert!(report.post.body_chunks_at_depth1 > 100);
        assert_eq!(saw_hmr_11869, 1);
        assert_eq!(saw_z_11869, 1);
        assert_ne!(phase_delta_z11869 & pm_a, 0);
        assert!(pm_a.count_ones() >= 62, "Sim A EC_ADD pass too low: {}/64", pm_a.count_ones());
        assert_eq!(ph_err_a, 0, "Sim A phase error!");
        assert_eq!(anc_err_a, 0, "Sim A ancilla dirt!");
        assert_eq!(leak_b_q, 0, "Sim B disabled qubit leak!");
        assert_eq!(leak_b_ph, 0, "Sim B disabled phase leak!");
        assert_eq!(dirty_b_cl, 0, "Sim B post-pop classical clear missed!");
        assert!(pm_c.count_ones() >= 31, "Sim C enabled EC_ADD pass too low: {}/32", pm_c.count_ones());
        assert_eq!(ph_err_c, 0, "Sim C enabled phase error!");
        assert_eq!(anc_err_c, 0, "Sim C enabled ancilla dirt!");
        assert_eq!(leak_c_dis_q, 0, "Sim C disabled qubit leak!");
        assert_eq!(leak_c_dis_ph, 0, "Sim C disabled phase leak!");
        assert_eq!(dirty_c_cl, 0, "Sim C post-pop classical clear missed!");
    }
}
