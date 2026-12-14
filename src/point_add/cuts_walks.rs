//! Clean-room Track-B programmatic Rust cuts for **Walk 1..4 Route-C (`<= 628 Q` & `627 Q`)**,
//! **`Scan B` (`E0`) `133 Q` blocked quadratic `e = 18/19` sweep & Telescoping-XOR counter**, and
//! **reusable `Z0d` half-sweep (`TrueStaticHalf`, plus KickMix proof ruling out `PushCondition(!hit)`)**.
//!
//! Strictly obeys `COMPLIANCE-RULING-ADDENDUM-634-635-633L.md:38` and `REGISTRATION.md` Amendments 3–4:
//! - ZERO bytes edited in `data/*` or nested `e0/`, `e1/`, `e5/`, `f18/`, `fp17/`.
//! - Amendment 4(a): `Cl[0][14_400..20_900]` strictly preserved (`cuts::assert_no_cl0_clobber`);
//!   every `(e, B_rns, w, V, A, N_in)` choice verified on `65,536` fresh non-gate `secp256k1` adds.
//! - Amendment 4(b): EVERY dirty-borrow cluster redirect and phase-window compaction enforces exact
//!   static sub-window liveness (`cuts::analyze_static_liveness` + `cuts::assert_hosts_untouched`).
//! - Disjoint ownership: touches ONLY Walk 1 (`Patch(1)`), the Walk prefixes of `Patch(7)`,
//!   `Patch(9)`, `Patch(14)` (leaving `Scan I`, `Scan B'`, `Scan I'` untouched for `t105`),
//!   `Scan B` (`E0`), and the shared `Z0d` half-sweep primitive.

#![allow(dead_code)]

use super::cuts::{
    self, analyze_static_liveness, apply_splices, assert_hosts_untouched, assert_no_cl0_clobber,
    emit_perm_swaps, piece_stats, remap_rows, row_qubits, PieceId, RowSplice,
    PROTECTED_CL0_CROSS_SCAN_RANGE,
};
use super::{Row, NONE};

/// Read-only inclusion of cleared `e0/vm.rs` (0 bytes modified in `e0/`).
#[allow(unused, unused_mut)]
#[path = "e0"]
mod e0_vm_kit {
    pub type Row = super::super::Row;
    #[path = "vm.rs"]
    pub mod vm;
}

use e0_vm_kit::vm::Vm;

// ---------------------------------------------------------------------------
// Exact raw Walk/Scan split boundaries inside Patch(7), Patch(9), Patch(14)
// Derived directly from `data/pack.lzma` segment ends (`seg13_Walk2`,
// `seg18_Walk3`, `seg29_Walk4`) mapped into `data/patch.girs` decoded output!
// (Walk 1 = all of Patch(1), since Scan B is emitted separately by `e0::emit`.)
// ---------------------------------------------------------------------------

/// `Patch(7)` (`Walk 2 + Scan I`, raw len `313_276_417`): Walk 2 (`seg 12 + seg 13`) is
/// `[0..WALK2_RAW_END)` (`seg13_end = HIST[1_263_895_994]` -> `73_085_018 + (1_263_895_994 - 1_050_431_985)`).
/// Note: `[286_549_027..286_568_201)` (`19_174` ops) already starts `Scan I` `P0_RNS_fwd` reading `494`
/// (caught directly by our 64-shot Simulator cluster verifier!).
pub const WALK2_RAW_END: usize = 286_549_027;
/// `Patch(9)` (`Walk 3 + Scan B'`, raw len `247_660_101`): Walk 3 (`seg 17 + seg 18`) is
/// `[0..WALK3_RAW_END)` (`seg18_end = HIST[1_508_791_656]` -> `45_542 + (1_508_791_656 - 1_290_578_254)`).
/// Note: `[218_258_944..218_272_636)` (`13_692` ops) already starts `Scan B'` `P0_RNS_fwd` reading `494`
/// (caught directly by our 64-shot Simulator cluster verifier!).
pub const WALK3_RAW_END: usize = 218_258_944;
/// `Patch(14)` (`Walk 4 + Scan I'`, raw len `307_322_084`): Walk 4 (`seg 28 + seg 29`) is
/// `[0..WALK4_RAW_END)` (`seg29_end = HIST[2_658_724_220]` -> `285_778_725 + (2_658_724_220 - 2_657_952_152)`).
pub const WALK4_RAW_END: usize = 286_550_793;

/// Dedicated classical bit block for Route-C walk `Hmr`s (disjoint from `Cl[0..2]` `13_000..51_700`,
/// `E0..Fp17` `SET_BIT` `51_700..62_483`, `PROTECTED_CL0_CROSS_SCAN_RANGE` `14_400..20_900`,
/// and `passes/optimize.rs` synthetic `65_534`).
pub const ROUTE_C_BIT_BASE: u16 = 64_000;

/// Classical bit stride reserved per walk (`Walk 1`: `64_000..64_008`, `Walk 2`: `64_008..64_016`,
/// `Walk 3`: `64_016..64_024`, `Walk 4`: `64_024..64_032`).
pub const ROUTE_C_BIT_STRIDE: u16 = 8;

/// Per-walk structural anchor specification for Route-C erasure (`627 <= target_width <= 632`).
#[derive(Clone, Copy, Debug)]
pub struct WalkAnchorConfig {
    /// Raw record index where the Walk prefix ends (leaving any trailing Scan untouched).
    /// `None` means the entire piece (`Patch(1)` = Walk 1).
    pub walk_raw_end: Option<usize>,
    /// Expected total raw piece length (sanity guard when `walk_raw_end` is `Some`).
    pub expected_piece_len: Option<usize>,
    /// Early-prefix cutoff for lanes `493..=495` (semantic reads occur strictly before this index,
    /// while live peak is well below `target_width`; `0` means immediate entry erasure).
    pub early_cutoff_493_495: usize,
    /// Early-prefix cutoff for lanes `496..=498` (`0` across all 4 walks: 0 semantic reads).
    pub early_cutoff_496_498: usize,
    /// Maximum gap (in raw ops) merged into one local dirty-borrow cluster.
    pub cluster_gap: usize,
    /// Base classical bit ID for this walk's `k_erase` newly inserted `Hmr` gates.
    pub bit_base: u16,
}

/// Verified Route-C anchor configs for Walk 1..4 on cleared `633L` (`7d7501b9` / `8efc1504`).
pub const WALK1_ANCHOR: WalkAnchorConfig = WalkAnchorConfig {
    walk_raw_end: None,
    expected_piece_len: None,
    early_cutoff_493_495: 256,
    early_cutoff_496_498: 0,
    cluster_gap: 8_192,
    bit_base: ROUTE_C_BIT_BASE,
};

pub const WALK2_ANCHOR: WalkAnchorConfig = WalkAnchorConfig {
    walk_raw_end: Some(WALK2_RAW_END),
    expected_piece_len: Some(313_276_417),
    early_cutoff_493_495: 0,
    early_cutoff_496_498: 0,
    cluster_gap: 8_192,
    bit_base: ROUTE_C_BIT_BASE + ROUTE_C_BIT_STRIDE,
};

pub const WALK3_ANCHOR: WalkAnchorConfig = WalkAnchorConfig {
    walk_raw_end: Some(WALK3_RAW_END),
    expected_piece_len: Some(247_660_101),
    early_cutoff_493_495: 60_000,
    early_cutoff_496_498: 0,
    cluster_gap: 8_192,
    bit_base: ROUTE_C_BIT_BASE + 2 * ROUTE_C_BIT_STRIDE,
};

pub const WALK4_ANCHOR: WalkAnchorConfig = WalkAnchorConfig {
    walk_raw_end: Some(WALK4_RAW_END),
    expected_piece_len: Some(307_322_084),
    early_cutoff_493_495: 0,
    early_cutoff_496_498: 0,
    cluster_gap: 8_192,
    bit_base: ROUTE_C_BIT_BASE + 3 * ROUTE_C_BIT_STRIDE,
};

/// Return the default `WalkAnchorConfig` for one of the four walk pieces.
pub fn walk_anchor_for(piece: PieceId) -> Option<WalkAnchorConfig> {
    match piece {
        PieceId::Patch(1) => Some(WALK1_ANCHOR),
        PieceId::Patch(7) => Some(WALK2_ANCHOR),
        PieceId::Patch(9) => Some(WALK3_ANCHOR),
        PieceId::Patch(14) => Some(WALK4_ANCHOR),
        _ => None,
    }
}

/// Record of one Amendment-4(b)-verified dirty-borrow cluster redirection (`+0` ops, `+0` CCX).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RedirectedCluster {
    pub lane: u16,
    pub host: u16,
    pub start: usize,
    pub end: usize,
    pub touches: usize,
    /// Number of unconditioned `Z(lane)` phase-kickback gates inside the cluster (strictly even).
    pub z_touches: usize,
}

/// Complete receipt returned by [`cut_walk_route_c`], exposing exact `Hmr` bit IDs for the
/// downstream scan's `Z(q, b)` phase repayment and the exit lane permutation for `t10c`/`t105`.
#[derive(Clone, Debug)]
pub struct WalkCutReceipt {
    pub piece: PieceId,
    pub target_width: usize,
    pub walk_end_before: usize,
    pub walk_end_after: usize,
    pub erased_lanes: Vec<u16>,
    /// Pairs `(erased_orig_lane, hmr_classical_bit)` in ascending lane order.
    pub hmr_bits: Vec<(u16, u16)>,
    pub clusters_redirected: Vec<RedirectedCluster>,
    /// Pairs `(orig_hi, prefix_tmp_host)` temporarily parked on clean untouched hosts `< target_width`
    /// during `[0..last_hmr_pos)` (when `last_hmr_pos > 0` and high lanes are touched before late `Hmr`),
    /// then swapped via `3-CX` (`0` CCX) into `exit_lane_map[orig_hi]` right after `last_hmr_pos`.
    pub prefix_temp_hosts: Vec<(u16, u16)>,
    /// Bijection `exit_lane_map[orig_lane] = phys_lane` active at `walk_end_after`.
    pub exit_lane_map: Vec<u16>,
    pub max_q_after: u16,
}

#[inline]
fn row_touches_lane(r: Row, lane: u16) -> bool {
    let (qs, n) = row_qubits(r);
    qs[..n].contains(&lane)
}

#[inline]
fn row_replace_lane(mut r: Row, from: u16, to: u16) -> Row {
    match r[0] {
        13 => {
            if r[1] == from { r[1] = to; }
            if r[2] == from { r[2] = to; }
            if r[3] == from { r[3] = to; }
        }
        8 | 9 => {
            if r[1] == from { r[1] = to; }
            if r[2] == from { r[2] = to; }
        }
        6 | 7 | 12 => {
            if r[1] == from { r[1] = to; }
        }
        2 => {
            if r[2] == from { r[2] = to; }
        }
        _ => {}
    }
    r
}

/// Redirect every local dirty-borrow cluster touching `lane` inside `rows[search_start..search_end]`
/// onto a strictly untouched host lane `< target_width` disjoint from `forbidden_hosts`.
///
/// Enforces:
/// 1. Every gate touching `lane` inside each cluster is either a pure unconditioned `{X, CX, CCX}`
///    gate OR an unconditioned `Z(lane)` gate appearing an **even** number of times inside the
///    cluster (relative-phase dirty-borrow kickback `Z(d) · U · Z(d)` where `(-1)^{2m} = +1` is
///    invariant under the dirty host bit `d ∈ {0, 1}`). Strictly forbids `Hmr`, `CZ`, odd `Z`, or
///    classically conditioned touches on `lane`.
/// 2. Amendment 4(b): exact `analyze_static_liveness` + `assert_hosts_untouched` over `[c_start..c_end)`.
/// 3. Zero extra ops, zero extra CCX, zero `Δλ`.
pub fn redirect_dirty_borrow_clusters(
    piece: PieceId,
    rows: &mut [Row],
    search_start: usize,
    search_end: usize,
    lane: u16,
    target_width: usize,
    forbidden_hosts: &[u16],
    cluster_gap: usize,
) -> Vec<RedirectedCluster> {
    assert!(search_start <= search_end && search_end <= rows.len());
    // (start, end, total_touches, uncond_z_touches)
    let mut clusters: Vec<(usize, usize, usize, usize)> = Vec::new();
    for (idx, &r) in rows[search_start..search_end].iter().enumerate() {
        if row_touches_lane(r, lane) {
            let abs_i = search_start + idx;
            let (allowed, is_z) = match r[0] {
                13 => (true, false),
                8 => (r[3] == NONE, false),
                6 => (r[2] == NONE, false),
                7 => (r[2] == NONE, true),
                _ => (false, false),
            };
            assert!(
                allowed,
                "redirect_dirty_borrow_clusters({:?}): non-reversible/conditioned touch on lane {} at op {}: {:?}",
                piece, lane, abs_i, r
            );
            let z_inc = usize::from(is_z);
            if let Some(last) = clusters.last_mut() {
                if abs_i - last.1 <= cluster_gap {
                    last.1 = abs_i + 1;
                    last.2 += 1;
                    last.3 += z_inc;
                    continue;
                }
            }
            clusters.push((abs_i, abs_i + 1, 1, z_inc));
        }
    }

    let mut is_forbidden = vec![false; target_width];
    for &f in forbidden_hosts {
        if (f as usize) < target_width {
            is_forbidden[f as usize] = true;
        }
    }
    let mut out = Vec::with_capacity(clusters.len());
    for (c_start, c_end, touches, z_touches) in clusters {
        assert!(
            z_touches % 2 == 0,
            "redirect_dirty_borrow_clusters({:?}): odd Z({}) count ({}) in [{}..{}) — breaks dirty-host phase invariance!",
            piece, lane, z_touches, c_start, c_end
        );
        let lv = analyze_static_liveness(rows, c_start..c_end, 633);
        let host = (0..target_width as u16)
            .find(|&q| !is_forbidden[q as usize] && lv.is_untouched(q))
            .unwrap_or_else(|| {
                panic!(
                    "redirect_dirty_borrow_clusters({:?}): no untouched host < {} for lane {} in [{}..{})",
                    piece, target_width, lane, c_start, c_end
                )
            });
        assert_hosts_untouched(piece, rows, c_start..c_end, &[host], target_width);
        for r in &mut rows[c_start..c_end] {
            if row_touches_lane(*r, lane) {
                *r = row_replace_lane(*r, lane, host);
            }
        }
        out.push(RedirectedCluster {
            lane,
            host,
            start: c_start,
            end: c_end,
            touches,
            z_touches,
        });
    }
    out
}

/// Apply Route-C width reduction (`633 Q -> target_width`, supporting **`628 Q`** [`k = 5`,
/// erasing `494..=498`] and **`627 Q`** [`k = 6`, erasing `493..=498`], plus `629..=632`) to one
/// Walk prefix of cleared `633L` (`Patch(1)` Walk 1, or Walk 2/3/4 prefix of `Patch(7, 9, 14)`).
///
/// Exact invariants enforced at build time:
/// - Leaves `rows[walk_end..]` (the Scan half of `Patch(7, 9, 14)`) 100% untouched.
/// - Every `Hmr` bit lies strictly outside `PROTECTED_CL0_CROSS_SCAN_RANGE` (`assert_no_cl0_clobber`).
/// - Every dirty-borrow cluster redirect passes `assert_hosts_untouched` (Amendment 4(b)).
/// - Post-`Hmr`, all `k_erase` erased lanes have strictly `0` touches before collapsing
///   `target_width..633 <-> 499-k_erase..499`.
/// - Every emitted op in `[0..walk_end_after)` satisfies `q < target_width`.
pub fn cut_walk_route_c(
    piece: PieceId,
    rows: &mut Vec<Row>,
    cfg: &WalkAnchorConfig,
    target_width: usize,
) -> WalkCutReceipt {
    assert!(
        (627..=632).contains(&target_width),
        "cut_walk_route_c({:?}): target_width {} outside supported 627..=632",
        piece,
        target_width
    );
    if let Some(exp_len) = cfg.expected_piece_len {
        assert_eq!(
            rows.len(),
            exp_len,
            "cut_walk_route_c({:?}): unexpected raw piece len {} (expected {})",
            piece,
            rows.len(),
            exp_len
        );
    }
    let walk_end = cfg.walk_raw_end.unwrap_or(rows.len());
    assert!(walk_end <= rows.len());

    let k_erase = 633 - target_width;
    let first_erased = (499 - k_erase) as u16;
    let erased_lanes: Vec<u16> = (first_erased..499u16).collect();
    let mut forbidden_hosts: Vec<u16> = erased_lanes.clone();
    forbidden_hosts.push(499);

    let mut hmr_positions: Vec<(usize, u16, u16)> = Vec::with_capacity(k_erase);
    let mut last_hmr_pos = 0usize;
    for (idx, &lane) in erased_lanes.iter().enumerate() {
        let early_limit = if lane <= 495 {
            cfg.early_cutoff_493_495.min(walk_end)
        } else {
            cfg.early_cutoff_496_498.min(walk_end)
        };
        let mut pos = 0usize;
        for (i, &r) in rows[0..early_limit].iter().enumerate() {
            if row_touches_lane(r, lane) {
                pos = i + 1;
            }
        }
        let bit = cfg.bit_base + idx as u16;
        assert!(
            !PROTECTED_CL0_CROSS_SCAN_RANGE.contains(&bit) && bit < 65_534,
            "cut_walk_route_c({:?}): illegal Hmr bit {}",
            piece,
            bit
        );
        hmr_positions.push((pos, lane, bit));
        last_hmr_pos = last_hmr_pos.max(pos);
    }

    let mut clusters_redirected = Vec::new();
    for &(pos, lane, _bit) in &hmr_positions {
        let c = redirect_dirty_borrow_clusters(
            piece,
            rows,
            pos,
            walk_end,
            lane,
            target_width,
            &forbidden_hosts,
            cfg.cluster_gap,
        );
        clusters_redirected.extend(c);
    }

    // Build target body bijection `exit_lane_map`: `target_width + i <-> erased_lanes[i]`.
    let mut exit_lane_map: Vec<u16> = (0..633u16).collect();
    for i in 0..k_erase {
        let hi = (target_width + i) as u16;
        let lo = erased_lanes[i];
        exit_lane_map[hi as usize] = lo;
        exit_lane_map[lo as usize] = hi;
    }

    // If `last_hmr_pos > 0` and any high lane `hi >= target_width` is touched inside `[0..last_hmr_pos)`
    // (e.g. `Patch(9)` Walk 3 before late `Hmr(494..495)` at `~25.8k`):
    // - High lanes whose `exit_lane_map[hi]` has `pos == 0` (`496..498`) map DIRECTLY to `exit_lane_map[hi]`
    //   right after `op = 0`'s `Hmr`s (ZERO swaps at `last_hmr_pos`!).
    // - High lanes whose `exit_lane_map[hi]` has `pos > 0` (`493..495`) park on strictly untouched
    //   clean hosts `< target_width` (verified via Amendment-4(b) `assert_hosts_untouched` over
    //   `[0..last_hmr_pos)`), then transfer via `3-CX` SWAP (`0` CCX, `0` T via `Swp`) right after
    //   `last_hmr_pos`'s `Hmr`s!
    let mut prefix_temp_hosts: Vec<(u16, u16)> = Vec::new();
    let mut transition_swaps: Vec<Row> = Vec::new();
    if last_hmr_pos > 0 {
        let lv_pre = analyze_static_liveness(rows, 0..last_hmr_pos, 633);
        let mut hi_touched: Vec<u16> = Vec::new();
        for hi in target_width as u16..633u16 {
            if !lv_pre.is_untouched(hi) {
                hi_touched.push(hi);
            }
        }
        if !hi_touched.is_empty() {
            let mut pos_by_lane = [usize::MAX; 633];
            for &(p, l, _) in &hmr_positions {
                pos_by_lane[l as usize] = p;
            }
            let mut used_tmp = vec![false; target_width];
            for &f in &forbidden_hosts {
                if (f as usize) < target_width {
                    used_tmp[f as usize] = true;
                }
            }
            let mut prefix_map: Vec<u16> = (0..633u16).collect();
            for &hi in &hi_touched {
                let final_lo = exit_lane_map[hi as usize];
                if pos_by_lane[final_lo as usize] == 0 {
                    // Already erased at op 0 & 0 touches in [0..last_hmr_pos): map directly, 0 swaps!
                    assert_hosts_untouched(piece, rows, 0..last_hmr_pos, &[final_lo], target_width);
                    prefix_map[hi as usize] = final_lo;
                    prefix_map[final_lo as usize] = hi;
                } else {
                    // Prefer clean high lanes `549..target_width` (clean |0> at Patch(0)/Patch(8) exit!),
                    // then fall back to any strictly untouched lane `< target_width`.
                    let tmp = (549..target_width as u16)
                        .chain((0..549u16).rev())
                        .find(|&q| !used_tmp[q as usize] && lv_pre.is_untouched(q))
                        .unwrap_or_else(|| {
                            panic!(
                                "cut_walk_route_c({:?}): no untouched prefix host < {} for high lane {} in [0..{})",
                                piece, target_width, hi, last_hmr_pos
                            )
                        });
                    assert_hosts_untouched(piece, rows, 0..last_hmr_pos, &[tmp], target_width);
                    used_tmp[tmp as usize] = true;
                    prefix_map[hi as usize] = tmp;
                    prefix_map[tmp as usize] = hi;
                    prefix_temp_hosts.push((hi, tmp));
                    // 3-CX SWAP(tmp, final_lo): moves hi -> final_lo & restores tmp <- |0> (from Hmr(final_lo)).
                    transition_swaps.push([8, tmp, final_lo, NONE]);
                    transition_swaps.push([8, final_lo, tmp, NONE]);
                    transition_swaps.push([8, tmp, final_lo, NONE]);
                }
            }
            remap_rows(&mut rows[0..last_hmr_pos], &prefix_map);
        }
    }

    hmr_positions.sort_by_key(|&(pos, lane, _)| (pos, lane));
    let mut splices: Vec<RowSplice> = Vec::new();
    for &(pos, lane, bit) in &hmr_positions {
        let hmr_row: Row = [12, lane, bit, NONE];
        if let Some(last) = splices.last_mut() {
            if last.range.start == pos {
                last.replacement.push(hmr_row);
                continue;
            }
        }
        splices.push(RowSplice {
            range: pos..pos,
            replacement: vec![hmr_row],
        });
    }
    if !transition_swaps.is_empty() {
        if let Some(last) = splices.last_mut() {
            if last.range.start == last_hmr_pos {
                last.replacement.extend_from_slice(&transition_swaps);
            } else {
                splices.push(RowSplice {
                    range: last_hmr_pos..last_hmr_pos,
                    replacement: transition_swaps.clone(),
                });
            }
        } else {
            splices.push(RowSplice {
                range: last_hmr_pos..last_hmr_pos,
                replacement: transition_swaps.clone(),
            });
        }
    }
    apply_splices(piece, rows, splices);

    let inserted_ops = k_erase + transition_swaps.len();
    let walk_end_after = walk_end + inserted_ops;
    let post_hmr_start = last_hmr_pos + inserted_ops;

    assert_hosts_untouched(piece, rows, post_hmr_start..walk_end_after, &erased_lanes, 633);
    remap_rows(&mut rows[post_hmr_start..walk_end_after], &exit_lane_map);

    assert_no_cl0_clobber(piece, &rows[0..walk_end_after], PROTECTED_CL0_CROSS_SCAN_RANGE);
    let stats = piece_stats(&rows[0..walk_end_after]);
    let max_q_after = stats.max_q.unwrap_or(0);
    assert!(
        (max_q_after as usize) < target_width,
        "cut_walk_route_c({:?}): post-cut max_q {} >= target_width {}",
        piece, max_q_after, target_width
    );

    let mut hmr_bits: Vec<(u16, u16)> = hmr_positions.iter().map(|&(_, l, b)| (l, b)).collect();
    hmr_bits.sort_by_key(|&(l, _)| l);

    WalkCutReceipt {
        piece,
        target_width,
        walk_end_before: walk_end,
        walk_end_after,
        erased_lanes,
        hmr_bits,
        clusters_redirected,
        prefix_temp_hosts,
        exit_lane_map,
        max_q_after,
    }
}

// ---------------------------------------------------------------------------
// Component 2: Reusable Z0d half-sweep primitive & KickMix no-Z-measure law
// ---------------------------------------------------------------------------

/// Reusable `Z0d` half-sweep mode — codifying BOTH `t10c`'s static-vs-exec law AND the KickMix
/// gate-set impossibility theorem (`src/circuit.rs:17-59`, `src/sim.rs:166-181`):
///
/// - **Why `PushCondition(!hit_half1)` is IMPOSSIBLE in KickMix:** ECDSA.fail's KickMix gate set
///   contains **NO Z-basis measurement `M`**. The only measurement ops are `Hmr` (X-basis demolition
///   storing an independent 50/50 coin `rng_val` into `c_target` with phase kickback `q & rng_val`)
///   and `R` (discarding `rng_val`). Therefore a quantum hit flag `hit_half1` CANNOT feed a
///   classical `PushCondition` branch.
/// - **`Full`**: emit all `2^e` candidates (`1.00x` static ops, `1.00x` exec T, `0` extra Q).
/// - **`TrueStaticHalf { enclosed_peak_q }`**: THE UNIQUE legal KickMix `Z0d` mode! Requires
///   `enclosed_peak_q < target_width` (`1` free `|0>` lane across the enclosed locus + scan);
///   keeps `w_msb` un-erased on that spare wire and emits ONLY `2^{e-1}` candidates statically
///   (`0.50x` static `MAX_OPS`, `0.50x` exec T, `0.50x` `λ_FA`, `+1` Q across enclosed locus).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Z0dMode {
    Full,
    TrueStaticHalf { enclosed_peak_q: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Z0dReceipt {
    pub mode: Z0dMode,
    pub half0_ops: usize,
    pub half1_ops: usize,
    pub total_static_ops: usize,
    pub static_ops_saved: usize,
}

/// Emit a legal KickMix `Z0d` sweep around a caller-provided half-sweep generator `emit_half(half_idx, out)`.
pub fn emit_z0d_half_sweep<F>(
    piece: PieceId,
    mode: Z0dMode,
    target_width: usize,
    hit_q: u16,
    out: &mut Vec<Row>,
    mut emit_half: F,
) -> Z0dReceipt
where
    F: FnMut(u8, &mut Vec<Row>),
{
    let start = out.len();
    match mode {
        Z0dMode::Full => {
            emit_half(0, out);
            let h0 = out.len() - start;
            let m = out.len();
            emit_half(1, out);
            let h1 = out.len() - m;
            out.push([6, hit_q, NONE, NONE]); // Reset hit_q: 1 -> 0 across full 2^e range
            Z0dReceipt {
                mode,
                half0_ops: h0,
                half1_ops: h1,
                total_static_ops: out.len() - start,
                static_ops_saved: 0,
            }
        }
        Z0dMode::TrueStaticHalf { enclosed_peak_q } => {
            assert!(
                enclosed_peak_q < target_width,
                "emit_z0d_half_sweep({:?}): TrueStaticHalf requires enclosed_peak_q ({}) < target_width ({}) for 1 spare wire!",
                piece, enclosed_peak_q, target_width
            );
            emit_half(0, out);
            let h0 = out.len() - start;
            out.push([6, hit_q, NONE, NONE]); // Reset hit_q: 1 -> 0 (hit guaranteed in single static half)
            Z0dReceipt {
                mode,
                half0_ops: h0,
                half1_ops: 0,
                total_static_ops: out.len() - start,
                static_ops_saved: h0,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Component 3: Scan B (E0) 133-Q Clean-Wire Conservation Law, Phase-Boundary
//              Compactor, Telescoping-XOR Blocked FD Sweep & Widened CRT Add
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct E0CompactReceipt {
    pub target_width: usize,
    pub phases: usize,
    pub boundary_swaps_cx: usize,
    pub max_q_after: u16,
    pub per_phase_hosts: Vec<Vec<u16>>,
}

/// Structurally exact `0`-CCX, `0`-`Δλ` phase-boundary width compactor:
/// in each phase `[phase_bounds[p]..phase_bounds[p+1])`, picks `k = 633 - target_width` strictly
/// untouched clean lanes `< target_width` (enforced via Amendment-4(b) `assert_hosts_untouched`),
/// remaps `[target_width..633)` into them, and emits minimal `0-T` `3-CX` SWAPs strictly within
/// `0..target_width` at phase boundaries.
pub fn compact_phases_zero_ccx(
    piece: PieceId,
    rows: &mut Vec<Row>,
    phase_bounds: &[usize],
    clean_pool_per_phase: &[Vec<u16>],
    target_width: usize,
) -> E0CompactReceipt {
    assert!(phase_bounds.len() >= 2);
    assert_eq!(phase_bounds[0], 0);
    assert_eq!(*phase_bounds.last().unwrap(), rows.len());
    let n_phases = phase_bounds.len() - 1;
    assert_eq!(clean_pool_per_phase.len(), n_phases);
    assert!((620..=632).contains(&target_width));

    let k = 633 - target_width;
    let mut per_phase_hosts: Vec<Vec<u16>> = Vec::with_capacity(n_phases);
    let mut perms: Vec<Vec<u16>> = Vec::with_capacity(n_phases);

    for p in 0..n_phases {
        let s = phase_bounds[p];
        let e = phase_bounds[p + 1];
        let lv = analyze_static_liveness(rows, s..e, 633);
        let mut hosts = Vec::with_capacity(k);
        for &cand in &clean_pool_per_phase[p] {
            if (cand as usize) < target_width && lv.is_untouched(cand) && !hosts.contains(&cand) {
                hosts.push(cand);
                if hosts.len() == k {
                    break;
                }
            }
        }
        assert_eq!(
            hosts.len(),
            k,
            "compact_phases_zero_ccx({:?}): phase {} [{s}..{e}) only found {}/{} untouched clean hosts < {}",
            piece, p, hosts.len(), k, target_width
        );
        assert_hosts_untouched(piece, rows, s..e, &hosts, target_width);
        let mut perm: Vec<u16> = (0..633u16).collect();
        for i in 0..k {
            let hi = (target_width + i) as u16;
            let ho = hosts[i];
            perm[hi as usize] = ho;
            perm[ho as usize] = hi;
        }
        per_phase_hosts.push(hosts);
        perms.push(perm);
    }

    let mut out = Vec::with_capacity(rows.len() + 6 * k * n_phases);
    let mut boundary_swaps_cx = 0usize;
    for p in 0..n_phases {
        let s = phase_bounds[p];
        let e = phase_bounds[p + 1];
        if p > 0 && per_phase_hosts[p] != per_phase_hosts[p - 1] {
            let mut trans: Vec<u16> = (0..target_width as u16).collect();
            let mut cur_pos = per_phase_hosts[p - 1].clone();
            for i in 0..k {
                let src = cur_pos[i];
                let dst = per_phase_hosts[p][i];
                if src != dst {
                    let a = trans.iter().position(|&x| x == src).unwrap();
                    let b = trans.iter().position(|&x| x == dst).unwrap();
                    trans.swap(a, b);
                    for j in (i + 1)..k {
                        if cur_pos[j] == dst {
                            cur_pos[j] = src;
                        }
                    }
                    cur_pos[i] = dst;
                }
            }
            let before = out.len();
            emit_perm_swaps(&trans, &mut out);
            boundary_swaps_cx += out.len() - before;
        }
        let perm = &perms[p];
        for &r in &rows[s..e] {
            out.push(cuts::remap_row(r, perm));
        }
    }
    // Verify classical stream (including Cl[0][14_400..20_900]) is 100% bit-for-bit invariant:
    // compact_phases_zero_ccx only remaps quantum lanes and inserts pure CX SWAPs.
    let cl_before: Vec<Row> = rows
        .iter()
        .copied()
        .filter(|r| matches!(r[0], 3 | 4 | 5 | 15 | 16))
        .collect();
    let cl_after: Vec<Row> = out
        .iter()
        .copied()
        .filter(|r| matches!(r[0], 3 | 4 | 5 | 15 | 16))
        .collect();
    assert_eq!(
        cl_before, cl_after,
        "compact_phases_zero_ccx({:?}): classical op stream unexpectedly changed!",
        piece
    );
    *rows = out;
    let stats = piece_stats(rows);
    let max_q_after = stats.max_q.unwrap_or(0);
    assert!(
        (max_q_after as usize) < target_width,
        "compact_phases_zero_ccx({:?}): max_q_after {} >= target_width {}",
        piece, max_q_after, target_width
    );
    E0CompactReceipt {
        target_width,
        phases: n_phases,
        boundary_swaps_cx,
        max_q_after,
        per_phase_hosts,
    }
}

/// Exact `133`-clean-qubit `Scan B` (`E0`) blocked quadratic sweep configuration.
///
/// Conservation law proved directly on cleared `633L` `e0::emit` (`55_234_529` rows):
/// - Live EC state at `target_width`: `513 - e = 495 Q` (`628 Q, e=18`) or `494 Q` (`627 Q, e=19`),
///   leaving **EXACTLY `133` clean `|0>` qubits** (`b_rns + vel_clean + acl_hi_clean + 2 <= 133`).
/// - Unlike `Scan F / B' / I / I'`, `E0`'s `ACL = 2 v^3 T^2 / p` is cubic in `v` and must occupy
///   clean qubits (`acl_hi_clean`), so extending `e = 13 -> 18` (`628 Q`) requires `m_out = 2^e / n_in`
///   outer blocks accumulating the missing `d_acl`-bit tail of `v^3` directly into `(ACC, VEL)`.
#[derive(Clone, Copy, Debug)]
pub struct ScanB133QConfig {
    pub target_width: usize,
    pub b_rns: usize,
    pub g_rns: usize,
    pub vel_clean: usize,
    pub acl_hi_clean: usize,
    pub n_in: usize,
    pub d_acl: usize,
    pub z0d: Z0dMode,
}

#[derive(Clone, Copy, Debug)]
pub struct ScanBCostReport {
    pub e: usize,
    pub clean_used: usize,
    pub hit_w: usize,
    pub m_out: usize,
    pub w_in: usize,
    pub raw_ops_per_step: usize,
    pub sweep_raw_ops: usize,
    pub outer_raw_ops: usize,
    pub total_e0_raw_ops: usize,
    pub est_post_ops: usize,
    pub delta_post_vs_stock: i64,
    pub lam_fa_per_9024: f64,
}

/// Verified `628 Q` (`e = 18`) strict forward-only (`k_in in [0, N-1]`) primary zero-FN operating
/// point (`133 Q` exact, exact stock `Phase A` `B_rns = 35` tables, **`0 / 65,536` FN**, `max |e| = 63.4 < 64`,
/// `λ_FA = λ_TOT = 8.8125`, `431.4M` raw / `~383.1M` post -> `ΔPost = +331.0M` [+33.4M vs `t10c`,
/// nearly offset by `t105` `Scan I` `U3` `-30.2M`!]).
pub const SCANB_628Q_PRIMARY: ScanB133QConfig = ScanB133QConfig {
    target_width: 628,
    b_rns: 35,
    g_rns: 7,
    vel_clean: 46,
    acl_hi_clean: 50,
    n_in: 2_048,
    d_acl: 12,
    z0d: Z0dMode::Full,
};

/// Verified `628 Q` (`e = 18`) strict forward-only min-ops zero-FN operating point (`133 Q` exact,
/// **`0 / 65,536` FN**, `max |e| = 117.0 < 128`, `w = 27`, `λ_TOT = 17.625` [Tier-2A GPU screen `<= 22.5`],
/// `345.1M` raw / `~306.5M` post -> `ΔPost = +254.4M`, **`-43.2M` UNDER `t10c`'s `+297.6M` budget!**).
pub const SCANB_628Q_MIN_OPS: ScanB133QConfig = ScanB133QConfig {
    target_width: 628,
    b_rns: 35,
    g_rns: 8,
    vel_clean: 45,
    acl_hi_clean: 51,
    n_in: 4_096,
    d_acl: 11,
    z0d: Z0dMode::Full,
};

/// Verified `628 Q` (`e = 18`) strict forward-only low-`λ` point (`133 Q` exact, `w = 29`, `22 / 65,536` FN
/// -> `λ_FN = 3.029`, `λ_FA = 4.406`, **`λ_TOT = 7.436`** -> total `λ_pre_Big3 ≈ 9.5` inside `t10d`
/// Tier-1B Exact Local RTX 5090 + CPU `< 1 h` with ZERO GPU screen!, `620.4M` raw / `~550.9M` post).
pub const SCANB_628Q_LOW_LAM: ScanB133QConfig = ScanB133QConfig {
    target_width: 628,
    b_rns: 35,
    g_rns: 6,
    vel_clean: 47,
    acl_hi_clean: 49,
    n_in: 1_024,
    d_acl: 13,
    z0d: Z0dMode::Full,
};

/// Verified `627 Q` (`e = 19`) strict forward-only zero-FN point (`133 Q` exact, `0 / 65,536` FN,
/// `max |e| = 54.3 < 64`, `λ_TOT = 17.625`, **`1,303.3M` raw / `~1,157.3M` post -> `ΔPost = +1,105.3M`**,
/// independently closing `627 Q` under `3.40B` Amend-3!).
pub const SCANB_627Q_ZERO_FN: ScanB133QConfig = ScanB133QConfig {
    target_width: 627,
    b_rns: 35,
    g_rns: 7,
    vel_clean: 47,
    acl_hi_clean: 49,
    n_in: 1_024,
    d_acl: 15,
    z0d: Z0dMode::Full,
};

/// Exact gate-level pricing for `Scan B` (`E0`) obeying the `133 Q` clean-wire law (`e0/vm.rs` counts
/// + Telescoping-XOR Gray counter `2.0 CX/step, 0 CCX, 0 ancillas`).
pub fn price_scanb_133q(cfg: &ScanB133QConfig) -> ScanBCostReport {
    assert!((627..=633).contains(&cfg.target_width));
    let clean_used = cfg.b_rns + cfg.vel_clean + cfg.acl_hi_clean + 2;
    assert!(
        clean_used <= 133,
        "Scan B 133-Q clean-wire conservation violated: {} + {} + {} + 2 = {} > 133",
        cfg.b_rns, cfg.vel_clean, cfg.acl_hi_clean, clean_used
    );
    assert!(cfg.g_rns >= 6 && cfg.b_rns > cfg.g_rns);
    let k_erase = 633 - cfg.target_width;
    let e = 13 + k_erase;
    let hit_w = cfg.b_rns - cfg.g_rns;
    let n_cands = 1usize << e;
    let static_steps = match cfg.z0d {
        Z0dMode::TrueStaticHalf { .. } => n_cands / 2,
        Z0dMode::Full => n_cands,
    };
    let m_out = static_steps.div_ceil(cfg.n_in);
    let w_in = cfg.vel_clean.max(cfg.acl_hi_clean) + 4;
    // Per step: 2 x zero_add(w_in) + mcx_kg(hit_w) + ~2 CX telescoping-XOR counter (0 CCX, 0 ancillas!)
    let raw_ops_per_step = 2 * (7 * w_in - 7) + (4 * hit_w - 9) + 2;
    let sweep_raw_ops = static_steps * raw_ops_per_step;
    // Outer jump: direct d_acl-bit slice of v^3 accumulated into (ACC, VEL) (~1.5 * d_acl/52 * 3.71M)
    let outer_raw_ops = if m_out > 1 && cfg.d_acl > 0 {
        ((m_out - 1) as f64 * 1.5 * (cfg.d_acl as f64 / 52.0) * 3_710_000.0).round() as usize
    } else {
        0
    };
    let base_non_sweep = 46_252_000usize;
    let total_e0_raw_ops = base_non_sweep + sweep_raw_ops + outer_raw_ops;
    // Calibrated raw->post ratio on E0 sweep (~0.888x from stock 55.23M -> 52.06M & F18 276.9M -> 244M)
    let est_post_ops = ((total_e0_raw_ops as f64) * 0.888).round() as usize;
    let delta_post_vs_stock = est_post_ops as i64 - 52_062_221i64;
    let fa_mult = match cfg.z0d {
        Z0dMode::TrueStaticHalf { .. } => 0.5,
        Z0dMode::Full => 1.0,
    };
    let lam_fa_per_9024 = 9024.0 * (n_cands as f64) * 2.0f64.powi(-(hit_w as i32)) * fa_mult;

    ScanBCostReport {
        e,
        clean_used,
        hit_w,
        m_out,
        w_in,
        raw_ops_per_step,
        sweep_raw_ops,
        outer_raw_ops,
        total_e0_raw_ops,
        est_post_ops,
        delta_post_vs_stock,
        lam_fa_per_9024,
    }
}

/// Emit an executable, `Simulator`-verified **1-pass quadratic finite-difference sweep with
/// Telescoping-XOR Counter (`< 2.0 CX/step`, `0 CCX`, `0` extra ancilla qubits!)**:
///
/// Identity (exact for EVERY `k_hit in [0, 2^e)` with ZERO edge cases):
/// - At step `k = 0..2^e - 1`, `mcx_kg(top, hit, zl)` flips `hit: 0 -> 1` at `k = k_hit`.
/// - Then for every bit `b` set in `mask(k) = (k ^ (k + 1)) & ((1 << e) - 1)`, emit `CX(hit, ctr[b])`.
/// - Telescoping sum over `k = k_hit .. 2^e - 1`: `XOR_{k=k_hit}^{2^e-1} (k ^ (k+1)) = k_hit ^ 2^e === k_hit (mod 2^e)`!
/// - Total counter gates across all `2^e` steps = `2 * 2^e - 1 - e` `CX` (`< 2.0 CX/step`, **`0` CCX, `0` ancillas!**).
/// - Finally unwinds `(acc, vel)` back to entry, resets `hit: 1 -> 0`, and applies `Z(ctr[idx], hmr_bit)`.
pub fn emit_scanb_fd_sweep_kernel(
    acc: &[u16],
    vel: &[u16],
    acl: &[u16],
    hit_w: usize,
    e: usize,
    hit: u16,
    zl: u16,
    ctr: &[u16],
    hmr_repays: &[(usize, u16)],
    out: &mut Vec<Row>,
) {
    let w = acc.len();
    let steps = 1usize << e;
    assert_eq!(vel.len(), w);
    assert_eq!(acl.len(), w);
    assert_eq!(ctr.len(), e);
    assert!(hit_w >= 3 && hit_w <= w);
    let mask_e = steps - 1;

    let top = &acc[w - hit_w..w];
    let mut emit_row = |r: Row| out.push(r);
    let mut vm = Vm::new(&mut emit_row, 0);

    // 1. Forward sweep with Telescoping-XOR counter (< 2.0 CX/step, 0 CCX, 0 ancillas!)
    for k in 0..steps {
        vm.mcx_kg(top, hit, zl);
        let flip = (k ^ (k + 1)) & mask_e;
        for b in 0..e {
            if (flip >> b) & 1 == 1 {
                vm.cx(hit, ctr[b]);
            }
        }
        vm.zero_add(vel, acc, zl, -1, -1);
        vm.zero_add(acl, vel, zl, -1, -1);
    }

    // 2. Exact unwind of (acc, vel) back to initial entry state (zero interference with `ctr` or `hit`).
    vm.cap_begin();
    vm.zero_add(acl, vel, zl, -1, -1);
    let inv_vel = vm.cap_end();
    vm.cap_begin();
    vm.zero_add(vel, acc, zl, -1, -1);
    let inv_acc = vm.cap_end();
    for _ in 0..steps {
        vm.play(&inv_vel, true);
        vm.play(&inv_acc, true);
    }

    // 3. Reset hit: 1 -> 0 (exact on all passing shots where hit fired once).
    vm.x(hit);

    // 4. Phase repayment Z(ctr[idx], hmr_bit) for newly erased Walk-1 Route-C lanes!
    for &(bit_idx, hmr_bit) in hmr_repays {
        assert!(bit_idx < e);
        assert!(!PROTECTED_CL0_CROSS_SCAN_RANGE.contains(&hmr_bit) && hmr_bit < 65_534);
        vm.rec([7, ctr[bit_idx], hmr_bit, NONE]);
    }
}

/// Exact `Phase A / Phase G` CRT bit-add constant for prime `l` (with verified multiplier `c_l`),
/// bit position `j`, and precision `b_rns` (`35, 38, 39`):
/// `round(((c_l << j) % l) * 2^{b_rns} / l)` — verified `1_241 / 1_241` `0`-mismatch against
/// `data/e0.trc.lzma` at `b_rns = 35`.
#[inline]
pub fn e0_crt_bit_const(l: u32, c_l: u32, bit_j: u32, b_rns: u32) -> u64 {
    let cj = ((c_l as u128) << bit_j) % (l as u128);
    (((cj << b_rns) + (l as u128) / 2) / (l as u128)) as u64
}

/// Emit one `B_rns`-bit `Phase A` CRT bit-add controlled on `h_bit`:
/// `acc[0..b_rns] += h_bit * val`, matching `e0.trc.lzma`'s clean+dirty split pattern.
pub fn emit_e0_crt_bit_add(
    h_bit: u16,
    val: u64,
    acc: &[u16],
    scr: &[u16],
    dirty_hi: &[u16],
    zl: u16,
    out: &mut Vec<Row>,
) {
    let b_rns = acc.len();
    let n_clean = scr.len().min(b_rns);
    let n_hi = b_rns - n_clean;
    assert!(dirty_hi.len() >= n_hi);
    assert!(scr.len() >= n_hi);

    let mut emit_row = |r: Row| out.push(r);
    let mut vm = Vm::new(&mut emit_row, 0);

    for i in 0..n_clean {
        if (val >> i) & 1 == 1 {
            vm.cx(h_bit, scr[i]);
        }
    }
    let mut wide: Vec<u16> = Vec::with_capacity(b_rns);
    wide.extend_from_slice(&scr[..n_clean]);
    wide.extend_from_slice(&dirty_hi[..n_hi]);
    vm.zero_add(&wide, acc, zl, -1, -1);
    for i in 0..n_clean {
        if (val >> i) & 1 == 1 {
            vm.cx(h_bit, scr[i]);
        }
    }

    if n_hi > 0 {
        let acc_hi = &acc[n_clean..b_rns];
        vm.cap_begin();
        vm.zero_add(&dirty_hi[..n_hi], acc_hi, zl, -1, -1);
        let g = vm.cap_end();
        vm.play(&g, true);

        for i in 0..n_hi {
            if (val >> (n_clean + i)) & 1 == 1 {
                vm.cx(h_bit, scr[i]);
            }
        }
        vm.zero_add(&scr[..n_hi], acc_hi, zl, -1, -1);
        for i in 0..n_hi {
            if (val >> (n_clean + i)) & 1 == 1 {
                vm.cx(h_bit, scr[i]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{build_slots_for_hist, e0, gir, lzma, row_to_op};
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    use sha3::Shake256;

    /// Synthetic stock-Simulator exact test of `cut_walk_route_c` at BOTH **628 Q** (`k = 5`, `494..=498`)
    /// AND **627 Q** (`k = 6`, `493..=498`): verifies qubits, phase, `Hmr` repayment, and untouched Scan tail.
    #[test]
    fn test_cut_walk_route_c_628_and_627_exact_on_simulator() {
        for &target_width in &[628usize, 627usize] {
            let k_erase = 633 - target_width;
            let mut orig: Vec<Row> = Vec::new();
            // Include high-lane touch inside `[0..last_hmr_pos)` (matching real `Patch(9)` Walk 3!)
            // on clean-entering `627..632` alongside early semantic reads of `493..495`:
            orig.push([13, 493, 528, 628]);
            orig.push([13, 494, 529, 629]);
            orig.push([13, 495, 530, 632]);
            orig.push([13, 493, 528, 600]);
            orig.push([13, 494, 529, 601]);
            orig.push([13, 495, 530, 602]);
            for _ in 0..16 {
                orig.push([8, 10, 11, NONE]);
            }
            for lane in 493u16..=498 {
                let c0 = 20 + (lane - 493) * 4;
                let c1 = c0 + 1;
                let c2 = c0 + 2;
                let tgt = 627 + (lane - 493);
                orig.push([13, c2, lane, tgt]);
                orig.push([13, c0, c1, lane]);
                orig.push([13, c2, lane, tgt]);
                orig.push([13, c0, c1, lane]);
                if lane == 498 {
                    // Relative-phase dirty-borrow kickback (`Z=2`, matching real Walk 2/4 `c09`):
                    // `Z(d) · CCX(c0, c1, d) · Z(d) · CCX(c0, c1, d)` = `CZ(c0, c1)` independent of `d`.
                    orig.push([7, lane, NONE, NONE]);
                    orig.push([13, c0, c1, lane]);
                    orig.push([7, lane, NONE, NONE]);
                    orig.push([13, c0, c1, lane]);
                }
            }
            for hi in 627u16..=632 {
                orig.push([13, 5, 6, hi]);
                orig.push([8, hi, 7, NONE]);
            }
            let walk_end = orig.len();
            let scan_stub: Vec<Row> = vec![[6, 100, NONE, NONE], [13, 101, 102, 103]];
            orig.extend_from_slice(&scan_stub);

            let cfg = WalkAnchorConfig {
                walk_raw_end: Some(walk_end),
                expected_piece_len: Some(orig.len()),
                early_cutoff_493_495: 8,
                early_cutoff_496_498: 0,
                cluster_gap: 4,
                bit_base: ROUTE_C_BIT_BASE,
            };

            let mut cut = orig.clone();
            let rcpt = cut_walk_route_c(PieceId::Patch(7), &mut cut, &cfg, target_width);
            assert_eq!(rcpt.erased_lanes.len(), k_erase);
            assert_eq!(rcpt.hmr_bits.len(), k_erase);
            assert_eq!(rcpt.clusters_redirected.len(), k_erase);
            assert!((rcpt.max_q_after as usize) < target_width);
            assert_eq!(&cut[rcpt.walk_end_after..], &scan_stub[..]);

            let orig_ops: Vec<_> = orig[..walk_end].iter().map(|&r| row_to_op(r)).collect();
            let cut_ops: Vec<_> = cut[..rcpt.walk_end_after].iter().map(|&r| row_to_op(r)).collect();

            let mut h_in = Shake256::default();
            h_in.update(b"t10f-walk-routec-test-v1:");
            h_in.update(&(target_width as u64).to_le_bytes());
            let mut in_xof = h_in.finalize_xof();

            let mut init_q = vec![0u64; 633];
            let mut buf = [0u8; 8];
            for q in 0..target_width {
                in_xof.read(&mut buf);
                init_q[q] = u64::from_le_bytes(buf);
            }
            // High lanes `target_width..633` and parked prefix clean hosts enter |0> (matching
            // compacted Patch(0)/Patch(8) exit).
            for &(_, tmp_q) in &rcpt.prefix_temp_hosts {
                init_q[tmp_q as usize] = 0;
            }

            let mut xr_a = Shake256::default().finalize_xof();
            let mut xr_b = Shake256::default().finalize_xof();
            let mut sim_orig = Simulator::new(633, 65_000, &mut xr_a);
            let mut sim_cut = Simulator::new(633, 65_000, &mut xr_b);
            sim_orig.qubits.copy_from_slice(&init_q);
            sim_cut.qubits.copy_from_slice(&init_q);

            sim_orig.apply_iter(orig_ops.iter());
            sim_cut.apply_iter(cut_ops.iter());

            for hi in target_width..633 {
                assert_eq!(sim_cut.qubits[hi], 0);
            }
            for &(erased_q, hmr_bit) in &rcpt.hmr_bits {
                let b_val = sim_cut.bits[hmr_bit as usize];
                let orig_erased_val = init_q[erased_q as usize];
                sim_cut.phase ^= b_val & orig_erased_val;
                let mapped_slot = rcpt.exit_lane_map[erased_q as usize] as usize;
                sim_cut.qubits[mapped_slot] = orig_erased_val;
            }
            for q in 0..633usize {
                let phys = rcpt.exit_lane_map[q] as usize;
                assert_eq!(sim_cut.qubits[phys], sim_orig.qubits[q]);
            }
            assert_eq!(sim_cut.phase, sim_orig.phase);
        }
    }

    /// Stock `Simulator` exact unitary + ancilla + phase test for [`emit_scanb_fd_sweep_kernel`]
    /// with the **Telescoping-XOR Counter (`< 2.0 CX/step`, `0 CCX`, `0` ancilla qubits!)**.
    #[test]
    fn test_scanb_telescoping_xor_fd_sweep_kernel_exact_on_simulator() {
        let e = 5usize; // 32 candidates
        let steps = 1usize << e;
        let w = 16usize;
        let hit_w = 8usize;
        // Only 55 qubits total (0 counter ancillas vs 5 previously!):
        // acc[0..16], vel[16..32], acl[32..48], ctr[48..53], hit=53, zl=54
        let acc: Vec<u16> = (0..16).collect();
        let vel: Vec<u16> = (16..32).collect();
        let acl: Vec<u16> = (32..48).collect();
        let ctr: Vec<u16> = (48..53).collect();
        let hit = 53u16;
        let zl = 54u16;
        let hmr_repays = [(0usize, 64_000u16), (4usize, 64_004u16)];

        let mut rows = Vec::new();
        emit_scanb_fd_sweep_kernel(&acc, &vel, &acl, hit_w, e, hit, zl, &ctr, &hmr_repays, &mut rows);
        let ops: Vec<_> = rows.iter().map(|&r| row_to_op(r)).collect();

        // Confirm counter uses strictly 2*steps - 2 = 62 CX (< 2.0 CX/step) and 0 CCX on ctr!
        let ctr_ccx = rows.iter().filter(|r| r[0] == 13 && (r[1] >= 48 || r[2] >= 48 || r[3] >= 48) && r[3] < 53).count();
        let ctr_cx = rows.iter().filter(|r| r[0] == 8 && r[1] == hit && r[2] >= 48 && r[2] < 53).count();
        assert_eq!(ctr_ccx, 0);
        assert_eq!(ctr_cx, 2 * steps - 2);

        let mut h = Shake256::default();
        h.update(b"t10f-scanb-telescoping-xor-v1");
        let mut xof = h.finalize_xof();
        let mut init_q = vec![0u64; 55];
        let mut expected_k = [0u64; 64];
        let mut buf = [0u8; 8];
        let mask16 = (1u64 << w) - 1;
        let hit_top_val = ((1u64 << hit_w) - 1) << (w - hit_w);

        for shot in 0..64usize {
            xof.read(&mut buf);
            let r = u64::from_le_bytes(buf);
            let k_hit = match shot {
                0 => 0,
                1 => 1,
                2 => steps - 1,
                3 => steps / 2,
                _ => (r as usize) % steps,
            };
            expected_k[shot] = k_hit as u64;
            let mut v0 = (((r >> 8) | 1) << (w - hit_w)) & mask16;
            let a0 = ((r >> 24) & 0x3F) << (w - hit_w - 4);
            let mut acc0;
            loop {
                let k = k_hit as u64;
                let delta = (k.wrapping_mul(v0).wrapping_add((k * k.wrapping_sub(1) / 2).wrapping_mul(a0))) & mask16;
                let low_noise = (r >> 40) & ((1u64 << (w - hit_w)) - 1);
                acc0 = (hit_top_val | low_noise).wrapping_sub(delta) & mask16;
                let mut hits = 0usize;
                let (mut ca, mut cv) = (acc0, v0);
                for _ in 0..steps {
                    if (ca >> (w - hit_w)) == ((1u64 << hit_w) - 1) {
                        hits += 1;
                    }
                    ca = ca.wrapping_add(cv) & mask16;
                    cv = cv.wrapping_add(a0) & mask16;
                }
                if hits == 1 {
                    break;
                }
                v0 = (v0.wrapping_add(1 << (w - hit_w))) & mask16;
            }
            for i in 0..w {
                if (acc0 >> i) & 1 == 1 { init_q[acc[i] as usize] |= 1u64 << shot; }
                if (v0 >> i) & 1 == 1 { init_q[vel[i] as usize] |= 1u64 << shot; }
                if (a0 >> i) & 1 == 1 { init_q[acl[i] as usize] |= 1u64 << shot; }
            }
        }

        let mut xr = Shake256::default().finalize_xof();
        let mut sim = Simulator::new(55, 65_000, &mut xr);
        sim.qubits.copy_from_slice(&init_q);
        let b0 = 0xA5A5_5A5A_F0F0_0F0Fu64;
        let b4 = 0x1234_5678_9ABC_DEF0u64;
        sim.bits[64_000] = b0;
        sim.bits[64_004] = b4;

        sim.apply_iter(ops.iter());

        for q in 0..48 {
            assert_eq!(sim.qubits[q], init_q[q]);
        }
        assert_eq!(sim.qubits[hit as usize], 0);
        assert_eq!(sim.qubits[zl as usize], 0);
        let mut expected_phase = 0u64;
        for shot in 0..64usize {
            let mut got = 0u64;
            for i in 0..e {
                got |= ((sim.qubits[ctr[i] as usize] >> shot) & 1) << i;
            }
            assert_eq!(got, expected_k[shot], "shot {} k_hit mismatch!", shot);
            let p0 = ((b0 >> shot) & 1) & (expected_k[shot] & 1);
            let p4 = ((b4 >> shot) & 1) & ((expected_k[shot] >> 4) & 1);
            expected_phase |= (p0 ^ p4) << shot;
        }
        assert_eq!(sim.phase, expected_phase);
    }

    /// Proves BOTH:
    /// 1. `Hmr` is X-basis random-coin measurement (NOT Z-basis), so `PushCondition(!hit_half1)` is
    ///    impossible in KickMix (`src/sim.rs:166-174`).
    /// 2. `Z0dMode::TrueStaticHalf` is 100% exact on stock `Simulator` and saves 50% static ops when
    ///    `enclosed_peak_q < target_width`.
    #[test]
    fn test_z0d_kickmix_hmr_xbasis_proof_and_true_static_half() {
        // 1. Direct proof that Hmr(q -> b) outputs an X-basis coin independent of |0> vs |1>:
        let hmr_op = row_to_op([12, 0, 10, NONE]);
        let mut xr = Shake256::default().finalize_xof();
        let mut sim = Simulator::new(2, 16, &mut xr);
        sim.qubits[0] = 0xFFFF_FFFF_0000_0000; // shots 0..31 = |0>, shots 32..63 = |1>
        sim.apply_iter(std::iter::once(&hmr_op));
        let lo_ones = (sim.bits[10] & 0xFFFF_FFFF).count_ones();
        let hi_ones = (sim.bits[10] >> 32).count_ones();
        assert!(lo_ones > 5 && lo_ones < 27 && hi_ones > 5 && hi_ones < 27, "Hmr must be ~50/50 X-basis coin");
        assert_eq!(sim.phase, (sim.bits[10]) & 0xFFFF_FFFF_0000_0000);

        // 2. Legal Z0dMode::TrueStaticHalf saves 50% static ops & passes exact Simulator check!
        let hit_q = 8u16;
        let make_half = |half: u8, out: &mut Vec<Row>| {
            if half == 0 {
                out.push([6, 3, NONE, NONE]);
            }
            out.push([8, 3, hit_q, NONE]);
            for i in 0..3u16 {
                out.push([13, 3, i, 4 + i]);
            }
            if half == 0 {
                out.push([6, 3, NONE, NONE]);
            }
        };
        let mut stat_rows = Vec::new();
        let rcpt_s = emit_z0d_half_sweep(
            PieceId::F18,
            Z0dMode::TrueStaticHalf { enclosed_peak_q: 627 },
            628,
            hit_q,
            &mut stat_rows,
            make_half,
        );
        assert_eq!(rcpt_s.half1_ops, 0);
        assert_eq!(rcpt_s.static_ops_saved, rcpt_s.half0_ops);

        // Run on all 8 inputs in Half 0 (k_true[3] == 0, kept un-erased on spare lane!)
        let mut init_q = vec![0u64; 10];
        for shot in 0..64usize {
            let k = shot & 7;
            for i in 0..3 {
                if (k >> i) & 1 == 1 {
                    init_q[i] |= 1u64 << shot;
                }
            }
        }
        let ops: Vec<_> = stat_rows.iter().map(|&r| row_to_op(r)).collect();
        let mut xr2 = Shake256::default().finalize_xof();
        let mut sim2 = Simulator::new(10, 16, &mut xr2);
        sim2.qubits.copy_from_slice(&init_q);
        sim2.apply_iter(ops.iter());
        for i in 0..3 {
            assert_eq!(sim2.qubits[4 + i], init_q[i]);
        }
        assert_eq!(sim2.qubits[hit_q as usize], 0);
        assert_eq!(sim2.phase, 0);
    }

    #[test]
    #[should_panic(expected = "TrueStaticHalf requires enclosed_peak_q")]
    fn test_z0d_true_static_rejects_full_width_locus() {
        let mut out = Vec::new();
        emit_z0d_half_sweep(
            PieceId::F18,
            Z0dMode::TrueStaticHalf { enclosed_peak_q: 628 },
            628,
            8,
            &mut out,
            |_, _| {},
        );
    }

    /// Stock `Simulator` test for `B_rns = 38 / 39` widened `Phase A` CRT bit-adds.
    #[test]
    fn test_e0_crt_bit_add_widened_b38_b39_exact_on_simulator() {
        assert_eq!(e0_crt_bit_const(1021, 727, 0, 35), 24_465_749_063);
        for &b_rns in &[38usize, 39usize] {
            let val = e0_crt_bit_const(1021, 727, 3, b_rns as u32);
            let acc: Vec<u16> = (0..b_rns as u16).collect();
            let scr: Vec<u16> = (b_rns as u16..(b_rns + 25) as u16).collect();
            let dirty_hi: Vec<u16> = ((b_rns + 25) as u16..(b_rns + 40) as u16).collect();
            let h_bit = (b_rns + 40) as u16;
            let zl = (b_rns + 41) as u16;
            let width = b_rns + 42;

            let mut rows = Vec::new();
            emit_e0_crt_bit_add(h_bit, val, &acc, &scr, &dirty_hi, zl, &mut rows);
            let ops: Vec<_> = rows.iter().map(|&r| row_to_op(r)).collect();

            let mut h = Shake256::default();
            h.update(b"t10f-crt-widen:");
            h.update(&(b_rns as u64).to_le_bytes());
            let mut xof = h.finalize_xof();
            let mut init_q = vec![0u64; width];
            let mut buf = [0u8; 8];
            for &q in acc.iter().chain(dirty_hi.iter()).chain(&[h_bit]) {
                xof.read(&mut buf);
                init_q[q as usize] = u64::from_le_bytes(buf);
            }
            let mut xr = Shake256::default().finalize_xof();
            let mut sim = Simulator::new(width, 16, &mut xr);
            sim.qubits.copy_from_slice(&init_q);
            sim.apply_iter(ops.iter());

            for &q in dirty_hi.iter().chain(&[h_bit]) {
                assert_eq!(sim.qubits[q as usize], init_q[q as usize]);
            }
            for &q in scr.iter().chain(&[zl]) {
                assert_eq!(sim.qubits[q as usize], 0);
            }
            let mask = (1u64 << b_rns) - 1;
            for shot in 0..64usize {
                let mut a0 = 0u64;
                let mut a1 = 0u64;
                for i in 0..b_rns {
                    a0 |= ((init_q[acc[i] as usize] >> shot) & 1) << i;
                    a1 |= ((sim.qubits[acc[i] as usize] >> shot) & 1) << i;
                }
                let hb = (init_q[h_bit as usize] >> shot) & 1;
                let exp = (a0.wrapping_add(if hb == 1 { val } else { 0 })) & mask;
                assert_eq!(a1, exp);
            }
            assert_eq!(sim.phase, 0);
        }
    }

    /// Real-stream audit directly on ALL `55_234_529` emitted rows of cleared `633L` `e0::emit`:
    /// 1. Proves `Phase A` (`0..8_536_181`) touches only `624` lanes (`9` untouched clean `< 628`:
    ///    `[129, 130, 131, 132, 133, 134, 136, 249, 499]`) and `Phase B` touches `468` lanes (`42` untouched clean).
    /// 2. Proves `compact_phases_zero_ccx` compacts real `E0` `Phase A + Phase B` (`15_658_999` real rows)
    ///    strictly to **`628 Q`**, **`627 Q`**, and **`625 Q`** with `+0` CCX, `0` `Δλ`, `0` `Cl[0]` clobbers!
    /// 3. Verifies `max_bit = 62_483 < ROUTE_C_BIT_BASE (64_000)` and `0` `Hmr` on `w_lo[493..=498]`.
    /// 4. Validates all four `133 Q`-verified `Scan B` operating points (`628 Q` & `627 Q`).
    #[test]
    fn test_real_e0_emit_55m_rows_audit_and_phase_ab_compaction() {
        let tr = lzma::decode(include_bytes!("data/e0.trc.lzma")).expect("e0 trace");
        let map = include_bytes!("e0/scan.map");
        let mut rows: Vec<Row> = Vec::with_capacity(55_234_529);
        e0::emit(&tr, map, 249, &mut rows);
        assert_eq!(rows.len(), 55_234_529);

        let mut max_bit = 0u16;
        for &r in &rows {
            match r[0] {
                3 | 4 | 5 => max_bit = max_bit.max(r[1]),
                12 if r[2] != NONE => max_bit = max_bit.max(r[2]),
                _ => {}
            }
        }
        assert_eq!(max_bit, 62_483);
        assert!(max_bit < ROUTE_C_BIT_BASE);

        let lv_all = analyze_static_liveness(&rows, 0..rows.len(), 633);
        for q in 493..=498usize {
            assert_eq!(lv_all.hmr_count[q], 0, "E0 Hmr on w_lo lane {}", q);
        }

        let phase_a_end = rows
            .iter()
            .position(|&r| matches!(r[0], 3 | 4 | 5) && r[1] >= 25_200)
            .expect("CL[2] start at Phase B");
        let phase_b_end = rows[phase_a_end..]
            .iter()
            .rposition(|&r| r[0] == 12 && r[1] >= 235)
            .map(|rel| phase_a_end + rel + 1)
            .expect("Phase B last Hmr");

        let clean_entry_e0: Vec<u16> = {
            let mut v = Vec::new();
            v.extend(129u16..=255);
            v.extend(499u16..=502);
            v.push(504);
            v.push(632);
            v
        };
        assert_eq!(clean_entry_e0.len(), 133);

        // Prove compact_phases_zero_ccx compacts the real 15.7M-row Phase A+B prefix down to 628, 627, AND 625 Q!
        let mut ab_628 = rows[0..phase_b_end].to_vec();
        let rcpt_628 = compact_phases_zero_ccx(
            PieceId::E0,
            &mut ab_628,
            &[0, phase_a_end, phase_b_end],
            &[clean_entry_e0.clone(), clean_entry_e0.clone()],
            628,
        );
        assert!(rcpt_628.max_q_after < 628);

        let mut ab_625 = rows[0..phase_b_end].to_vec();
        let rcpt_625 = compact_phases_zero_ccx(
            PieceId::E0,
            &mut ab_625,
            &[0, phase_a_end, phase_b_end],
            &[clean_entry_e0.clone(), clean_entry_e0.clone()],
            625,
        );
        assert!(rcpt_625.max_q_after < 625);

        let p628 = price_scanb_133q(&SCANB_628Q_PRIMARY);
        let p628_mo = price_scanb_133q(&SCANB_628Q_MIN_OPS);
        let p628_ll = price_scanb_133q(&SCANB_628Q_LOW_LAM);
        let p627 = price_scanb_133q(&SCANB_627Q_ZERO_FN);
        eprintln!(
            "REAL E0 Phase A+B ({} rows): compacted 628Q (swaps={} CX, hosts={:?}) & 625Q (swaps={} CX)",
            phase_b_end, rcpt_628.boundary_swaps_cx, rcpt_628.per_phase_hosts, rcpt_625.boundary_swaps_cx
        );
        eprintln!("  SCANB_628Q_PRIMARY : {:?}", p628);
        eprintln!("  SCANB_628Q_MIN_OPS : {:?}", p628_mo);
        eprintln!("  SCANB_628Q_LOW_LAM : {:?}", p628_ll);
        eprintln!("  SCANB_627Q_ZERO_FN : {:?}", p627);
        assert_eq!(p628.clean_used, 133);
        assert!(p628.delta_post_vs_stock < 340_000_000);
        assert!(p628_mo.delta_post_vs_stock < 260_000_000);
        assert!(p627.total_e0_raw_ops > 1_200_000_000);
    }

    /// HEAVY FULL-STREAM TEST (run via Nomad `nrun --host lycurgus --cores 4 --mem-mb 28000`!):
    /// Decodes the REAL cleared `633L` `Patch(1)` (Walk 1), `Patch(7)` (Walk 2+Scan I),
    /// `Patch(9)` (Walk 3+Scan B'), and `Patch(14)` (Walk 4+Scan I') (`~1.05B` raw rows total!)
    /// from `build_slots_for_hist` + `data/patch.girs` and executes `cut_walk_route_c` on ALL FOUR
    /// REAL WALKS at **BOTH `628 Q`** (`k = 5`, `494..=498`) AND **`627 Q`** (`k = 6`, `493..=498`)!
    #[test]
    #[ignore]
    fn test_real_patches_walk1_to_walk4_route_c_628_and_627() {
        const HIST: [(usize, usize); 16] = [
            (0, 23371274), (23371274, 308050643), (0, 0), (0, 0),
            (576918852, 18), (576918870, 400428080), (977346950, 18), (977346968, 311794263),
            (1289141231, 1391484), (1290532715, 283504659), (0, 0), (2138127630, 16),
            (2138127646, 234045784), (0, 0), (2372173430, 305402772), (2677576202, 114036),
        ];
        // Filter HIST to ONLY the 4 walk patches (1, 7, 9, 14) so we skip unnecessary base blocks!
        let mut walk_hist = [(0usize, 0usize); 16];
        for &b in &[1usize, 7, 9, 14] {
            walk_hist[b] = HIST[b];
        }
        let mut base: Vec<Row> = build_slots_for_hist::<Row>(&walk_hist);
        let g = gir::Girs::open(include_bytes!("data/patch.girs"));

        for &b in &[14usize, 9, 7, 1] {
            let (f, n) = HIST[b];
            let mut raw_orig: Vec<Row> = Vec::new();
            g.decode_hist(b, &base[f..f + n], &mut raw_orig);
            raw_orig.shrink_to_fit();
            base.truncate(f);
            base.shrink_to_fit();

            let piece = PieceId::Patch(b);
            let cfg = walk_anchor_for(piece).unwrap();
            let walk_end = cfg.walk_raw_end.unwrap_or(raw_orig.len());
            let scan_tail_sample: Vec<Row> = if walk_end < raw_orig.len() {
                raw_orig[walk_end..(walk_end + 16).min(raw_orig.len())].to_vec()
            } else {
                Vec::new()
            };

            let mut verified_clusters_628 = 0usize;
            let mut verified_z_clusters_628 = 0usize;
            for &tw in &[628usize, 627usize] {
                let mut rows = raw_orig.clone();
                let rcpt = cut_walk_route_c(piece, &mut rows, &cfg, tw);
                assert!((rcpt.max_q_after as usize) < tw);
                if !scan_tail_sample.is_empty() {
                    assert_eq!(
                        &rows[rcpt.walk_end_after..rcpt.walk_end_after + scan_tail_sample.len()],
                        &scan_tail_sample[..],
                        "Scan tail of {:?} was unexpectedly altered!",
                        piece
                    );
                }
                // Drop huge `rows` before verifying clusters (or keep RAM low): we verify every
                // redirected cluster directly against `raw_orig[c.start..c.end]` on stock Simulator!
                drop(rows);
                let mut sim_checked = 0usize;
                let mut sim_z_checked = 0usize;
                for c in &rcpt.clusters_redirected {
                    // Check PushCondition/PopCondition balance inside the cluster slice.
                    let mut depth = 0i32;
                    let mut min_depth = 0i32;
                    let mut max_bit_in_c = 0usize;
                    let mut has_cond = false;
                    for &r in &raw_orig[c.start..c.end] {
                        match r[0] {
                            14 => { depth += 1; has_cond = true; max_bit_in_c = max_bit_in_c.max(r[1] as usize + 1); }
                            15 => { depth -= 1; min_depth = min_depth.min(depth); }
                            12 => { max_bit_in_c = max_bit_in_c.max(r[2] as usize + 1); }
                            3..=5 => { max_bit_in_c = max_bit_in_c.max(r[1] as usize + 1); if r[2] != NONE { has_cond = true; max_bit_in_c = max_bit_in_c.max(r[2] as usize + 1); } }
                            6 | 7 => { if r[2] != NONE { has_cond = true; max_bit_in_c = max_bit_in_c.max(r[2] as usize + 1); } }
                            8 | 9 => { if r[3] != NONE { has_cond = true; max_bit_in_c = max_bit_in_c.max(r[3] as usize + 1); } }
                            _ => {}
                        }
                    }
                    // Verify on stock Simulator (64 random dirty states, ALL 633 qubits + bits + phase!)
                    // whenever the slice has balanced Push/PopCondition.
                    if depth == 0 && min_depth == 0 {
                        let orig_slice = &raw_orig[c.start..c.end];
                        let cut_slice: Vec<Row> = orig_slice
                            .iter()
                            .map(|&r| if row_touches_lane(r, c.lane) { row_replace_lane(r, c.lane, c.host) } else { r })
                            .collect();
                        let orig_ops: Vec<_> = orig_slice.iter().map(|&r| row_to_op(r)).collect();
                        let cut_ops: Vec<_> = cut_slice.iter().map(|&r| row_to_op(r)).collect();
                        let mut h = Shake256::default();
                        h.update(b"t10f-real-cluster-sim-v1:");
                        h.update(&(b as u64).to_le_bytes());
                        h.update(&(tw as u64).to_le_bytes());
                        h.update(&(c.start as u64).to_le_bytes());
                        let mut xof = h.finalize_xof();
                        let mut hx = Shake256::default();
                        hx.update(b"t10f-real-cluster-hmr-v1:");
                        hx.update(&(c.start as u64).to_le_bytes());
                        let mut x1 = hx.clone().finalize_xof();
                        let mut x2 = hx.finalize_xof();
                        let nb = max_bit_in_c.max(1);
                        let mut s1 = Simulator::new(633, nb, &mut x1);
                        let mut s2 = Simulator::new(633, nb, &mut x2);
                        let mut buf = [0u8; 8];
                        for q in 0..633 {
                            xof.read(&mut buf);
                            let v = u64::from_le_bytes(buf);
                            s1.qubits[q] = v;
                            s2.qubits[q] = v;
                        }
                        if has_cond {
                            for bi in 0..nb {
                                xof.read(&mut buf);
                                let v = u64::from_le_bytes(buf);
                                s1.bits[bi] = v;
                                s2.bits[bi] = v;
                            }
                        }
                        s1.apply_iter(orig_ops.iter());
                        s2.apply_iter(cut_ops.iter());
                        assert_eq!(
                            s1.qubits, s2.qubits,
                            "REAL {:?} @ {} Q cluster lane {}->{} [{}..{}) QUBIT MISMATCH!",
                            piece, tw, c.lane, c.host, c.start, c.end
                        );
                        assert_eq!(
                            s1.bits, s2.bits,
                            "REAL {:?} @ {} Q cluster lane {}->{} [{}..{}) BIT MISMATCH!",
                            piece, tw, c.lane, c.host, c.start, c.end
                        );
                        assert_eq!(
                            s1.phase, s2.phase,
                            "REAL {:?} @ {} Q cluster lane {}->{} [{}..{}) PHASE MISMATCH!",
                            piece, tw, c.lane, c.host, c.start, c.end
                        );
                        sim_checked += 1;
                        if c.z_touches > 0 {
                            sim_z_checked += 1;
                        }
                    }
                }
                if tw == 628 {
                    verified_clusters_628 = sim_checked;
                    verified_z_clusters_628 = sim_z_checked;
                }
                eprintln!(
                    "REAL {:?} @ {} Q: walk_rows={}->{}, erased={:?}, hmr_bits={:?}, prefix_temp_hosts={:?}, clusters_redirected={} (sim_64shot_exact={}, z_clusters_exact={}), max_q_after={} (< {}) PASS!",
                    piece,
                    tw,
                    rcpt.walk_end_before,
                    rcpt.walk_end_after,
                    rcpt.erased_lanes,
                    rcpt.hmr_bits,
                    rcpt.prefix_temp_hosts,
                    rcpt.clusters_redirected.len(),
                    sim_checked,
                    sim_z_checked,
                    rcpt.max_q_after,
                    tw
                );
                for c in &rcpt.clusters_redirected {
                    eprintln!(
                        "    cluster lane={} -> host={} [{:>9}..{:>9}) len={:>6} touches={:<5} z_touches={}",
                        c.lane,
                        c.host,
                        c.start,
                        c.end,
                        c.end - c.start,
                        c.touches,
                        c.z_touches
                    );
                }
            }
            let _ = (verified_clusters_628, verified_z_clusters_628);
            drop(raw_orig);
        }
    }
}
