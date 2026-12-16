//! Kept `Q = 627` test helpers referenced by `cuts_walkscans_e19` unit tests.
#![allow(dead_code, unused_imports)]

use super::cuts::{self, PieceId};
use super::cuts_628_wire::{
    identity_map_633, reconcile_live_lanes, swap_pairs_map,
};
use super::cuts_big4_wire::{
    self, I12_PASS_IN, I12_R_IN, I12_SIGMA, I12_Y_IN, I2_HI_SWAPS, I4_PASS_IN, I4_R_IN,
    I4_SIGMA, I4_Y_IN, ITEM12_OP0_QUBIT,
};
use super::walkpair_k5;
use super::{Row, NONE};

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

