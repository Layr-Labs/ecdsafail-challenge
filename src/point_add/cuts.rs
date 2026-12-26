//! Q-Record clean-room cut integration layer on cleared 633L (`c90290bf` -> `fbc03959`).
//!
//! Enforces `REGISTRATION.md` Amendments 1-4 & the registration Addendum (`2163a1df`):
//! - Zero edits to `data/*` or nested `e0/e1/e5/f18/fp17` embedded artifacts (Addendum Cond. 1).
//! - Fail-fast `assert_width` on every piece (`q < TARGET_WIDTH`).
//! - Amendment 4(b): exact static sub-window liveness verifier (`analyze_static_liveness`,
//!   `assert_hosts_untouched`, `find_untouched_windows`) banning snapshot-only dormancy pools.
//! - Amendment 4(a): cross-scan `Cl[0]` preservation guard (`assert_no_cl0_clobber`).
//! - Amendment 4(c): post-`decode_hist` splice & `walkgen::run` hooks (`apply_splices`,
//!   `emit_walkgen_post_decode`, `splice_walkgen_region`).
//!
//! Disjoint piece ownership (4-way split):
//! - Owner A (4 Walks): `Patch(1)` (Walk 1), Walk 2/3/4 halves of `Patch(7, 9, 14)`.
//! - Owner B (8 Scans): `E0`, `E1ScanD`, `F18`, `E5ScanDp`, `Fp17`, Scan B'/I/I' slices of `Patch(9, 7, 14)`.
//! - Owner C (4 Big Items): `E1Item2`, `Patch(5)` (ITEM 4), `E5Item10`, `Patch(12)` (ITEM 12).
//! - Owner D (Integrator): `Patch(0)` (`559 Q` done), `Patch(8)` (`seg15_16_ptops`), `Patch(15)` (`548 Q` raw),
//!   glues (`Patch(2..4,6,10,11,13)`, `E1Entry/Final`, `E5Entry/Tail`), and full-stream integration.
use std::ops::Range;
use std::sync::atomic::{AtomicBool, Ordering};

use super::walkgen::{self, Cfg as WalkCfg};
use super::{Row, NONE};

/// Target circuit width wired into `post_pass::WIDTH` (so `Rgp`/`Ncomp` never allocate `>= TARGET_WIDTH`).
pub const TARGET_WIDTH: usize = 628;

/// Flip to `true` once any length-changing cut is enabled in `transform_piece`.
pub const ANY_CUT_ACTIVE: bool = true;

/// Master lever switch for replacing all 4 Big Arithmetic Items (`E1Item2`, `Patch(5)` core, `E5Item10`, `Patch(12)`).
/// Phase 2B: `TARGET_WIDTH = 628`, `ANY_CUT_ACTIVE = true`, `ENABLE_BIG4_REPLACE = true`.
pub const ENABLE_BIG4_REPLACE: bool = true;

static BIG4_OVERRIDE: AtomicBool = AtomicBool::new(false);

pub fn set_big4_override(v: bool) {
    BIG4_OVERRIDE.store(v, Ordering::SeqCst);
}

#[inline]
pub fn big4_replace_active() -> bool {
    ENABLE_BIG4_REPLACE
        || BIG4_OVERRIDE.load(Ordering::Relaxed)
        || std::env::var_os("ECDSA_HYBRID_BIG4").is_some()
}

#[inline]
pub fn any_cut_active() -> bool {
    ANY_CUT_ACTIVE || big4_replace_active()
}

/// Pre-allocation hint for `patch::raw_body()` to avoid doubling a ~20–30 GiB `Vec<R8>` on growth.
pub const RAW_BODY_RESERVE: usize = super::patch::BODY_ROWS + super::TAIL;

#[inline]
pub fn raw_body_reserve() -> usize {
    if big4_replace_active() {
        3_045_000_000
    } else {
        RAW_BODY_RESERVE
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PieceId {
    Patch(usize),
    E0,
    E1Entry,
    E1Item2,
    E1ScanD,
    E1Final,
    F18,
    E5Entry,
    E5Item10,
    E5ScanDp,
    E5Tail,
    Fp17,
}

/// Return all qubit operands of one 8-byte record (`(lanes, count)`), covering EVERY gate kind:
/// `CCX(13)` -> 3, `CX(8)|CZ(9)` -> 2, `X(6)|Z(7)|Hmr(12)` -> 1, `AppendToRegister(2)` -> 1 (`r[2]`).
#[inline]
pub fn row_qubits(r: Row) -> ([u16; 3], usize) {
    match r[0] {
        13 => ([r[1], r[2], r[3]], 3),
        8 | 9 => ([r[1], r[2], 0], 2),
        6 | 7 | 12 => ([r[1], 0, 0], 1),
        2 => ([r[2], 0, 0], 1),
        _ => ([0, 0, 0], 0),
    }
}

/// Target (written) qubit of one record, if any (`Z`/`CZ` are phase-only and return `None`,
/// though they are still counted as touches by `row_qubits` and `StaticLiveness`).
#[inline]
pub fn row_write_qubit(r: Row) -> Option<u16> {
    match r[0] {
        13 => Some(r[3]),
        8 => Some(r[2]),
        6 | 12 => Some(r[1]),
        2 => Some(r[2]),
        _ => None,
    }
}

/// Maximum qubit index referenced by one 8-byte record, or `None` for purely classical / scope records.
#[inline]
pub fn row_max_qubit(r: Row) -> Option<u16> {
    let (qs, n) = row_qubits(r);
    match n {
        0 => None,
        1 => Some(qs[0]),
        2 => Some(qs[0].max(qs[1])),
        _ => Some(qs[0].max(qs[1]).max(qs[2])),
    }
}

/// Per-piece exact operation summary for Amendment-3/4 budget tracking (`BUDGET-QRECORD.md`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PieceStats {
    pub ops: usize,
    pub x: usize,
    pub cx: usize,
    pub ccx: usize,
    pub hmr: usize,
    pub max_q: Option<u16>,
}

/// Count exact ops, gate classes, `Hmr`, and peak qubit index on one raw piece.
#[allow(dead_code)]
pub fn piece_stats(rows: &[Row]) -> PieceStats {
    let mut s = PieceStats {
        ops: rows.len(),
        ..PieceStats::default()
    };
    for &r in rows {
        match r[0] {
            6 => s.x += 1,
            8 => s.cx += 1,
            13 => s.ccx += 1,
            12 => s.hmr += 1,
            _ => {}
        }
        if let Some(q) = row_max_qubit(r) {
            s.max_q = Some(s.max_q.map_or(q, |m| m.max(q)));
        }
    }
    s
}

// ---------------------------------------------------------------------------
// Amendment 4(b): Exact static sub-window liveness verifier (no snapshot pools!)
// ---------------------------------------------------------------------------

/// Cross-scan classical register range `Cl[0][14400..20900]` shared by `B, D, F, I, B', D', F', I'`
/// (`ADVERSARIAL-ATTACK-633L-FREE-CLAIMS.md` §2.3 & Amendment 4(a)).
#[allow(dead_code)]
pub const PROTECTED_CL0_CROSS_SCAN_RANGE: Range<u16> = 14_400..20_900;

/// Verified whole-slice statically untouched hosts on `Walk 1` and `Walk 3` (2 lanes; `Walk 2/4` = 0).
#[allow(dead_code)]
pub const VERIFIED_WHOLE_SLICE_HOSTS_WALK1_WALK3: [u16; 2] = [496, 497];

/// Verified whole-slice statically untouched hosts on `ITEM 4` (`Patch(5)`):
/// `95` lanes `[507..=511, 513..=515, 527..=613]` (explicitly excluding `q506` & `516..=526`).
#[allow(dead_code)]
pub fn verified_whole_slice_hosts_item4() -> Vec<u16> {
    let mut v = Vec::with_capacity(95);
    v.extend(507u16..=511);
    v.extend(513u16..=515);
    v.extend(527u16..=613);
    v
}

/// Verified whole-slice statically untouched hosts on `ITEM 12` (`Patch(12)`):
/// `81` lanes `[32..=111, 508]` (explicitly excluding `[113..=114, 240..=248]`, incl. `Hmr` lanes `[114, 243..=246]`).
#[allow(dead_code)]
pub fn verified_whole_slice_hosts_item12() -> Vec<u16> {
    let mut v = Vec::with_capacity(81);
    v.extend(32u16..=111);
    v.push(508);
    v
}

/// Exact static liveness audit over `rows[range]` for every qubit lane `0..width`.
///
/// Any write, control, phase gate (`Z`/`CZ`), `Hmr`, `AppendToRegister`, or `3-CX` swap increments
/// `touch_count`; only lanes with `touch_count[q] == 0` are statically untouched across `range`.
#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct StaticLiveness {
    pub width: usize,
    pub range: Range<usize>,
    pub touch_count: Vec<u32>,
    pub write_count: Vec<u32>,
    pub ctrl_or_phase_count: Vec<u32>,
    pub hmr_count: Vec<u32>,
    pub first_touch: Vec<usize>,
    pub last_touch: Vec<usize>,
}

#[allow(dead_code)]
impl StaticLiveness {
    #[inline]
    pub fn is_untouched(&self, q: u16) -> bool {
        let qi = q as usize;
        qi < self.width && self.touch_count[qi] == 0
    }

    /// All lanes `0..width` with strictly `0` touches across `self.range`.
    pub fn untouched_lanes(&self) -> Vec<u16> {
        (0..self.width)
            .filter(|&q| self.touch_count[q] == 0)
            .map(|q| q as u16)
            .collect()
    }

    /// All lanes `0..width` hit by at least one `Hmr` (`kind == 12`) inside `self.range`.
    pub fn hmr_lanes(&self) -> Vec<u16> {
        (0..self.width)
            .filter(|&q| self.hmr_count[q] > 0)
            .map(|q| q as u16)
            .collect()
    }
}

/// Compute exact static liveness over `rows[range]` (recording absolute indices in `rows`).
#[allow(dead_code)]
pub fn analyze_static_liveness(rows: &[Row], range: Range<usize>, width: usize) -> StaticLiveness {
    assert!(
        range.start <= range.end && range.end <= rows.len(),
        "analyze_static_liveness: range {:?} out of bounds for len {}",
        range,
        rows.len()
    );
    let mut lv = StaticLiveness {
        width,
        range: range.clone(),
        touch_count: vec![0; width],
        write_count: vec![0; width],
        ctrl_or_phase_count: vec![0; width],
        hmr_count: vec![0; width],
        first_touch: vec![usize::MAX; width],
        last_touch: vec![0; width],
    };
    for abs_i in range {
        let r = rows[abs_i];
        let (qs, nq) = row_qubits(r);
        let wq = row_write_qubit(r);
        for &q in &qs[..nq] {
            let qi = q as usize;
            assert!(
                qi < width,
                "analyze_static_liveness: row {} references lane {} >= width {} (row={:?})",
                abs_i,
                qi,
                width,
                r
            );
            lv.touch_count[qi] = lv.touch_count[qi].saturating_add(1);
            if lv.first_touch[qi] == usize::MAX {
                lv.first_touch[qi] = abs_i;
            }
            lv.last_touch[qi] = abs_i;
            if wq == Some(q) {
                lv.write_count[qi] = lv.write_count[qi].saturating_add(1);
            } else {
                lv.ctrl_or_phase_count[qi] = lv.ctrl_or_phase_count[qi].saturating_add(1);
            }
            if r[0] == 12 {
                lv.hmr_count[qi] = lv.hmr_count[qi].saturating_add(1);
            }
        }
    }
    lv
}

/// Return all lanes `< width` with strictly zero touches (writes, controls, phase, `Hmr`, swaps) in `rows[range]`.
#[allow(dead_code)]
pub fn static_untouched_lanes(rows: &[Row], range: Range<usize>, width: usize) -> Vec<u16> {
    analyze_static_liveness(rows, range, width).untouched_lanes()
}

/// Hard Amendment-4(b) build-time gate: asserts every lane in `hosts` is valid (`< max_allowed_width`),
/// unique, and has **strictly 0 touches** across `rows[range]`. Panics with the exact first violating
/// op index, gate kind, lane, and `Hmr` flag on any violation.
#[allow(dead_code)]
pub fn assert_hosts_untouched(
    piece: PieceId,
    rows: &[Row],
    range: Range<usize>,
    hosts: &[u16],
    max_allowed_width: usize,
) {
    assert!(
        range.start <= range.end && range.end <= rows.len(),
        "assert_hosts_untouched({:?}): range {:?} out of bounds for len {}",
        piece,
        range,
        rows.len()
    );
    let mut is_host = vec![false; max_allowed_width];
    for &h in hosts {
        let hi = h as usize;
        assert!(
            hi < max_allowed_width,
            "assert_hosts_untouched({:?}): host lane {} >= max_allowed_width {}",
            piece,
            h,
            max_allowed_width
        );
        assert!(
            !is_host[hi],
            "assert_hosts_untouched({:?}): duplicate host lane {}",
            piece,
            h
        );
        is_host[hi] = true;
    }
    for abs_i in range {
        let r = rows[abs_i];
        let (qs, nq) = row_qubits(r);
        for &q in &qs[..nq] {
            let qi = q as usize;
            if qi < max_allowed_width && is_host[qi] {
                panic!(
                    "Amendment-4(b) static liveness violation in {:?} at op {}: host lane {} touched by kind {} (is_hmr={}) row={:?}",
                    piece,
                    abs_i,
                    q,
                    r[0],
                    r[0] == 12,
                    r
                );
            }
        }
    }
}

/// Find all maximal contiguous sub-windows `[start..end)` in `rows` of length `>= min_len` during
/// which **none** of `lanes` has any touch (write, control, phase, `Hmr`, or `3-CX` swap).
/// Useful for verifying sub-window dirty-borrow regions in `ITEM 2`, `ITEM 10`, and `Walk 1..4`.
#[allow(dead_code)]
pub fn find_untouched_windows(rows: &[Row], lanes: &[u16], min_len: usize) -> Vec<Range<usize>> {
    if lanes.is_empty() {
        return if rows.len() >= min_len {
            vec![0..rows.len()]
        } else {
            Vec::new()
        };
    }
    let max_l = *lanes.iter().max().unwrap() as usize;
    let mut watched = vec![false; max_l + 1];
    for &l in lanes {
        watched[l as usize] = true;
    }
    let mut out = Vec::new();
    let mut win_start = 0usize;
    for (i, &r) in rows.iter().enumerate() {
        let (qs, nq) = row_qubits(r);
        let hit = qs[..nq]
            .iter()
            .any(|&q| (q as usize) <= max_l && watched[q as usize]);
        if hit {
            if i - win_start >= min_len {
                out.push(win_start..i);
            }
            win_start = i + 1;
        }
    }
    if rows.len() - win_start >= min_len {
        out.push(win_start..rows.len());
    }
    out
}

/// Hard Amendment-4(a) cross-scan `Cl[0]` preservation gate: asserts no classical write
/// (`BitInvert=3, BitStore0=4, BitStore1=5`, or `Hmr=12` with `c_target != NONE`) writes inside `protected_bits`.
#[allow(dead_code)]
pub fn assert_no_cl0_clobber(piece: PieceId, rows: &[Row], protected_bits: Range<u16>) {
    for (i, &r) in rows.iter().enumerate() {
        let written_bit = match r[0] {
            3 | 4 | 5 => Some(r[1]),
            12 if r[2] != NONE => Some(r[2]),
            _ => None,
        };
        if let Some(b) = written_bit {
            assert!(
                !protected_bits.contains(&b),
                "Amendment-4(a) Cl[0] clobber in {:?} at op {}: classical bit {} written inside protected {:?} (row={:?})",
                piece,
                i,
                b,
                protected_bits,
                r
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Amendment 4(c): Post-`decode_hist` splice hooks & `walkgen::run` adapter
// ---------------------------------------------------------------------------

/// One contiguous replacement range inside a decoded piece (post-`decode_hist`, zero `data/*` edits).
#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct RowSplice {
    pub range: Range<usize>,
    pub replacement: Vec<Row>,
}

/// Apply one or more non-overlapping `RowSplice` replacements to `rows` in a single `O(N_out)` pass
/// (avoiding repeated `Vec::splice` memmoves on 100M-row items).
#[allow(dead_code)]
pub fn apply_splices(piece: PieceId, rows: &mut Vec<Row>, mut splices: Vec<RowSplice>) {
    if splices.is_empty() {
        return;
    }
    splices.sort_by_key(|s| s.range.start);
    let mut prev_end = 0usize;
    let mut removed = 0usize;
    let mut added = 0usize;
    for s in &splices {
        assert!(
            s.range.start <= s.range.end && s.range.end <= rows.len(),
            "apply_splices({:?}): range {:?} out of bounds for len {}",
            piece,
            s.range,
            rows.len()
        );
        assert!(
            s.range.start >= prev_end,
            "apply_splices({:?}): overlapping splices (prev_end={}, next_start={})",
            piece,
            prev_end,
            s.range.start
        );
        removed += s.range.end - s.range.start;
        added += s.replacement.len();
        prev_end = s.range.end;
    }
    let new_len = rows.len() - removed + added;
    let mut out = Vec::with_capacity(new_len);
    let mut cursor = 0usize;
    for s in splices {
        out.extend_from_slice(&rows[cursor..s.range.start]);
        out.extend_from_slice(&s.replacement);
        cursor = s.range.end;
    }
    out.extend_from_slice(&rows[cursor..]);
    debug_assert_eq!(out.len(), new_len);
    *rows = out;
}

#[allow(dead_code)]
fn map_walkgen_wire(w: i32, wire_to_phys: Option<&[u16]>, allowed_width: usize) -> u16 {
    assert!(w >= 0, "map_walkgen_wire: negative wire {}", w);
    let p = match wire_to_phys {
        Some(mp) => {
            let v = *mp
                .get(w as usize)
                .unwrap_or_else(|| panic!("walkgen wire {} out of wire_to_phys len {}", w, mp.len()));
            assert!(v != NONE, "walkgen wire {} unmapped (NONE)", w);
            v
        }
        None => w as u16,
    };
    assert!(
        (p as usize) < allowed_width,
        "walkgen wire {} mapped to phys {} >= allowed_width {}",
        w,
        p,
        allowed_width
    );
    p
}

/// Emit a `walkgen::run` region programmatically in Rust **post-`decode_hist`** (Amendment 4(c),
/// preserving all embedded `data/*` files untouched per the registration Addendum Condition 1).
///
/// - If `wire_to_phys` is `Some(map)`, generator wire indices in `cfg` and `entry_adapter_x` are
///   translated through `map`; if `None`, `cfg` wires are treated as direct physical lanes.
/// - Asserts strict disjointness between mapped `cfg.loan` lanes and all active non-loan ports of `cfg`.
/// - Asserts every emitted qubit operand is `< allowed_width`.
#[allow(dead_code)]
pub fn emit_walkgen_post_decode(
    cfg: &WalkCfg,
    wire_to_phys: Option<&[u16]>,
    entry_adapter_x: &[u16],
    allowed_width: usize,
) -> Vec<Row> {
    let mut active_ports = vec![false; allowed_width];
    let mut mark_port = |w: i32| {
        if w >= 0 {
            let p = map_walkgen_wire(w, wire_to_phys, allowed_width);
            active_ports[p as usize] = true;
        }
    };
    for &w in &cfg.l {
        mark_port(w);
    }
    for &w in &cfg.r {
        mark_port(w);
    }
    for &w in &cfg.ws_tag {
        mark_port(w);
    }
    mark_port(cfg.sign);
    mark_port(cfg.fire);
    mark_port(cfg.tst);
    mark_port(cfg.aux);

    for &w in &cfg.loan {
        let p = map_walkgen_wire(w, wire_to_phys, allowed_width);
        assert!(
            !active_ports[p as usize],
            "emit_walkgen_post_decode: loan wire {} (phys {}) aliases an active non-loan port",
            w,
            p
        );
    }

    let mut out = Vec::new();
    for &w in entry_adapter_x {
        let p = map_walkgen_wire(w as i32, wire_to_phys, allowed_width);
        out.push([6, p, NONE, NONE]);
    }
    walkgen::run(cfg, &mut |mut row| {
        if let Some(mp) = wire_to_phys {
            row = remap_row(row, mp);
        }
        if let Some(q) = row_max_qubit(row) {
            assert!(
                (q as usize) < allowed_width,
                "emit_walkgen_post_decode: emitted lane {} >= allowed_width {} (row={:?})",
                q,
                allowed_width,
                row
            );
        }
        out.push(row);
    })
    .expect("walkgen::run post-decode emission failed");
    out
}

/// Verified post-`decode_hist` `walkgen` splice (Amendments 4(b) + 4(c)):
/// 1. Proves via `assert_hosts_untouched` that every mapped `cfg.loan` lane has **0 touches**
///    across the replaced `rows[range]` interval of the decoded piece.
/// 2. Generates the replacement via `emit_walkgen_post_decode` (`< allowed_width`).
/// 3. Splices the replacement in one linear pass via `apply_splices`.
#[allow(dead_code)]
pub fn splice_walkgen_region(
    piece: PieceId,
    rows: &mut Vec<Row>,
    range: Range<usize>,
    cfg: &WalkCfg,
    wire_to_phys: Option<&[u16]>,
    entry_adapter_x: &[u16],
    allowed_width: usize,
) {
    let loan_phys: Vec<u16> = cfg
        .loan
        .iter()
        .map(|&w| map_walkgen_wire(w, wire_to_phys, allowed_width))
        .collect();
    assert_hosts_untouched(piece, rows, range.clone(), &loan_phys, allowed_width);
    let replacement = emit_walkgen_post_decode(cfg, wire_to_phys, entry_adapter_x, allowed_width);
    apply_splices(piece, rows, vec![RowSplice { range, replacement }]);
}

/// Fail-fast width guard: asserts every qubit operand in `rows` is strictly `< TARGET_WIDTH`.
pub fn assert_width(id: PieceId, rows: &[Row]) {
    let cap = TARGET_WIDTH as u16;
    for (idx, &r) in rows.iter().enumerate() {
        if let Some(q) = row_max_qubit(r) {
            assert!(
                q < cap,
                "cuts::assert_width failed in {:?} at row {}: q={} >= TARGET_WIDTH={} (row={:?})",
                id,
                idx,
                q,
                cap,
                r
            );
        }
    }
}

/// Remap every qubit operand of one 8-byte record through `map` (classical bits / registers untouched).
#[inline]
pub fn remap_row(mut r: Row, map: &[u16]) -> Row {
    match r[0] {
        13 => {
            r[1] = map[r[1] as usize];
            r[2] = map[r[2] as usize];
            r[3] = map[r[3] as usize];
        }
        8 | 9 => {
            r[1] = map[r[1] as usize];
            r[2] = map[r[2] as usize];
        }
        6 | 7 | 12 => {
            r[1] = map[r[1] as usize];
        }
        2 => {
            r[2] = map[r[2] as usize];
        }
        _ => {}
    }
    r
}

/// Apply a physical-lane map in place to every row in `rows`.
pub fn remap_rows(rows: &mut [Row], map: &[u16]) {
    for r in rows.iter_mut() {
        *r = remap_row(*r, map);
    }
}

/// Emit 3-CX SWAP gates decomposing a physical-lane permutation `perm` (`perm[old] = new`, bijective
/// on `0..perm.len()`) so that after emitting the SWAPs, the state that was on lane `q` sits on lane `perm[q]`.
/// `passes/swaprelabel.rs` then absorbs these SWAPs inside `post_pass` at 0 T, 0 lam.
#[allow(dead_code)]
pub fn emit_perm_swaps(perm: &[u16], out: &mut Vec<Row>) {
    let n = perm.len();
    // `cur[lane]` = which original wire currently sits at physical `lane`.
    // `pos[orig]` = which physical lane currently holds `orig`.
    let mut cur: Vec<u16> = (0..n as u16).collect();
    let mut pos: Vec<u16> = (0..n as u16).collect();
    for (orig, &dst_lane) in perm.iter().enumerate() {
        let cur_lane = pos[orig];
        if cur_lane != dst_lane {
            let other_orig = cur[dst_lane as usize];
            // Swap physical lanes cur_lane <-> dst_lane.
            out.push([8, cur_lane, dst_lane, super::NONE]);
            out.push([8, dst_lane, cur_lane, super::NONE]);
            out.push([8, cur_lane, dst_lane, super::NONE]);
            cur.swap(cur_lane as usize, dst_lane as usize);
            pos[orig] = dst_lane;
            pos[other_orig as usize] = cur_lane;
        }
    }
}

/// Structurally exact `Patch(0)` (`seg00_prefix`) width compaction (`633 Q -> 559 Q`, `0` ops, `0` T, `0` lam).
///
/// Structural proof (verified directly on `633L` and re-asserted at build time on every call):
/// 1. `Patch(0)` begins at circuit start with input registers strictly inside `0..512` (`AppendToRegister` max 511),
///    so every lane `>= 512` enters in `|0>`.
/// 2. Lanes `[549..=558]` (subset of `[549..=622]`) have `0` ops in `Patch(0)`.
/// 3. Every lane `q in [623..=632]` ends `Patch(0)` with `Hmr` (kind 12, measurement-reset to `|0>`).
/// Therefore remapping `623..=632 -> 549..=558` inside `Patch(0)` preserves the exact unitary, classical
/// outcomes, phase, and XOF draw sequence on 100% of inputs while dropping `Patch(0)` max lane to `558` (`559 Q`).
pub fn clear_patch0_prefix(rows: &mut [Row]) {
    let mut touched = [false; 633];
    let mut last_kind = [0u16; 633];
    for &r in rows.iter() {
        match r[0] {
            13 => {
                for &q in &[r[1], r[2], r[3]] {
                    touched[q as usize] = true;
                    last_kind[q as usize] = 13;
                }
            }
            8 | 9 => {
                for &q in &[r[1], r[2]] {
                    touched[q as usize] = true;
                    last_kind[q as usize] = r[0];
                }
            }
            6 | 7 | 12 => {
                touched[r[1] as usize] = true;
                last_kind[r[1] as usize] = r[0];
            }
            2 => {
                assert!(r[2] < 512, "Patch(0) AppendToRegister outside 0..512: {:?}", r);
            }
            _ => {}
        }
    }
    for dst in 549..=558usize {
        assert!(!touched[dst], "Patch(0) remap target lane {} was unexpectedly touched", dst);
    }
    for src in 623..=632usize {
        if touched[src] {
            assert_eq!(
                last_kind[src], 12,
                "Patch(0) lane {} did not end in Hmr (last_kind={})",
                src, last_kind[src]
            );
        }
    }
    let mut map: Vec<u16> = (0..633u16).collect();
    for i in 0..10u16 {
        map[(623 + i) as usize] = 549 + i;
        map[(549 + i) as usize] = 623 + i;
    }
    remap_rows(rows, &map);
}

/// Disjoint per-piece programmatic Rust cut dispatch (all transforms strictly `0`-`λ` exact unless
/// explicitly cleared and bounded per MISSION.md Rule 2 & Rule 4).
pub fn transform_piece(id: PieceId, rows: &mut Vec<Row>) {
    match id {
        // Clear prefix: structurally exact 633 -> 559 Q compaction (enabled automatically when TARGET_WIDTH < 633).
        PieceId::Patch(0) => {
            if TARGET_WIDTH < 633 {
                clear_patch0_prefix(rows);
            }
        }
        // Owner A: 4 Walks (Patch(1) Walk1, Walk2/3/4 halves of Patch(7,9,14))
        // Dispatch guarded by `TARGET_WIDTH < 633 && ANY_CUT_ACTIVE` (zero-op at 633L baseline;
        // Owner D flips TARGET_WIDTH = 628 + ANY_CUT_ACTIVE = true when all 4 owners integrate).
        PieceId::Patch(1) | PieceId::Patch(7) | PieceId::Patch(9) | PieceId::Patch(14) => {
            if TARGET_WIDTH < 633 && ANY_CUT_ACTIVE {
                if let Some(cfg) = super::cuts_walks::walk_anchor_for(id) {
                    let _receipt = super::cuts_walks::cut_walk_route_c(id, rows, &cfg, TARGET_WIDTH);
                }
            }
        }
        // Scans: E0 (Scan B, Owner A) + E1ScanD/F18/E5ScanDp/Fp17 (paired with Big-4 / Owners B)
        PieceId::E0
        | PieceId::E1ScanD
        | PieceId::F18
        | PieceId::E5ScanDp
        | PieceId::Fp17 => {}
        // Big-4 Arithmetic Items (`E1Item2`, `Patch(5)` core, `E5Item10`, `Patch(12)`)
        PieceId::E1Item2 | PieceId::Patch(5) | PieceId::E5Item10 | PieceId::Patch(12) => {
            if big4_replace_active() {
                let mode = if TARGET_WIDTH <= 628 {
                    super::cuts_big4_wire::WireMode::Compact628Core
                } else {
                    super::cuts_big4_wire::WireMode::Hybrid633L
                };
                let _receipt = super::cuts_big4_wire::replace_big4_piece(id, rows, mode);
            }
        }
        // Clear glue / ptops (<= 622 Q) / entry-exit wrappers
        PieceId::Patch(_)
        | PieceId::E1Entry
        | PieceId::E1Final
        | PieceId::E5Entry
        | PieceId::E5Tail => {}
    }
}

