//! Q-Record clean-room cut integration layer on cleared 633L (`c90290bf` -> `fbc03959`).
//!
//! Enforces `REGISTRATION.md` Amendments 1-4 & `t109` Addendum (`2163a1df`):
//! - Zero edits to `data/*` or nested `e0/e1/e5/f18/fp17` embedded artifacts (Addendum Cond. 1).
//! - Fail-fast `assert_width` on every piece (`q < TARGET_WIDTH`).
//! - Amendment 4(b): exact static sub-window liveness verifier (`analyze_static_liveness`,
//!   `assert_hosts_untouched`, `find_untouched_windows`) banning snapshot-only dormancy pools.
//! - Amendment 4(a): cross-scan `Cl[0]` preservation guard (`assert_no_cl0_clobber`).
//! - Amendment 4(c): post-`decode_hist` splice & `walkgen::run` hooks (`apply_splices`,
//!   `emit_walkgen_post_decode`, `splice_walkgen_region`).
//!
//! Disjoint piece ownership (4-way split):
//! - `t10f` (4 Walks): `Patch(1)` (Walk 1), Walk 2/3/4 halves of `Patch(7, 9, 14)`.
//! - `t11g` (8 Scans): `E0`, `E1ScanD`, `F18`, `E5ScanDp`, `Fp17`, Scan B'/I/I' slices of `Patch(9, 7, 14)`.
//! - `t11b` (4 Big Items): `E1Item2`, `Patch(5)` (ITEM 4), `E5Item10`, `Patch(12)` (ITEM 12).
//! - `t10c` (Integrator): `Patch(0)` (`559 Q` done), `Patch(8)` (`seg15_16_ptops`), `Patch(15)` (`548 Q` raw),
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
/// (`ADVERSARIAL-ATTACK-633L-FREE-CLAIMS-t11j.md` §2.3 & Amendment 4(a)).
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
/// preserving all embedded `data/*` files untouched per `t109` Addendum Condition 1).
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
        // t10f: 4 Walks (Patch(1) Walk1, Walk2/3/4 halves of Patch(7,9,14))
        // Dispatch guarded by `TARGET_WIDTH < 633 && ANY_CUT_ACTIVE` (zero-op at 633L baseline;
        // t10c flips TARGET_WIDTH = 628 + ANY_CUT_ACTIVE = true when all 4 owners integrate).
        PieceId::Patch(1) | PieceId::Patch(7) | PieceId::Patch(9) | PieceId::Patch(14) => {
            if TARGET_WIDTH < 633 && ANY_CUT_ACTIVE {
                if let Some(cfg) = super::cuts_walks::walk_anchor_for(id) {
                    let _receipt = super::cuts_walks::cut_walk_route_c(id, rows, &cfg, TARGET_WIDTH);
                }
            }
        }
        // Scans: E0 (Scan B, t10f) + E1ScanD/F18/E5ScanDp/Fp17 (paired with Big-4 / t105/t11g)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{row_to_op, NONE};
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    use sha3::Shake256;

    /// Exact unitary + phase equivalence check on `batches * 64` fresh non-gate basis states.
    ///
    /// - `clean_in`: qubit indices guaranteed to enter in `|0>` (all other qubits `< width` enter
    ///   in arbitrary random 64-shot masks, testing dirty-ancilla restoration rigorously!).
    /// - Asserts exact bit-for-bit equality of every qubit `0..width`, every classical bit `0..num_bits`,
    ///   and `sim.phase` across all `batches * 64` shots.
    pub fn verify_piece_equiv(
        orig: &[Row],
        cut: &[Row],
        width: usize,
        num_bits: usize,
        clean_in: &[usize],
        batches: usize,
        seed_label: &str,
    ) -> Result<(), String> {
        let orig_ops: Vec<_> = orig.iter().map(|&r| row_to_op(r)).collect();
        let cut_ops: Vec<_> = cut.iter().map(|&r| row_to_op(r)).collect();

        let mut in_hasher = Shake256::default();
        in_hasher.update(b"qrecord-cuts-unit-input-v1:");
        in_hasher.update(seed_label.as_bytes());
        let mut in_xof = in_hasher.finalize_xof();

        for batch in 0..batches {
            let mut init_q = vec![0u64; width];
            let mut buf = [0u8; 8];
            for q in 0..width {
                in_xof.read(&mut buf);
                init_q[q] = u64::from_le_bytes(buf);
            }
            for &cq in clean_in {
                init_q[cq] = 0;
            }

            let mut xof_a = {
                let mut h = Shake256::default();
                h.update(b"qrecord-cuts-unit-hmr-v1:");
                h.update(seed_label.as_bytes());
                h.update(&(batch as u64).to_le_bytes());
                h.finalize_xof()
            };
            let mut xof_b = {
                let mut h = Shake256::default();
                h.update(b"qrecord-cuts-unit-hmr-v1:");
                h.update(seed_label.as_bytes());
                h.update(&(batch as u64).to_le_bytes());
                h.finalize_xof()
            };

            let mut sim_a = Simulator::new(width, num_bits, &mut xof_a);
            let mut sim_b = Simulator::new(width, num_bits, &mut xof_b);
            sim_a.qubits.copy_from_slice(&init_q);
            sim_b.qubits.copy_from_slice(&init_q);

            sim_a.apply_iter(orig_ops.iter());
            sim_b.apply_iter(cut_ops.iter());

            for q in 0..width {
                if sim_a.qubits[q] != sim_b.qubits[q] {
                    return Err(format!(
                        "batch {} qubit {} mismatch: orig={:#018x} cut={:#018x}",
                        batch, q, sim_a.qubits[q], sim_b.qubits[q]
                    ));
                }
            }
            for b in 0..num_bits {
                if sim_a.bits[b] != sim_b.bits[b] {
                    return Err(format!(
                        "batch {} bit {} mismatch: orig={:#018x} cut={:#018x}",
                        batch, b, sim_a.bits[b], sim_b.bits[b]
                    ));
                }
            }
            if sim_a.phase != sim_b.phase {
                return Err(format!(
                    "batch {} phase mismatch: orig={:#018x} cut={:#018x}",
                    batch, sim_a.phase, sim_b.phase
                ));
            }
        }
        Ok(())
    }

    #[test]
    fn test_row_max_qubit_and_width_guard() {
        assert_eq!(row_max_qubit([13, 1, 2, 632]), Some(632));
        assert_eq!(row_max_qubit([8, 632, 0, NONE]), Some(632));
        assert_eq!(row_max_qubit([9, 5, 630, NONE]), Some(630));
        assert_eq!(row_max_qubit([6, 632, NONE, NONE]), Some(632));
        assert_eq!(row_max_qubit([12, 631, 42, NONE]), Some(631));
        assert_eq!(row_max_qubit([2, 0, 632, NONE]), Some(632));
        assert_eq!(row_max_qubit([15, 42, NONE, NONE]), None);
        assert_eq!(row_max_qubit([16, NONE, NONE, NONE]), None);

        let ok_rows = [[13, 0, 1, (TARGET_WIDTH - 1) as u16], [15, 10, NONE, NONE]];
        assert_width(PieceId::Patch(0), &ok_rows);
    }

    #[test]
    #[should_panic(expected = "cuts::assert_width failed")]
    fn test_width_guard_rejects_overflow() {
        let bad = [[13, 0, 1, TARGET_WIDTH as u16]];
        assert_width(PieceId::Patch(5), &bad);
    }

    #[test]
    fn test_verify_piece_equiv_dirty_borrow_mcx_and_phase_catch() {
        // 3-control X (c0=0, c1=1, c2=2 -> t=3) using 1 DIRTY borrow wire d=4 (Barenco 4-Toffoli toggle).
        // Compare against clean-ancilla decomposition using clean wire a=5.
        let clean_mcx: Vec<Row> = vec![
            [13, 0, 1, 5],
            [13, 2, 5, 3],
            [13, 0, 1, 5],
        ];
        let dirty_mcx: Vec<Row> = vec![
            [13, 2, 4, 3],
            [13, 0, 1, 4],
            [13, 2, 4, 3],
            [13, 0, 1, 4],
        ];
        // Note: wire 4 enters in arbitrary dirty state; wire 5 enters clean |0>.
        assert!(verify_piece_equiv(&clean_mcx, &dirty_mcx, 6, 8, &[5], 16, "dirty-mcx-ok").is_ok());

        // Inject a phase error (Z on wire 0) and confirm verifier catches it!
        let mut bad_phase = dirty_mcx.clone();
        bad_phase.push([7, 0, NONE, NONE]);
        assert!(verify_piece_equiv(&clean_mcx, &bad_phase, 6, 8, &[5], 4, "dirty-mcx-phase-err").is_err());
    }

    #[test]
    fn test_emit_perm_swaps_exact_bijection() {
        let perm = [2u16, 4, 0, 5, 1, 3];
        let mut swaps = Vec::new();
        emit_perm_swaps(&perm, &mut swaps);
        // Apply swaps followed by inverse-permuted ops vs original ops: must match exactly on all shots!
        let orig: Vec<Row> = vec![[13, 0, 1, 2], [8, 3, 4, NONE], [13, 2, 4, 5]];
        let mut conjugated = swaps.clone();
        let mut mapped = orig.clone();
        remap_rows(&mut mapped, &perm);
        conjugated.extend_from_slice(&mapped);
        // Un-permute back to original lane layout
        let mut inv = vec![0u16; perm.len()];
        for (i, &p) in perm.iter().enumerate() {
            inv[p as usize] = i as u16;
        }
        emit_perm_swaps(&inv, &mut conjugated);
        assert!(verify_piece_equiv(&orig, &conjugated, 6, 8, &[], 16, "perm-swaps-ok").is_ok());
    }

    #[test]
    fn test_clear_patch0_prefix_exact_with_hmr() {
        // Synthetic Patch(0) using 623..632 ending in Hmr, leaving 549..558 untouched.
        let orig: Vec<Row> = vec![
            [13, 6, 521, 632],
            [8, 632, 10, NONE],
            [12, 632, 3, NONE],
            [7, 10, 3, NONE],
            [13, 7, 522, 623],
            [12, 623, 4, NONE],
        ];
        let mut cut = orig.clone();
        clear_patch0_prefix(&mut cut);
        for &r in &cut {
            if let Some(q) = row_max_qubit(r) {
                assert!(q <= 558, "expected max qubit <= 558, got {}", q);
            }
        }
        // Lanes 549..633 enter clean |0> at circuit start.
        let clean_in: Vec<usize> = (549..633).collect();
        assert!(verify_piece_equiv(&orig, &cut, 633, 8, &clean_in, 16, "patch0-prefix-ok").is_ok());
    }

    #[test]
    fn test_static_liveness_catches_writes_ctrls_phase_hmr_and_swaps() {
        let rows: Vec<Row> = vec![
            [6, 10, NONE, NONE],     // op 0: X(10)
            [8, 11, 12, NONE],       // op 1: CX(11->12)
            [13, 13, 14, 15],        // op 2: CCX(13,14->15)
            [7, 16, NONE, NONE],     // op 3: Z(16)
            [9, 17, 18, NONE],       // op 4: CZ(17,18)
            [12, 114, 5, NONE],      // op 5: Hmr(114 -> bit 5)  [ITEM 12 regression!]
            [8, 20, 21, NONE],       // op 6..8: 3-CX swap(20, 21)
            [8, 21, 20, NONE],
            [8, 20, 21, NONE],
            [2, 0, 22, NONE],        // op 9: AppendToRegister(r=0, q=22)
        ];
        let lv = analyze_static_liveness(&rows, 0..rows.len(), 120);
        for q in [10u16, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 114] {
            assert!(!lv.is_untouched(q), "lane {} should be touched", q);
        }
        assert!(lv.is_untouched(0));
        assert!(lv.is_untouched(19));
        assert!(lv.is_untouched(115));
        assert_eq!(lv.hmr_lanes(), vec![114u16]);
        assert_eq!(lv.write_count[11], 0);
        assert_eq!(lv.ctrl_or_phase_count[11], 1);
        assert_eq!(lv.write_count[12], 1);
        assert_eq!(lv.touch_count[20], 3);
        assert_eq!(lv.touch_count[21], 3);
        assert_hosts_untouched(PieceId::Patch(12), &rows, 0..rows.len(), &[0, 19, 115], 120);
        // Sub-window [0..5) leaves lane 114 untouched before op 5 Hmr!
        assert_hosts_untouched(PieceId::Patch(12), &rows, 0..5, &[114], 120);
    }

    #[test]
    #[should_panic(expected = "Amendment-4(b) static liveness violation")]
    fn test_assert_hosts_untouched_rejects_hmr_host() {
        let rows: Vec<Row> = vec![[13, 0, 1, 2], [12, 114, 7, NONE]];
        assert_hosts_untouched(PieceId::Patch(12), &rows, 0..rows.len(), &[32, 114], 633);
    }

    #[test]
    #[should_panic(expected = "Amendment-4(b) static liveness violation")]
    fn test_assert_hosts_untouched_rejects_ctrl_only_touch() {
        let rows: Vec<Row> = vec![[8, 506, 10, NONE]];
        assert_hosts_untouched(PieceId::Patch(5), &rows, 0..rows.len(), &[506], 633);
    }

    #[test]
    fn test_find_untouched_windows_and_verified_host_pools() {
        let mut rows: Vec<Row> = vec![[6, 0, NONE, NONE]; 20];
        rows[3] = [8, 269, 1, NONE];
        rows[12] = [13, 2, 270, 3];
        let wins = find_untouched_windows(&rows, &[269, 270], 4);
        assert_eq!(wins, vec![4..12, 13..20]);

        let h4 = verified_whole_slice_hosts_item4();
        assert_eq!(h4.len(), 95);
        assert!(!h4.contains(&506));
        assert!(!h4.contains(&512));
        assert!(!h4.contains(&516));

        let h12 = verified_whole_slice_hosts_item12();
        assert_eq!(h12.len(), 81);
        assert!(!h12.contains(&114));
        assert!(!h12.contains(&243));
        assert!(h12.contains(&508));
    }

    #[test]
    fn test_cl0_clobber_guard_pass_and_catch() {
        let ok: Vec<Row> = vec![
            [12, 10, 14_399, NONE],
            [4, 20_900, NONE, NONE],
            [12, 11, NONE, NONE],
            [6, 12, 15_000, NONE], // reading Cl[0][15000] as condition is allowed!
        ];
        assert_no_cl0_clobber(PieceId::E0, &ok, PROTECTED_CL0_CROSS_SCAN_RANGE);
    }

    #[test]
    #[should_panic(expected = "Amendment-4(a) Cl[0] clobber")]
    fn test_cl0_clobber_guard_rejects_hmr_write() {
        let bad: Vec<Row> = vec![[12, 10, 14_400, NONE]];
        assert_no_cl0_clobber(PieceId::E1ScanD, &bad, PROTECTED_CL0_CROSS_SCAN_RANGE);
    }

    #[test]
    fn test_apply_splices_linear_multi_range() {
        let mut rows: Vec<Row> = (0u16..10).map(|i| [6, i, NONE, NONE]).collect();
        apply_splices(
            PieceId::Patch(5),
            &mut rows,
            vec![
                RowSplice {
                    range: 6..8,
                    replacement: vec![[6, 106, NONE, NONE]],
                },
                RowSplice {
                    range: 2..3,
                    replacement: vec![[6, 102, NONE, NONE], [6, 103, NONE, NONE]],
                },
            ],
        );
        let qs: Vec<u16> = rows.iter().map(|r| r[1]).collect();
        assert_eq!(qs, vec![0, 1, 102, 103, 3, 4, 5, 106, 8, 9]);
    }

    #[test]
    #[should_panic(expected = "overlapping splices")]
    fn test_apply_splices_rejects_overlap() {
        let mut rows: Vec<Row> = vec![[6, 0, NONE, NONE]; 10];
        apply_splices(
            PieceId::Patch(12),
            &mut rows,
            vec![
                RowSplice {
                    range: 2..6,
                    replacement: vec![],
                },
                RowSplice {
                    range: 5..8,
                    replacement: vec![],
                },
            ],
        );
    }

    #[test]
    fn test_post_decode_walkgen_splice_rev_impl_vs_rev_sector_exact() {
        // End-to-end Amendment 4(b)+(c) test using REAL `walkgen::run` on n=17 (large enough to
        // exercise ws_tag[3] at stride 16!): compare `RevSector` (VARIANT_B, 5 tags + aux=l[n+1])
        // against `RevImpl` (VARIANT_A, 4 tags, dropping ws_tag[3] for real -1 Q peak!) spliced
        // post-decode over a verified untouched loan pool.
        let n = 17usize;
        let ni = n as i32;
        let mut l: Vec<i32> = (0..ni).collect();
        l.extend([36, 37]);
        let mut r: Vec<i32> = (ni..2 * ni).collect();
        r.extend([38, ni]);
        let loan: Vec<i32> = (50..90).collect(); // 40 dirty-borrow loan wires
        let cfg_b = WalkCfg {
            n,
            kind: walkgen::Kind::RevSector,
            tags: 5,
            l: l.clone(),
            r: r.clone(),
            loan: loan.clone(),
            ws_tag: vec![39, 40, 41, 42, -1, -1, -1],
            sign: 43,
            fire: 44,
            tst: 45,
            aux: 37, // aliases l[n+1]=37 (matches walkpack.rs:43,46!)
        };
        let cfg_a = WalkCfg {
            n,
            kind: walkgen::Kind::RevImpl,
            tags: 4,
            l,
            r,
            loan,
            ws_tag: vec![39, 40, 41, -1, -1, -1, -1], // drops wire 42 (-1 Q!)
            sign: 43,
            fire: 44,
            tst: 45,
            aux: -1,
        };
        // Remap through a permutation that moves active wire 42 -> phys 90 (so VARIANT_A fits in
        // width 90 [< 90], whereas VARIANT_B uses phys 90 -> width 91!).
        let mut w2p: Vec<u16> = (0..91u16).collect();
        w2p[42] = 90;
        w2p[90] = 42;

        let mut base = vec![[6, 0, NONE, NONE]]; // prefix gate
        let region_b = emit_walkgen_post_decode(&cfg_b, Some(&w2p), &[], 91);
        assert!(region_b.iter().any(|&row| row_max_qubit(row) == Some(90)));
        let r_start = base.len();
        base.extend_from_slice(&region_b);
        let r_end = base.len();
        base.push([8, 0, 1, NONE]); // suffix gate

        let region_a = emit_walkgen_post_decode(&cfg_a, Some(&w2p), &[], 90);
        assert!(region_a.iter().all(|&row| row_max_qubit(row).map_or(true, |q| q < 90)));

        // Exact unitary equivalence on valid modular-inversion inputs (l = 17-bit Mersenne prime
        // 2^17 - 1 = 131071, random r in [1, l-1] so gcd(l, r) = 1, plus ALL 40 dirty-borrow loan
        // wires 50..90 in arbitrary random states!):
        // Verify BOTH (1) Fwd(RevSector) === Fwd(RevImpl), and
        // (2) exact round-trip Fwd(RevSector) followed by spliced RevImpl === Identity!
        let fwd_b: Vec<Row> = region_b.iter().rev().copied().collect();
        let fwd_a: Vec<Row> = region_a.iter().rev().copied().collect();
        let fwd_b_ops: Vec<_> = fwd_b.iter().map(|&r| row_to_op(r)).collect();
        let fwd_a_ops: Vec<_> = fwd_a.iter().map(|&r| row_to_op(r)).collect();
        let rev_a_ops: Vec<_> = region_a.iter().map(|&r| row_to_op(r)).collect();

        let mut xof = {
            let mut h = Shake256::default();
            h.update(b"qrecord-cuts-walkgen-rev-n17-v1");
            h.finalize_xof()
        };
        let mut init_q = vec![0u64; 91];
        // Set l[0..17] = 2^17 - 1 (odd prime, all 64 shots) and r[0..17] = random nonzero < l.
        for bit in 0..17usize {
            init_q[bit] = u64::MAX;
        }
        let mut buf = [0u8; 8];
        for shot in 0..64u32 {
            xof.read(&mut buf);
            let rv = (u64::from_le_bytes(buf) % ((1u64 << 17) - 2)) + 1; // 1 <= r <= 2^17 - 2
            for bit in 0..17usize {
                if ((rv >> bit) & 1) != 0 {
                    init_q[17 + bit] |= 1u64 << shot;
                }
            }
        }
        // Arbitrary dirty loan wires 50..90!
        for q in 50..90usize {
            xof.read(&mut buf);
            init_q[q] = u64::from_le_bytes(buf);
        }
        // Guard/aux/tag/sign/fire/tst [36..=45, 90] remain clean |0>.
        let mut xof_a = {
            let mut h = Shake256::default();
            h.update(b"qrecord-cuts-walkgen-rev-n17-xof-a");
            h.finalize_xof()
        };
        let mut xof_b = {
            let mut h = Shake256::default();
            h.update(b"qrecord-cuts-walkgen-rev-n17-xof-b");
            h.finalize_xof()
        };
        let mut sim_b = Simulator::new(91, 4, &mut xof_b);
        let mut sim_a = Simulator::new(91, 4, &mut xof_a);
        sim_b.qubits.copy_from_slice(&init_q);
        sim_a.qubits.copy_from_slice(&init_q);
        sim_b.apply_iter(fwd_b_ops.iter());
        sim_a.apply_iter(fwd_a_ops.iter());
        assert_eq!(sim_b.qubits, sim_a.qubits, "Fwd(RevImpl) vs Fwd(RevSector) qubit mismatch");
        assert_eq!(sim_b.phase, sim_a.phase, "Fwd(RevImpl) vs Fwd(RevSector) phase mismatch");

        // Round-trip: apply spliced RevImpl (VARIANT_A) to Fwd(RevSector) output -> must equal init_q!
        sim_b.apply_iter(rev_a_ops.iter());
        assert_eq!(sim_b.qubits, init_q, "Fwd(RevSector) + RevImpl round-trip != Identity");
        assert_eq!(sim_b.phase, 0, "Fwd(RevSector) + RevImpl phase != 0");

        // Also test `apply_splices` + `splice_walkgen_region` end-to-end (incl. Amendment-4(b) host check).
        let mut spliced = base.clone();
        apply_splices(
            PieceId::Patch(12),
            &mut spliced,
            vec![RowSplice {
                range: r_start..r_end,
                replacement: region_a,
            }],
        );
        assert!(spliced.iter().all(|&row| row_max_qubit(row).map_or(true, |q| q < 90)));

        let mut dummy_item: Vec<Row> = vec![[6, 0, NONE, NONE], [8, 1, 2, NONE], [6, 3, NONE, NONE]];
        splice_walkgen_region(PieceId::Patch(5), &mut dummy_item, 1..2, &cfg_a, Some(&w2p), &[], 90);
        assert!(dummy_item.len() > 2);
        assert!(dummy_item.iter().all(|&row| row_max_qubit(row).map_or(true, |q| q < 90)));
    }
}
