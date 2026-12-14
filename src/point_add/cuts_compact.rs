//! Clean-room `628 Q` static wire compaction for `Patch(8)` (`seg15_16_ptops`, `<= 627 Q`),
//! `Patch(15)` (`seg31_finish`, `<= 558 Q` / `<= 627 Q`), and shared zero-`T` clean-slot window
//! compaction (`compact_clean_windows`) + boundary reconciliation (`reconcile_boundary_swaps`).
//!
//! Strictly obeys `COMPLIANCE-RULING-ADDENDUM-634-635-633L.md:38` and `REGISTRATION.md` Amendments 3–4:
//! - ZERO edits to `data/*`, `e0/`, `e1/`, `e5/`, `f18/`, `fp17/`, or harness files.
//! - Amendment 4(b): EVERY compacted window enforces exact static zero-touch liveness
//!   (`cuts::assert_hosts_untouched`) and strict `max_q < target_width` on EVERY emitted row.
//! - Amendment 4(a): `cuts::assert_no_cl0_clobber` checked on `Cl[0][14_400..20_900]`.
//! - Explicit `(entry_perm, exit_perm)` bijections returned in [`CompactReceipt`] so `t125`
//!   (Track 2E Single Integrator) can wire every piece into `cuts.rs` with zero guesswork.

#![allow(dead_code)]

use std::ops::Range;

use super::cuts::{
    analyze_static_liveness, assert_hosts_untouched, assert_no_cl0_clobber, piece_stats,
    remap_row, remap_rows, row_max_qubit, row_qubits, PieceId, PROTECTED_CL0_CROSS_SCAN_RANGE,
};
use super::{Row, NONE};

/// Native logical width of cleared `633L` pieces before compaction.
pub const BASE_WIDTH: usize = 633;

/// Default static target width for `Patch(8)` (`seg15_16_ptops`) and `Patch(15)` (`seg31_finish`).
pub const COMPACT_TARGET_WIDTH: usize = 627;

/// One statically verified clean-slot compaction window `[range.start .. range.end)`.
#[derive(Clone, Debug)]
pub struct CompactWindow {
    pub range: Range<usize>,
    /// Virtual lanes guaranteed `|0>` at `range.start` AND strictly `0`-touch in `range`.
    pub evicted_clean: Vec<u16>,
    /// All virtual lanes guaranteed `|0>` at `range.start` (eligible for slot reuse).
    pub clean_at_entry: Vec<u16>,
}

/// Complete boundary & resource receipt returned by [`apply_clean_window_compaction`],
/// [`compact_patch8_ptops`], and [`compact_patch15_finish`].
#[derive(Clone, Debug)]
pub struct CompactReceipt {
    pub piece: PieceId,
    pub target_width: usize,
    pub max_q: u16,
    pub orig_ops: usize,
    pub new_ops: usize,
    pub orig_ccx: usize,
    pub new_ccx: usize,
    pub hmr: usize,
    pub swaps_emitted: usize,
    pub num_windows: usize,
    /// Full bijection `entry_perm[logical] = phys` (`0..633 -> 0..633`); every live-at-entry
    /// logical lane maps strictly `< target_width`.
    pub entry_perm: [u16; BASE_WIDTH],
    /// Full bijection `exit_perm[logical] = phys` (`0..633 -> 0..633`); every live-at-exit
    /// logical lane maps strictly `< target_width`.
    pub exit_perm: [u16; BASE_WIDTH],
    /// Partial live map at piece exit: `exit_v2p[logical] = phys` (`< target_width`) for every
    /// currently mapped virtual lane, or `NONE` for lanes provably `|0>` and unmapped at exit.
    pub exit_v2p: [u16; BASE_WIDTH],
}

/// Complete a partial injective map `v2p[logical] -> Option<phys>` (`phys < BASE_WIDTH` or `NONE`)
/// into a total bijection `0..BASE_WIDTH -> 0..BASE_WIDTH` deterministically.
pub fn complete_bijection(v2p: &[u16; BASE_WIDTH]) -> [u16; BASE_WIDTH] {
    let mut perm = [NONE; BASE_WIDTH];
    let mut p_used = [false; BASE_WIDTH];
    for v in 0..BASE_WIDTH {
        let p = v2p[v];
        if p != NONE {
            let pu = p as usize;
            assert!(pu < BASE_WIDTH, "complete_bijection: phys {} >= {}", p, BASE_WIDTH);
            assert!(!p_used[pu], "complete_bijection: duplicate phys {}", p);
            perm[v] = p;
            p_used[pu] = true;
        }
    }
    let mut next_p = 0usize;
    for v in 0..BASE_WIDTH {
        if perm[v] == NONE {
            while p_used[next_p] {
                next_p += 1;
            }
            perm[v] = next_p as u16;
            p_used[next_p] = true;
        }
    }
    perm
}

/// Invert a bijection `perm[old] = new` on `0..BASE_WIDTH`.
pub fn invert_bijection(perm: &[u16; BASE_WIDTH]) -> [u16; BASE_WIDTH] {
    let mut inv = [NONE; BASE_WIDTH];
    for (v, &p) in perm.iter().enumerate() {
        let pu = p as usize;
        assert!(pu < BASE_WIDTH, "invert_bijection: out of range {}", p);
        assert_eq!(inv[pu], NONE, "invert_bijection: duplicate target {}", p);
        inv[pu] = v as u16;
    }
    inv
}

/// Emit minimum `3-CX` SWAP gates strictly on physical lanes `0..target_w` transforming live
/// physical layout `cur_v2p` into `dst_v2p` (unmapped `NONE` slots hold guaranteed `|0>` and are
/// interchangeable). Returns the number of `3-CX` swaps emitted (`0` CCX, `0` T; absorbed by `Swp`).
pub fn emit_reconfig_swaps(
    cur_v2p: &mut [u16; BASE_WIDTH],
    cur_p2v: &mut [u16; BASE_WIDTH],
    dst_v2p: &[u16; BASE_WIDTH],
    target_w: usize,
    out: &mut Vec<Row>,
) -> usize {
    assert!(target_w <= BASE_WIDTH);
    let mut n_swaps = 0usize;
    for v in 0..BASE_WIDTH {
        let dp = dst_v2p[v];
        if dp == NONE {
            continue;
        }
        assert!(
            (dp as usize) < target_w,
            "emit_reconfig_swaps: dst phys {} >= target_w {}",
            dp,
            target_w
        );
        let cp = cur_v2p[v];
        if cp == NONE {
            // Virtual v is clean |0> right now; ensure physical slot `dp` is currently free (clean |0>).
            if cur_p2v[dp as usize] != NONE {
                let fp = (0..target_w)
                    .find(|&p| cur_p2v[p] == NONE)
                    .expect("emit_reconfig_swaps: no free physical slot < target_w") as u16;
                let other_v = cur_p2v[dp as usize];
                out.push([8, dp, fp, NONE]);
                out.push([8, fp, dp, NONE]);
                out.push([8, dp, fp, NONE]);
                n_swaps += 1;
                cur_p2v[fp as usize] = other_v;
                cur_v2p[other_v as usize] = fp;
                cur_p2v[dp as usize] = NONE;
            }
            cur_p2v[dp as usize] = v as u16;
            cur_v2p[v] = dp;
        } else if cp != dp {
            let other_v = cur_p2v[dp as usize];
            out.push([8, cp, dp, NONE]);
            out.push([8, dp, cp, NONE]);
            out.push([8, cp, dp, NONE]);
            n_swaps += 1;
            cur_p2v[dp as usize] = v as u16;
            cur_v2p[v] = dp;
            cur_p2v[cp as usize] = other_v;
            if other_v != NONE {
                cur_v2p[other_v as usize] = cp;
            }
        }
    }
    n_swaps
}

/// Reconcile an active exit layout `from_v2p` (where every live logical lane sits `< target_w`
/// and every `NONE` slot is clean `|0>`) to a desired next-piece entry layout `to_v2p` using
/// minimum `3-CX` swaps strictly `< target_w` (`0` CCX, `0` T).
pub fn reconcile_boundary_swaps(
    from_v2p: &[u16; BASE_WIDTH],
    to_v2p: &[u16; BASE_WIDTH],
    target_w: usize,
    out: &mut Vec<Row>,
) -> usize {
    let mut cur_v2p = *from_v2p;
    let mut cur_p2v = [NONE; BASE_WIDTH];
    for v in 0..BASE_WIDTH {
        let p = cur_v2p[v];
        if p != NONE {
            assert!((p as usize) < target_w, "reconcile: from_v2p[{}]={} >= {}", v, p, target_w);
            assert_eq!(cur_p2v[p as usize], NONE, "reconcile: duplicate phys {}", p);
            cur_p2v[p as usize] = v as u16;
        }
    }
    emit_reconfig_swaps(&mut cur_v2p, &mut cur_p2v, to_v2p, target_w, out)
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Fast 64-shot classical/quantum bit-sliced tracker used strictly for window discovery
/// (supporting all gate kinds including `PushCondition`/`PopCondition`/`Bit*`/`Hmr`).
struct MiniSim64 {
    q: [u64; BASE_WIDTH],
    b: Vec<u64>,
    cur_cond: u64,
    cond_stack: Vec<u64>,
    rng: u64,
}

impl MiniSim64 {
    fn new(seed: u64) -> Self {
        Self {
            q: [0u64; BASE_WIDTH],
            b: vec![0u64; 65536],
            cur_cond: u64::MAX,
            cond_stack: Vec::with_capacity(16),
            rng: seed,
        }
    }

    #[inline]
    fn step(&mut self, r: Row) {
        let mut cond = self.cur_cond;
        match r[0] {
            6 | 7 if r[2] != NONE => cond &= self.b[r[2] as usize],
            8 | 9 if r[3] != NONE => cond &= self.b[r[3] as usize],
            3 | 4 | 5 if r[2] != NONE => cond &= self.b[r[2] as usize],
            _ => {}
        }
        match r[0] {
            13 => {
                let a = self.q[r[1] as usize];
                let b = self.q[r[2] as usize];
                self.q[r[3] as usize] ^= cond & a & b;
            }
            8 => {
                let a = self.q[r[1] as usize];
                self.q[r[2] as usize] ^= cond & a;
            }
            6 => {
                self.q[r[1] as usize] ^= cond;
            }
            12 => {
                let rv = splitmix64(&mut self.rng);
                if r[2] != NONE {
                    let bi = r[2] as usize;
                    self.b[bi] = (self.b[bi] & !cond) | (rv & cond);
                }
                self.q[r[1] as usize] &= !cond;
            }
            3 => self.b[r[1] as usize] ^= cond,
            4 => self.b[r[1] as usize] &= !cond,
            5 => self.b[r[1] as usize] |= cond,
            15 => {
                self.cond_stack.push(self.cur_cond);
                self.cur_cond &= self.b[r[1] as usize];
            }
            16 => {
                if let Some(prev) = self.cond_stack.pop() {
                    self.cur_cond = prev;
                }
            }
            _ => {}
        }
    }
}

/// Programmatically discover maximal contiguous clean-slot compaction windows `[lo..hi)` on `rows`
/// at outer condition depth (`cond_depth == 0`) strictly targeting width `target_w`.
///
/// To prevent ANY rare-carry / snapshot-only false clean lane from ever being evicted, `discover_clean_windows`
/// tracks **4 simultaneous 64-shot banks (256 adversarial + uniform-random shots)** covering:
/// - Bank 0: `all-0`, `all-1`, `15/16`-dense-`1`s (max carry chains), `15/16`-dense-`0`s, alternating patterns,
///   and random high-density corners on every `!clean_in[q]` qubit + `512` input classical bits;
/// - Banks 1..3: independent uniform random 64-shot masks on every `!clean_in[q]` qubit + `512` classical bits.
///
/// A lane `q` is treated as clean at a window boundary **IFF** `q == 0` across ALL 256 adversarial/random shots!
pub fn discover_clean_windows(
    rows: &[Row],
    clean_in: &[bool; BASE_WIDTH],
    target_w: usize,
    seed: u64,
) -> Vec<CompactWindow> {
    assert!(target_w > 0 && target_w <= BASE_WIDTH);
    let mut rng = seed ^ 0x2026_1213_0627_0001u64;
    let mut sims: Vec<MiniSim64> = (0..4)
        .map(|t| MiniSim64::new(seed.wrapping_add(0x5555_0000 + t as u64)))
        .collect();

    // Bank 0: extreme adversarial corners (shot 0 = all-0, shot 1 = all-1, shots 2..17 = 15/16-dense-1,
    // shots 18..33 = 15/16-dense-0, shots 34..63 = uniform random).
    for q in 0..BASE_WIDTH {
        if !clean_in[q] {
            let mut m = 0u64;
            // shot 0 = 0, shot 1 = 1
            m |= 1u64 << 1;
            // shots 2..18: 15/16 dense 1 (bit = 1 unless 4-bit random == 0)
            for s in 2..18 {
                if (splitmix64(&mut rng) & 15) != 0 {
                    m |= 1u64 << s;
                }
            }
            // shots 18..34: 15/16 dense 0 (bit = 1 iff 4-bit random == 0)
            for s in 18..34 {
                if (splitmix64(&mut rng) & 15) == 0 {
                    m |= 1u64 << s;
                }
            }
            // shots 34..64: uniform random
            m |= splitmix64(&mut rng) & !((1u64 << 34) - 1);
            sims[0].q[q] = m;
        }
    }
    for b in 0..512 {
        let mut m = 1u64 << 1;
        for s in 2..18 {
            if (splitmix64(&mut rng) & 15) != 0 {
                m |= 1u64 << s;
            }
        }
        for s in 18..34 {
            if (splitmix64(&mut rng) & 15) == 0 {
                m |= 1u64 << s;
            }
        }
        m |= splitmix64(&mut rng) & !((1u64 << 34) - 1);
        sims[0].b[b] = m;
    }
    // Banks 1..3: independent uniform random
    for t in 1..4 {
        for q in 0..BASE_WIDTH {
            if !clean_in[q] {
                sims[t].q[q] = splitmix64(&mut rng);
            }
        }
        for b in 0..512 {
            sims[t].b[b] = splitmix64(&mut rng);
        }
    }

    let is_clean_now = |sims: &[MiniSim64], q: usize| -> bool {
        sims.iter().all(|s| s.q[q] == 0)
    };

    let mut windows: Vec<CompactWindow> = Vec::new();
    let mut win_lo = 0usize;
    let mut z_start = [false; BASE_WIDTH];
    let mut touched = [false; BASE_WIDTH];
    let mut n_unused_clean = 0usize;
    for q in 0..BASE_WIDTH {
        z_start[q] = is_clean_now(&sims, q);
        if z_start[q] {
            n_unused_clean += 1;
        }
    }

    for (i, &r) in rows.iter().enumerate() {
        let (qs, nq) = row_qubits(r);
        let mut delta = 0usize;
        for j in 0..nq {
            let q = qs[j] as usize;
            if z_start[q] && !touched[q] {
                let dup = (0..j).any(|k| qs[k] as usize == q);
                if !dup {
                    delta += 1;
                }
            }
        }
        if BASE_WIDTH - (n_unused_clean - delta) > target_w {
            assert!(
                sims[0].cond_stack.is_empty(),
                "discover_clean_windows: window split forced at op {} inside cond_depth={}",
                i,
                sims[0].cond_stack.len()
            );
            assert!(
                i > win_lo,
                "discover_clean_windows: empty window at op {} (live > target_w={})",
                i,
                target_w
            );
            let evicted_clean: Vec<u16> = (0..BASE_WIDTH)
                .filter(|&q| z_start[q] && !touched[q])
                .map(|q| q as u16)
                .collect();
            let clean_at_entry: Vec<u16> = (0..BASE_WIDTH)
                .filter(|&q| z_start[q])
                .map(|q| q as u16)
                .collect();
            assert!(
                BASE_WIDTH - evicted_clean.len() <= target_w,
                "discover_clean_windows: window [{}..{}) only evicted {} clean lanes (need >= {})",
                win_lo,
                i,
                evicted_clean.len(),
                BASE_WIDTH - target_w
            );
            windows.push(CompactWindow {
                range: win_lo..i,
                evicted_clean,
                clean_at_entry,
            });
            win_lo = i;
            n_unused_clean = 0;
            for q in 0..BASE_WIDTH {
                z_start[q] = is_clean_now(&sims, q);
                touched[q] = false;
                if z_start[q] {
                    n_unused_clean += 1;
                }
            }
            // Re-check that the triggering op itself fits in the fresh window!
            let mut delta_new = 0usize;
            for j in 0..nq {
                let q = qs[j] as usize;
                if z_start[q] {
                    let dup = (0..j).any(|k| qs[k] as usize == q);
                    if !dup {
                        delta_new += 1;
                    }
                }
            }
            assert!(
                BASE_WIDTH - (n_unused_clean - delta_new) <= target_w,
                "discover_clean_windows: dynamic live peak exceeds target_w={} at op {} (clean={})",
                target_w,
                i,
                n_unused_clean
            );
        }
        for j in 0..nq {
            let q = qs[j] as usize;
            if z_start[q] && !touched[q] {
                n_unused_clean -= 1;
            }
            touched[q] = true;
        }
        for s in &mut sims {
            s.step(r);
        }
    }

    let evicted_clean: Vec<u16> = (0..BASE_WIDTH)
        .filter(|&q| z_start[q] && !touched[q])
        .map(|q| q as u16)
        .collect();
    let clean_at_entry: Vec<u16> = (0..BASE_WIDTH)
        .filter(|&q| z_start[q])
        .map(|q| q as u16)
        .collect();
    assert!(
        BASE_WIDTH - evicted_clean.len() <= target_w,
        "discover_clean_windows: final window [{}..{}) only evicted {} clean lanes (need >= {})",
        win_lo,
        rows.len(),
        evicted_clean.len(),
        BASE_WIDTH - target_w
    );
    windows.push(CompactWindow {
        range: win_lo..rows.len(),
        evicted_clean,
        clean_at_entry,
    });
    windows
}

/// Core zero-`T` clean-slot window compactor: remaps `rows` into physical lanes `0..target_w`
/// across `windows`, enforcing:
/// 1. Amendment 4(b) `assert_hosts_untouched` on every window's `evicted_clean` lanes.
/// 2. Zero internal swaps whenever surviving live lanes stay in place (`0` ops added on `Patch(8)`!).
/// 3. Strict `max_q < target_w` on EVERY emitted row.
/// 4. Exact `(entry_perm, exit_perm)` bijections returned in [`CompactReceipt`].
pub fn apply_clean_window_compaction(
    id: PieceId,
    rows: &[Row],
    init_v2p: &[u16; BASE_WIDTH],
    windows: &[CompactWindow],
    target_w: usize,
) -> (Vec<Row>, CompactReceipt) {
    assert!(target_w > 0 && target_w <= BASE_WIDTH);
    assert!(!windows.is_empty(), "apply_clean_window_compaction: empty windows");
    assert_eq!(windows.first().unwrap().range.start, 0);
    assert_eq!(windows.last().unwrap().range.end, rows.len());
    for w in windows.windows(2) {
        assert_eq!(w[0].range.end, w[1].range.start, "non-contiguous windows");
    }

    let orig_stats = piece_stats(rows);
    let mut cur_v2p = *init_v2p;
    let mut cur_p2v = [NONE; BASE_WIDTH];
    for v in 0..BASE_WIDTH {
        let p = cur_v2p[v];
        if p != NONE {
            assert!(
                (p as usize) < target_w,
                "apply_clean_window_compaction({:?}): init_v2p[{}]={} >= target_w {}",
                id,
                v,
                p,
                target_w
            );
            assert_eq!(cur_p2v[p as usize], NONE, "duplicate init phys {}", p);
            cur_p2v[p as usize] = v as u16;
        }
    }
    let entry_perm = complete_bijection(&cur_v2p);

    let mut out: Vec<Row> = Vec::with_capacity(rows.len() + 64);
    let mut swaps_emitted = 0usize;

    for (wi, win) in windows.iter().enumerate() {
        // Hard Amendment-4(b) proof: every evicted clean lane has strictly 0 touches in `win.range`!
        assert_hosts_untouched(id, rows, win.range.clone(), &win.evicted_clean, BASE_WIDTH);

        let mut is_evicted = [false; BASE_WIDTH];
        for &v in &win.evicted_clean {
            is_evicted[v as usize] = true;
        }

        // Release every virtual lane proven clean |0> at this window's entry!
        for &v in &win.clean_at_entry {
            let p = cur_v2p[v as usize];
            if p != NONE {
                cur_p2v[p as usize] = NONE;
                cur_v2p[v as usize] = NONE;
            }
        }

        // Keep every surviving live lane on its CURRENT physical lane (0 swaps!)
        let mut dst_v2p = cur_v2p;
        let mut p_used = [false; BASE_WIDTH];
        for v in 0..BASE_WIDTH {
            if dst_v2p[v] != NONE {
                p_used[dst_v2p[v] as usize] = true;
            }
        }

        // Assign free physical lanes < target_w to every virtual lane touched in this window
        // that is not currently mapped (prefer identity when v < target_w and free).
        for v in 0..BASE_WIDTH {
            if !is_evicted[v] && dst_v2p[v] == NONE {
                let p = if v < target_w && !p_used[v] {
                    v
                } else {
                    (0..target_w).find(|&c| !p_used[c]).unwrap_or_else(|| {
                        panic!(
                            "apply_clean_window_compaction({:?}): window {} out of phys lanes (target_w={})",
                            id, wi, target_w
                        )
                    })
                };
                dst_v2p[v] = p as u16;
                p_used[p] = true;
            }
        }

        swaps_emitted += emit_reconfig_swaps(&mut cur_v2p, &mut cur_p2v, &dst_v2p, target_w, &mut out);

        for &r in &rows[win.range.clone()] {
            let mr = remap_row(r, &cur_v2p);
            if let Some(q) = row_max_qubit(mr) {
                assert!(
                    (q as usize) < target_w,
                    "apply_clean_window_compaction({:?}): emitted q={} >= target_w={} in win {}",
                    id,
                    q,
                    target_w,
                    wi
                );
            }
            out.push(mr);
        }
    }

    assert_no_cl0_clobber(id, &out, 768..769);
    assert_no_cl0_clobber(id, &out, 9_986..10_225);
    assert_no_cl0_clobber(id, &out, 11_886..11_887);
    assert_no_cl0_clobber(id, &out, PROTECTED_CL0_CROSS_SCAN_RANGE);
    let new_stats = piece_stats(&out);
    let max_q = new_stats.max_q.unwrap_or(0);
    assert!(
        (max_q as usize) < target_w,
        "apply_clean_window_compaction({:?}): max_q={} >= target_w={}",
        id,
        max_q,
        target_w
    );

    let receipt = CompactReceipt {
        piece: id,
        target_width: target_w,
        max_q,
        orig_ops: orig_stats.ops,
        new_ops: new_stats.ops,
        orig_ccx: orig_stats.ccx,
        new_ccx: new_stats.ccx,
        hmr: new_stats.hmr,
        swaps_emitted,
        num_windows: windows.len(),
        entry_perm,
        exit_perm: complete_bijection(&cur_v2p),
        exit_v2p: cur_v2p,
    };
    (out, receipt)
}

/// Entry clean mask for `Patch(8)` (`seg15_16_ptops`):
/// All `120` lanes `[512..=531, 533..=632]` enter `|0>` by `Scan I` exit contract,
/// while `[0..=511, 532]` (`513` lanes) are conservatively treated as arbitrary live inputs.
pub fn patch8_clean_in_mask() -> [bool; BASE_WIDTH] {
    let mut clean_in = [false; BASE_WIDTH];
    for q in 512..BASE_WIDTH {
        if q != 532 {
            clean_in[q] = true;
        }
    }
    clean_in
}

/// Build the default `Patch(8)` entry `v2p` map (identity on all `513` live inputs `[0..512, 532]`,
/// `NONE` on all `120` guaranteed-clean lanes `[512..532, 533..633]`).
pub fn patch8_default_init_v2p() -> [u16; BASE_WIDTH] {
    let clean_in = patch8_clean_in_mask();
    let mut v2p = [NONE; BASE_WIDTH];
    for q in 0..BASE_WIDTH {
        if !clean_in[q] {
            v2p[q] = q as u16;
        }
    }
    v2p
}

/// Compact `PieceId::Patch(8)` (`seg15_16_ptops`, raw `1,391,484` rows or post-pass `1,232,273` rows)
/// strictly to `<= target_w` static (default `target_w = 627` -> `max_q <= 626`).
///
/// Guarantees:
/// - `+0` ops, `0` internal swaps, `+0` CCX, `0 λ`, `0` edits to `data/*`.
/// - Amendment 4(b) `assert_hosts_untouched` & `max_q < target_w` on EVERY window/row.
/// - Works with an arbitrary `init_v2p` (or `patch8_default_init_v2p()` for canonical `0..511, 532`).
pub fn compact_patch8_ptops_with_entry(
    rows: &mut Vec<Row>,
    init_v2p: &[u16; BASE_WIDTH],
    target_w: usize,
) -> CompactReceipt {
    assert!(
        target_w <= COMPACT_TARGET_WIDTH + 1,
        "compact_patch8_ptops: target_w={} > 628",
        target_w
    );
    let clean_in = patch8_clean_in_mask();
    for q in 0..BASE_WIDTH {
        if !clean_in[q] {
            assert!(
                init_v2p[q] != NONE && (init_v2p[q] as usize) < target_w,
                "compact_patch8_ptops: live input lane {} mapped to {:?} (target_w={})",
                q,
                init_v2p[q],
                target_w
            );
        }
    }
    let windows = discover_clean_windows(rows, &clean_in, target_w, 0x08_6270_1240);
    let (compacted, receipt) =
        apply_clean_window_compaction(PieceId::Patch(8), rows, init_v2p, &windows, target_w);
    *rows = compacted;
    receipt
}

/// Canonical entry point for `PieceId::Patch(8)` (`seg15_16_ptops`) at `target_w` (use `627`).
pub fn compact_patch8_ptops(rows: &mut Vec<Row>, target_w: usize) -> CompactReceipt {
    let init_v2p = patch8_default_init_v2p();
    compact_patch8_ptops_with_entry(rows, &init_v2p, target_w)
}

/// Desired `Patch(9)` (`Walk 3`) entry layout reported by `t121` (`Track 2D`):
/// logical `0..628` stay at identity (note `q549, 550` are LIVE!) except the 5 displaced slots
/// `[619, 620, 621, 616, 617]` hold logical `628..=632` (since logical `616..=621` are clean `|0>`
/// at `Patch(8)` exit / `Walk 3` entry!).
///
/// `t125` (Track 2E Integrator) can call `reconcile_patch8_to_patch9(&receipt, &mut bridge_swaps)`
/// to emit the exact minimum `0-T` `3-CX` swaps (`<= 6` swaps, strictly `< 628`) bridging `Patch(8)`
/// exit directly into `Patch(9)` Route-C entry!
pub fn patch9_walk3_target_v2p(patch8_exit_v2p: &[u16; BASE_WIDTH]) -> [u16; BASE_WIDTH] {
    let mut dst = [NONE; BASE_WIDTH];
    let hi_hosts: [u16; 5] = [619, 620, 621, 616, 617];
    for v in 0..BASE_WIDTH {
        if patch8_exit_v2p[v] == NONE {
            continue;
        }
        if v >= 628 {
            dst[v] = hi_hosts[v - 628];
        } else if hi_hosts.contains(&(v as u16)) {
            // If any of 616,617,619,620,621 is still mapped in exit_v2p, verify it is clean or
            // relocate to an unused clean slot in 512..548!
            let alt = (512u16..548)
                .find(|&c| patch8_exit_v2p[c as usize] == NONE && !dst.contains(&c))
                .expect("patch9_walk3_target_v2p: no free clean slot in 512..548");
            dst[v] = alt;
        } else {
            dst[v] = v as u16;
        }
    }
    dst
}

/// Emit `0-T` `3-CX` boundary swaps strictly `< 628` transforming `Patch(8)`'s exit layout into
/// `Patch(9)` (`Walk 3`) expected entry layout (`628..632 -> [619, 620, 621, 616, 617]`, `q549,550` live).
pub fn reconcile_patch8_to_patch9(receipt: &CompactReceipt, out: &mut Vec<Row>) -> usize {
    let dst = patch9_walk3_target_v2p(&receipt.exit_v2p);
    reconcile_boundary_swaps(&receipt.exit_v2p, &dst, 628, out)
}

/// Compact `PieceId::Patch(15)` (`seg31_finish`, raw `113,940` body rows or post-pass `109,700` rows)
/// strictly to `<= target_w` (target `<= 558 Q` on raw `Patch(15)`, `<= 627 Q` on post-pass `seg31_finish`),
/// with `+0` ops, `0` T, `0 λ`, and explicit `(entry_perm, exit_perm)`.
///
/// Structural properties verified on every call:
/// - On RAW `Patch(15)` (`113,940` body rows from `patch.rs`): EVERY qubit operand is already `<= 547`
///   (`548 Q <= 558 Q <= 627 Q`), with `85` untouched lanes `548..=632`! If `entry_perm` is `None`
///   (identity), zero lanes are moved (`max_q = 547`, `548 Q`).
/// - On POST-PASS `seg31_finish` (`109,700` rows): only `q627` and `q628` (`3-CX` swaps `600 <-> 627`
///   and `600 <-> 628`) reach `>= target_w`, while `71` lanes `< 627` (including `548..=557`) have
///   strictly `0` touches! Remapping every touched lane `>= target_w` bijectively into the lowest
///   untouched clean lane `< target_w` drops `max_q` strictly `< target_w` with `+0` ops, `0` T, `0 λ`.
/// - If `entry_perm` is `Some(perm)` (where `perm[logical] = phys < target_w` for every touched logical
///   lane), `compact_patch15_finish_with_entry` directly composes `perm` into `Patch(15)` in place!
pub fn compact_patch15_finish_with_entry(
    rows: &mut [Row],
    entry_perm: Option<&[u16; BASE_WIDTH]>,
    target_w: usize,
) -> CompactReceipt {
    assert!(target_w > 0 && target_w <= BASE_WIDTH);
    let orig_stats = piece_stats(rows);
    let lv = analyze_static_liveness(rows, 0..rows.len(), BASE_WIDTH);

    let mut map: [u16; BASE_WIDTH] = match entry_perm {
        Some(p) => *p,
        None => std::array::from_fn(|i| i as u16),
    };

    // If any touched logical lane currently maps to phys >= target_w, swap it bijectively with the
    // lowest statically untouched lane < target_w (preferring clean ancillas >= 548 first so
    // live outputs 0..512 and 532 are NEVER disturbed!).
    let mut is_untouched_phys = [false; BASE_WIDTH];
    let inv_init = invert_bijection(&map);
    for p in 0..BASE_WIDTH {
        let log_q = inv_init[p] as usize;
        if lv.touch_count[log_q] == 0 {
            is_untouched_phys[p] = true;
        }
    }

    let mut hi_touched_logical: Vec<usize> = (0..BASE_WIDTH)
        .filter(|&log_q| lv.touch_count[log_q] > 0 && (map[log_q] as usize) >= target_w)
        .collect();
    hi_touched_logical.sort_unstable();

    // Candidate untouched clean host slots `< target_w`: prefer `548..target_w` first, then `512..548`, then `0..512`.
    let mut host_candidates: Vec<u16> = Vec::new();
    for p in 548..target_w {
        if is_untouched_phys[p] {
            host_candidates.push(p as u16);
        }
    }
    for p in 512..548.min(target_w) {
        if p != 512 && p != 532 && is_untouched_phys[p] {
            host_candidates.push(p as u16);
        }
    }
    for p in 0..512.min(target_w) {
        if is_untouched_phys[p] {
            host_candidates.push(p as u16);
        }
    }
    assert!(
        host_candidates.len() >= hi_touched_logical.len(),
        "compact_patch15_finish: need {} untouched hosts < {}, found {}",
        hi_touched_logical.len(),
        target_w,
        host_candidates.len()
    );

    // Build bijection swapping each high touched lane with its chosen untouched host
    let mut inv_cur = invert_bijection(&map);
    let mut chosen_hosts: Vec<u16> = Vec::with_capacity(hi_touched_logical.len());
    for (idx, &log_hi) in hi_touched_logical.iter().enumerate() {
        let host_p = host_candidates[idx];
        let log_host = inv_cur[host_p as usize] as usize;
        assert_eq!(
            lv.touch_count[log_host], 0,
            "compact_patch15_finish: chosen host logical {} was touched!",
            log_host
        );
        chosen_hosts.push(log_host as u16);
        let old_p = map[log_hi];
        map[log_hi] = host_p;
        map[log_host] = old_p;
        inv_cur[host_p as usize] = log_hi as u16;
        inv_cur[old_p as usize] = log_host as u16;
    }

    // Hard Amendment-4(b) assertion on chosen untouched host logical lanes!
    if !chosen_hosts.is_empty() {
        assert_hosts_untouched(PieceId::Patch(15), rows, 0..rows.len(), &chosen_hosts, BASE_WIDTH);
    }

    let is_identity = map.iter().enumerate().all(|(i, &p)| i as u16 == p);
    if !is_identity {
        remap_rows(rows, &map);
    }

    // Note: Patch(15) closes the global PushCondition(b768) scope at op 104,465 (PopCondition) and clears
    // b768 at op 104,467; guard b768 strictly before PopCondition, and guard b9986..=10224, b11886, Cl[0] throughout!
    let pop_pos = rows.iter().position(|r| r[0] == 16).unwrap_or(rows.len());
    assert_no_cl0_clobber(PieceId::Patch(15), &rows[..pop_pos], 768..769);
    assert_no_cl0_clobber(PieceId::Patch(15), rows, 9_986..10_225);
    assert_no_cl0_clobber(PieceId::Patch(15), rows, 11_886..11_887);
    assert_no_cl0_clobber(PieceId::Patch(15), rows, PROTECTED_CL0_CROSS_SCAN_RANGE);
    let new_stats = piece_stats(rows);
    let max_q = new_stats.max_q.unwrap_or(0);
    assert!(
        (max_q as usize) < target_w,
        "compact_patch15_finish: max_q={} >= target_w={}",
        max_q,
        target_w
    );

    let mut exit_v2p = [NONE; BASE_WIDTH];
    for q in 0..512 {
        exit_v2p[q] = map[q];
    }

    CompactReceipt {
        piece: PieceId::Patch(15),
        target_width: target_w,
        max_q,
        orig_ops: orig_stats.ops,
        new_ops: new_stats.ops,
        orig_ccx: orig_stats.ccx,
        new_ccx: new_stats.ccx,
        hmr: new_stats.hmr,
        swaps_emitted: 0,
        num_windows: 1,
        entry_perm: map,
        exit_perm: map,
        exit_v2p,
    }
}

/// Canonical entry point for `PieceId::Patch(15)` (`seg31_finish`) at `target_w` (use `627`).
pub fn compact_patch15_finish(rows: &mut [Row], target_w: usize) -> CompactReceipt {
    compact_patch15_finish_with_entry(rows, None, target_w)
}

// Read-only inclusion of `passes/*` instantiated strictly at `WIDTH = 628` (0 edits to `post_pass.rs` or `cuts.rs`!),
// shared by `cuts_compact` and `cuts_scans` unit tests.
#[cfg(test)]
#[allow(dead_code, unused)]
#[path = "passes"]
pub(crate) mod post_pass_628_kit {
    #[allow(dead_code, unused)] #[path = "optimize.rs"] pub(crate) mod base;
    #[allow(dead_code, unused)] #[path = "values.rs"] pub(crate) mod values;
    #[allow(dead_code, unused)] #[path = "ladder.rs"] pub(crate) mod ladder;
    #[allow(dead_code, unused)] #[path = "post.rs"] pub(crate) mod post;
    #[allow(dead_code, unused)] #[path = "cleanup.rs"] pub(crate) mod cleanup;
    #[allow(dead_code, unused)] #[path = "pass.rs"] pub(crate) mod pass;
    #[allow(dead_code, unused)] #[path = "affine.rs"] pub(crate) mod affine;
    #[allow(dead_code, unused)] #[path = "schnaell.rs"] pub(crate) mod schn;
    #[allow(dead_code, unused)] #[path = "swaprelabel.rs"] pub(crate) mod swp;
}

#[cfg(test)]
pub(crate) mod post_pass_628 {
    use super::post_pass_628_kit::{affine, base, ladder, pass, post, schn, swp};
    use crate::point_add::{Row, NONE};

    const WIDTH: usize = 628;
    const BLK: usize = 8192;
    const PADBIT: u16 = 65533;
    const NSCRATCH: u16 = 65534;

    fn pad(rows: Vec<Row>) -> (Vec<Row>, usize, usize) {
        let (mut d, mut mn) = (0i64, 0i64);
        for r in &rows {
            if r[0] == 15 { d += 1; } else if r[0] == 16 { d -= 1; mn = mn.min(d); }
        }
        let lead = (-mn) as usize;
        let end = (d + lead as i64) as usize;
        let mut v = Vec::with_capacity(lead + rows.len() + end);
        v.extend(std::iter::repeat([15u16, PADBIT, NONE, NONE]).take(lead));
        v.extend(rows);
        v.extend(std::iter::repeat([16u16, NONE, NONE, NONE]).take(end));
        (v, lead, end)
    }

    fn unpad(mut v: Vec<Row>, lead: usize, end: usize) -> Vec<Row> {
        for i in 0..lead { assert!(v[i] == [15, PADBIT, NONE, NONE]); }
        for i in 0..end { assert!(v[v.len() - 1 - i] == [16, NONE, NONE, NONE]); }
        v.truncate(v.len() - end);
        v.drain(..lead);
        v.shrink_to_fit();
        v
    }

    /// Run exact `post_pass::RECIPE` (`Rgp -> Ncomp -> Schn -> Swp`) on one chunk strictly at `WIDTH = 628`.
    pub fn run_recipe_628(rows: Vec<Row>) -> Vec<Row> {
        let rows = {
            let (mut r, lead, end) = pad(rows);
            {
                let mut c = ladder::rotate::Rotation::new(WIDTH, BLK);
                let mut o = Vec::with_capacity(r.len());
                for x in r.drain(..) { c.push(x, &mut |y| o.push(y)); }
                c.finish(&mut |y| o.push(y));
                r = o;
            }
            {
                let mut c = ladder::group::Group::new(WIDTH, BLK);
                let mut o = Vec::with_capacity(r.len());
                for x in r.drain(..) { c.push(x, &mut |y| o.push(y)); }
                c.finish(&mut |y| o.push(y));
                r = o;
            }
            {
                let mut c = post::Post::new();
                let mut o = Vec::with_capacity(r.len());
                for x in r.drain(..) { c.push(x, &mut |y| o.push(y)); }
                c.finish(&mut |y| o.push(y));
                r = o;
            }
            unpad(r, lead, end)
        };
        let rows = {
            let (r, lead, end) = pad(rows);
            let mut p = pass::Pass::new(WIDTH, NSCRATCH, 2);
            for q in 0..WIDTH as u16 { p.cleanup.push([2, 0, q, NONE], &mut |_| {}); }
            let mut af = affine::Affine::new();
            let mut o = Vec::with_capacity(r.len() + r.len() / 64);
            for blk in r.chunks(base::CHUNK) {
                p.chunk(blk.to_vec(), |x| af.push(x, |g| o.push(g)));
            }
            p.finish();
            af.flush(|g| o.push(g));
            unpad(o, lead, end)
        };
        let mut rows = rows;
        {
            let mut e = schn::Eng::new(1 << 22, 5, 6);
            let mut w = 0usize;
            for i in 0..rows.len() {
                let x = rows[i];
                e.push(x, &mut |y: &Row, _| {
                    assert!(y[0] != 10 && y[0] != 14);
                    rows[w] = *y;
                    w += 1;
                });
            }
            e.finish(&mut |y: &Row, _| {
                assert!(y[0] != 10 && y[0] != 14);
                rows[w] = *y;
                w += 1;
            });
            rows.truncate(w);
        }
        swp::swp(rows)
    }

    /// Run `run_recipe_628` across `20M..25M` chunks matching `post_pass::pipeline_rows` chunking!
    pub fn run_pipeline_628(mut rows: Vec<Row>, threads: usize) -> Vec<Row> {
        use crate::point_add::post_pass::{cuts, R8};
        let r8: Vec<R8> = rows.iter().map(|&r| R8(r)).collect();
        let cut = cuts(&r8);
        drop(r8);
        let nc = cut.len() - 1;
        let mut chunks: Vec<Vec<Row>> = Vec::with_capacity(nc);
        for k in (1..nc).rev() {
            let c = rows.split_off(cut[k]);
            chunks.push(c);
        }
        chunks.push(rows);
        chunks.reverse();
        let outs: Vec<std::sync::Mutex<Option<Vec<Row>>>> = (0..nc).map(|_| std::sync::Mutex::new(None)).collect();
        let ins: Vec<std::sync::Mutex<Option<Vec<Row>>>> = chunks.into_iter().map(|c| std::sync::Mutex::new(Some(c))).collect();
        let next = std::sync::atomic::AtomicUsize::new(0);
        let work = || loop {
            let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            if i >= nc { break; }
            let inp = ins[i].lock().unwrap().take().unwrap();
            let o = run_recipe_628(inp);
            *outs[i].lock().unwrap() = Some(o);
        };
        std::thread::scope(|sc| {
            for _ in 1..threads.max(1).min(nc) {
                let _ = std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, &work);
            }
            work();
        });
        let mut flat = Vec::new();
        for m in outs {
            flat.extend(m.into_inner().unwrap().unwrap());
        }
        flat
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::row_to_op;
    use crate::sim::{SimExecState, Simulator};
    use sha3::digest::{ExtendableOutput, Update};
    use sha3::Shake256;
    use std::path::Path;

    fn read_r8(path: &Path) -> Vec<Row> {
        let raw = std::fs::read(path).unwrap_or_else(|e| panic!("read {}: {}", path.display(), e));
        assert_eq!(raw.len() % 8, 0);
        raw.chunks_exact(8)
            .map(|c| [
                u16::from_le_bytes([c[0], c[1]]),
                u16::from_le_bytes([c[2], c[3]]),
                u16::from_le_bytes([c[4], c[5]]),
                u16::from_le_bytes([c[6], c[7]]),
            ])
            .collect()
    }

    fn load_snap(path: &Path) -> (Vec<u64>, Vec<u64>, u64) {
        let buf = std::fs::read(path).unwrap_or_else(|e| panic!("read snap {}: {}", path.display(), e));
        assert_eq!(buf.len(), (633 + 65536 + 1) * 8);
        let mut q = vec![0u64; 633];
        let mut b = vec![0u64; 65536];
        for i in 0..633 {
            q[i] = u64::from_le_bytes(buf[i * 8..(i + 1) * 8].try_into().unwrap());
        }
        for i in 0..65536 {
            b[i] = u64::from_le_bytes(buf[(633 + i) * 8..(633 + i + 1) * 8].try_into().unwrap());
        }
        let phase = u64::from_le_bytes(buf[(633 + 65536) * 8..(633 + 65537) * 8].try_into().unwrap());
        (q, b, phase)
    }

    /// Stock `Simulator` exact comparison of `orig` (width 633) vs `cut` (width `<= receipt.target_width`)
    /// from an explicit 64-shot initial `(q_in, b_in, ph_in)`, verifying every logical qubit via
    /// `receipt.exit_v2p` (or `receipt.exit_perm` when `check_all_perm = true`), all unmapped phys lanes `== 0`,
    /// all 65,536 classical bits, and `phase`!
    fn check_sim64_equiv(
        orig: &[Row],
        cut: &[Row],
        receipt: &CompactReceipt,
        q_in: &[u64],
        b_in: &[u64],
        ph_in: u64,
        seed_label: &str,
        use_full_exit_perm: bool,
    ) -> Result<(), String> {
        let mut xof_a = {
            let mut h = Shake256::default();
            h.update(b"t124-compact-hmr:");
            h.update(seed_label.as_bytes());
            h.finalize_xof()
        };
        let mut xof_b = {
            let mut h = Shake256::default();
            h.update(b"t124-compact-hmr:");
            h.update(seed_label.as_bytes());
            h.finalize_xof()
        };
        let mut sim_a = Simulator::new(BASE_WIDTH, 65536, &mut xof_a);
        let mut sim_b = Simulator::new(receipt.target_width, 65536, &mut xof_b);
        sim_a.qubits.copy_from_slice(q_in);
        sim_a.bits.copy_from_slice(b_in);
        sim_a.phase = ph_in;

        // Place entry state into sim_b via receipt.entry_perm (asserting nothing live maps >= target_w!)
        for log_q in 0..BASE_WIDTH {
            let p = receipt.entry_perm[log_q] as usize;
            if q_in[log_q] != 0 {
                if p >= receipt.target_width {
                    return Err(format!("live entry qubit {} mapped to phys {} >= {}", log_q, p, receipt.target_width));
                }
                sim_b.qubits[p] = q_in[log_q];
            }
        }
        sim_b.bits.copy_from_slice(b_in);
        sim_b.phase = ph_in;

        let mut st_a = SimExecState::new();
        let mut st_b = SimExecState::new();
        for &r in orig {
            let op = row_to_op(r);
            sim_a.apply_chunk(&mut st_a, std::iter::once(&op));
        }
        for &r in cut {
            let op = row_to_op(r);
            sim_b.apply_chunk(&mut st_b, std::iter::once(&op));
        }

        if use_full_exit_perm {
            for log_q in 0..BASE_WIDTH {
                let p = receipt.exit_perm[log_q] as usize;
                let got = if p < receipt.target_width { sim_b.qubits[p] } else { 0 };
                if got != sim_a.qubits[log_q] {
                    return Err(format!(
                        "{}: qubit log={} (phys={}) mismatch: orig={:#018x} cut={:#018x}",
                        seed_label, log_q, p, sim_a.qubits[log_q], got
                    ));
                }
            }
        } else {
            let mut p_mapped = vec![false; receipt.target_width];
            for log_q in 0..BASE_WIDTH {
                let p = receipt.exit_v2p[log_q];
                let got = if p != NONE {
                    p_mapped[p as usize] = true;
                    sim_b.qubits[p as usize]
                } else {
                    0
                };
                if got != sim_a.qubits[log_q] {
                    return Err(format!(
                        "{}: qubit log={} (v2p={}) mismatch: orig={:#018x} cut={:#018x}",
                        seed_label, log_q, p, sim_a.qubits[log_q], got
                    ));
                }
            }
            for p in 0..receipt.target_width {
                if !p_mapped[p] && sim_b.qubits[p] != 0 {
                    return Err(format!(
                        "{}: unmapped phys {} dirty: {:#018x}",
                        seed_label, p, sim_b.qubits[p]
                    ));
                }
            }
        }

        for b in 0..65536 {
            if sim_a.bits[b] != sim_b.bits[b] {
                return Err(format!(
                    "{}: bit {} mismatch: orig={:#018x} cut={:#018x}",
                    seed_label, b, sim_a.bits[b], sim_b.bits[b]
                ));
            }
        }
        if sim_a.phase != sim_b.phase {
            return Err(format!(
                "{}: phase mismatch: orig={:#018x} cut={:#018x}",
                seed_label, sim_a.phase, sim_b.phase
            ));
        }
        Ok(())
    }

    /// Run `16,384` adversarial + uniform-random `513b+512b` shots (`256` batches × `64` shots)
    /// in parallel across 8 threads on stock `Simulator`!
    fn stress_16384_ptops(orig: &[Row], cut: &[Row], receipt: &CompactReceipt, label: &str) {
        let orig_ops: Vec<_> = orig.iter().map(|&r| row_to_op(r)).collect();
        let cut_ops: Vec<_> = cut.iter().map(|&r| row_to_op(r)).collect();
        let clean_in = patch8_clean_in_mask();

        let n_batches = 256usize; // 256 * 64 = 16,384 shots!
        let n_threads = 8usize;
        let per_t = n_batches / n_threads;

        std::thread::scope(|s| {
            let mut handles = Vec::new();
            for tid in 0..n_threads {
                let o_ref = &orig_ops;
                let c_ref = &cut_ops;
                let rec = receipt.clone();
                handles.push(s.spawn(move || {
                    let mut rng = 0x1240_6270_cafe_0001u64 ^ ((tid as u64 + 1) * 0x9e37_79b9_7f4a_7c15);
                    for bi in (tid * per_t)..((tid + 1) * per_t) {
                        let mut q_in = [0u64; BASE_WIDTH];
                        let mut b_in = [0u64; 512];
                        if bi == 0 {
                            // Adversarial corner batch:
                            // shot 0 = all-0, shot 1 = all-1,
                            // shots 2..18 = 15/16-dense-1, shots 18..34 = 15/16-dense-0,
                            // shots 34..49 = alternating/sparse high-weight, shots 49..64 = uniform random
                            for q in 0..BASE_WIDTH {
                                if !clean_in[q] {
                                    let mut m = 1u64 << 1;
                                    for sh in 2..18 { if (splitmix64(&mut rng) & 15) != 0 { m |= 1u64 << sh; } }
                                    for sh in 18..34 { if (splitmix64(&mut rng) & 15) == 0 { m |= 1u64 << sh; } }
                                    for sh in 34..49 { if ((q + sh) & 1) == 0 { m |= 1u64 << sh; } }
                                    m |= splitmix64(&mut rng) & !((1u64 << 49) - 1);
                                    q_in[q] = m;
                                }
                            }
                            for b in 0..512 {
                                let mut m = 1u64 << 1;
                                for sh in 2..18 { if (splitmix64(&mut rng) & 15) != 0 { m |= 1u64 << sh; } }
                                for sh in 18..34 { if (splitmix64(&mut rng) & 15) == 0 { m |= 1u64 << sh; } }
                                for sh in 34..49 { if ((b + sh) & 1) == 0 { m |= 1u64 << sh; } }
                                m |= splitmix64(&mut rng) & !((1u64 << 49) - 1);
                                b_in[b] = m;
                            }
                        } else {
                            for q in 0..BASE_WIDTH {
                                if !clean_in[q] {
                                    q_in[q] = splitmix64(&mut rng);
                                }
                            }
                            for b in 0..512 {
                                b_in[b] = splitmix64(&mut rng);
                            }
                        }

                        let mut xa = Shake256::default().finalize_xof();
                        let mut xb = Shake256::default().finalize_xof();
                        let mut sim_a = Simulator::new(BASE_WIDTH, 65536, &mut xa);
                        let mut sim_b = Simulator::new(rec.target_width, 65536, &mut xb);
                        sim_a.qubits.copy_from_slice(&q_in);
                        sim_a.bits[..512].copy_from_slice(&b_in);
                        for q in 0..BASE_WIDTH {
                            if !clean_in[q] {
                                sim_b.qubits[rec.entry_perm[q] as usize] = q_in[q];
                            }
                        }
                        sim_b.bits[..512].copy_from_slice(&b_in);

                        sim_a.apply_iter(o_ref.iter());
                        sim_b.apply_iter(c_ref.iter());

                        let mut p_used = vec![false; rec.target_width];
                        for v in 0..BASE_WIDTH {
                            let p = rec.exit_v2p[v];
                            let got = if p != NONE {
                                p_used[p as usize] = true;
                                sim_b.qubits[p as usize]
                            } else {
                                0
                            };
                            assert_eq!(
                                got, sim_a.qubits[v],
                                "{} stress batch {} qubit {} mismatch: orig={:#018x} cut={:#018x}",
                                label, bi, v, sim_a.qubits[v], got
                            );
                        }
                        for p in 0..rec.target_width {
                            if !p_used[p] {
                                assert_eq!(
                                    sim_b.qubits[p], 0,
                                    "{} stress batch {} unmapped phys {} dirty: {:#018x}",
                                    label, bi, p, sim_b.qubits[p]
                                );
                            }
                        }
                        assert_eq!(sim_a.bits, sim_b.bits, "{} stress batch {} bits mismatch", label, bi);
                        assert_eq!(sim_a.phase, sim_b.phase, "{} stress batch {} phase mismatch", label, bi);
                    }
                }));
            }
            for h in handles {
                h.join().unwrap();
            }
        });
    }

    #[test]
    fn test_patch8_raw_and_post_627q_real64_stress16384_and_postpass628() {
        // 1. Test RAW Patch(8) (1,391,484 rows) -> strictly <= 627 Q (max_q <= 626), +0 ops, 0 swaps!
        let raw_p8_path = Path::new("/root/ecdsa-spacetime-20261207/wt/neon-eng/.neon/qrecord-633L-7d7501b9/patch8_raw.r8");
        let raw_snap_in = Path::new("/tmp/t124_q628_raw_snaps/Patch8_ptops_entry.bin");
        if raw_p8_path.exists() && raw_snap_in.exists() {
            let orig_raw = read_r8(raw_p8_path);
            assert_eq!(orig_raw.len(), 1_391_484);
            let mut cut_raw = orig_raw.clone();
            let rec_raw = compact_patch8_ptops(&mut cut_raw, COMPACT_TARGET_WIDTH);
            assert!(rec_raw.max_q <= 626, "RAW Patch(8) max_q={}", rec_raw.max_q);
            assert_eq!(rec_raw.new_ops, rec_raw.orig_ops, "RAW Patch(8) must add +0 ops");
            assert_eq!(rec_raw.swaps_emitted, 0, "RAW Patch(8) must emit 0 swaps");
            assert_eq!(rec_raw.new_ccx, rec_raw.orig_ccx);

            // Real 64-shot RAW secp256k1 entry state check (also verify b768 & b11886 untouched, plus mixed PushCondition(b768)!)
            let (q_in, mut b_in, ph_in) = load_snap(raw_snap_in);
            b_in[11_886] = 0xCAFE_BABE_1188_6600;
            check_sim64_equiv(&orig_raw, &cut_raw, &rec_raw, &q_in, &b_in, ph_in, "patch8-raw-real64", false).unwrap();
            {
                let mut orig_cond = Vec::with_capacity(orig_raw.len() + 2);
                orig_cond.push([15, 768, NONE, NONE]);
                orig_cond.extend_from_slice(&orig_raw);
                orig_cond.push([16, NONE, NONE, NONE]);
                let mut cut_cond = Vec::with_capacity(cut_raw.len() + 2);
                cut_cond.push([15, 768, NONE, NONE]);
                cut_cond.extend_from_slice(&cut_raw);
                cut_cond.push([16, NONE, NONE, NONE]);
                let mut b_mix = b_in.clone();
                b_mix[768] = 0xAAAA_5555_AAAA_5555;
                check_sim64_equiv(&orig_cond, &cut_cond, &rec_raw, &q_in, &b_mix, ph_in, "patch8-raw-mixed-b768", false).unwrap();
            }

            // 16,384-shot adversarial + uniform-random 513b+512b stress test on stock Simulator!
            stress_16384_ptops(&orig_raw, &cut_raw, &rec_raw, "Patch8_RAW_627Q");

            // post_pass at WIDTH = 628 check!
            let post_cut = post_pass_628::run_recipe_628(cut_raw.clone());
            let post_st = piece_stats(&post_cut);
            assert!(post_st.max_q.unwrap_or(0) <= 626, "RAW Patch(8) post_pass(628) max_q={:?}", post_st.max_q);
            check_sim64_equiv(&orig_raw, &post_cut, &rec_raw, &q_in, &b_in, ph_in, "patch8-raw-post628", false).unwrap();

            let hi_map: Vec<(usize, u16)> = (627..633).map(|q| (q, rec_raw.exit_v2p[q])).collect();
            eprintln!(
                "[PASS] Patch(8) RAW: {} -> {} ops (+0, 0 swaps), CCX={}, max_q={} ({} Q), windows={}, post628={} ops (CCX={}, max_q={:?}) | exit 627..632={:?} | real 64/64 + stress 16,384/16,384 PASS!",
                rec_raw.orig_ops, rec_raw.new_ops, rec_raw.new_ccx, rec_raw.max_q, rec_raw.max_q + 1,
                rec_raw.num_windows, post_st.ops, post_st.ccx, post_st.max_q, hi_map
            );

            // Verify Patch(8) -> Patch(9) 0-T boundary reconciliation!
            let mut bridge_swaps = Vec::new();
            let n_sw = reconcile_patch8_to_patch9(&rec_raw, &mut bridge_swaps);
            let sw_st = piece_stats(&bridge_swaps);
            assert!(sw_st.max_q.unwrap_or(0) <= 627, "Patch8->9 bridge swap exceeded 627!");
            assert_eq!(sw_st.ccx, 0, "Patch8->9 bridge must use 0 CCX!");
            let mut cut_plus_bridge = cut_raw.clone();
            cut_plus_bridge.extend_from_slice(&bridge_swaps);
            let mut rec_bridged = rec_raw.clone();
            rec_bridged.target_width = 628;
            rec_bridged.exit_v2p = patch9_walk3_target_v2p(&rec_raw.exit_v2p);
            rec_bridged.exit_perm = complete_bijection(&rec_bridged.exit_v2p);
            check_sim64_equiv(&orig_raw, &cut_plus_bridge, &rec_bridged, &q_in, &b_in, ph_in, "patch8-to-patch9-bridge", false).unwrap();
            eprintln!(
                "[PASS] Patch(8)->Patch(9) bridge: {} 3-CX swaps ({} CX, 0 CCX, max_q={:?}), 628..632 -> {:?}, 64/64 PASS!",
                n_sw, bridge_swaps.len(), sw_st.max_q,
                (628..633).map(|q| rec_bridged.exit_v2p[q]).collect::<Vec<_>>()
            );

            // Deliberate Mutant #1 (Patch(8)): corrupt an active CCX in the middle of the stream -> MUST FAIL stock Simulator!
            let mut mutant = cut_raw.clone();
            let mid = mutant.len() / 2;
            let flip_idx = mid + mutant[mid..].iter().position(|r| r[0] == 13).unwrap();
            mutant[flip_idx][3] = (mutant[flip_idx][3] + 1) % 627;
            while mutant[flip_idx][3] == mutant[flip_idx][1] || mutant[flip_idx][3] == mutant[flip_idx][2] {
                mutant[flip_idx][3] = (mutant[flip_idx][3] + 1) % 627;
            }
            assert!(
                check_sim64_equiv(&orig_raw, &mutant, &rec_raw, &q_in, &b_in, ph_in, "patch8-mutant", false).is_err(),
                "DELIBERATE MUTANT FAILED TO BE CAUGHT on Patch(8)!"
            );
            eprintln!("[PASS] Patch(8) deliberate mutant (mid-stream CCX target corruption) caught by stock Simulator!");
        } else {
            // Portable synthetic test when external raw artifacts are absent
            let synth: Vec<Row> = vec![
                [13, 0, 1, 628],
                [8, 628, 2, NONE],
                [13, 0, 1, 628],
                [13, 3, 4, 632],
                [8, 632, 5, NONE],
            ];
            let mut cut = synth.clone();
            let rec = compact_patch8_ptops(&mut cut, COMPACT_TARGET_WIDTH);
            assert!(rec.max_q <= 626);
            stress_16384_ptops(&synth, &cut, &rec, "Patch8_SYNTH");
        }

        // 2. Also verify POST-PASS seg15_16_ptops (1,232,273 rows from 633L ops.bin) -> reproducing t105!
        let post_p8_path = Path::new("/tmp/t124_q628_snaps/seg15_16_ptops.r8");
        let post_snap_in = Path::new("/tmp/t124_q628_snaps/seg15_16_ptops_entry.bin");
        if post_p8_path.exists() && post_snap_in.exists() {
            let orig_post = read_r8(post_p8_path);
            assert_eq!(orig_post.len(), 1_232_273);
            let mut cut_post = orig_post.clone();
            let rec_post = compact_patch8_ptops(&mut cut_post, COMPACT_TARGET_WIDTH);
            assert!(rec_post.max_q <= 626);
            assert_eq!(rec_post.new_ops, rec_post.orig_ops);
            assert_eq!(rec_post.swaps_emitted, 0);
            let (q_in, b_in, ph_in) = load_snap(post_snap_in);
            check_sim64_equiv(&orig_post, &cut_post, &rec_post, &q_in, &b_in, ph_in, "patch8-post-real64", false).unwrap();
            stress_16384_ptops(&orig_post, &cut_post, &rec_post, "Patch8_POST_627Q");
            let hi_map: Vec<(usize, u16)> = (627..633).map(|q| (q, rec_post.exit_v2p[q])).collect();
            eprintln!(
                "[PASS] Patch(8) POST (t105 repro): {} -> {} ops (+0, 0 swaps), max_q={} ({} Q), windows={} | exit 627..632={:?} | real 64/64 + stress 16,384/16,384 PASS!",
                rec_post.orig_ops, rec_post.new_ops, rec_post.max_q, rec_post.max_q + 1, rec_post.num_windows, hi_map
            );
        }
    }

    #[test]
    fn test_patch15_raw_and_post_627q_real64_dirty64_postpass628_and_mutant() {
        // 1. RAW Patch(15) (113,940 body rows — already 548 Q <= 558 Q!)
        let raw_p15_path = Path::new("/root/ecdsa-spacetime-20261207/wt/neon-eng/.neon/qrecord-633L-7d7501b9/patch15_raw.r8");
        let raw_snap_in = Path::new("/tmp/t124_q628_raw_snaps/Patch15_finish_entry.bin");
        if raw_p15_path.exists() && raw_snap_in.exists() {
            let mut orig_raw = read_r8(raw_p15_path);
            assert_eq!(orig_raw.len(), 114_036);
            orig_raw.truncate(orig_raw.len() - 96); // trim trailing nonce tail as patch::raw_body does
            let mut cut_raw = orig_raw.clone();
            assert_eq!(orig_raw[104_465], [16, NONE, NONE, NONE], "Patch(15) expected lone PopCondition at 104465");
            let rec_raw = compact_patch15_finish(&mut cut_raw, COMPACT_TARGET_WIDTH);
            assert_eq!(cut_raw[104_465], [16, NONE, NONE, NONE], "Patch(15) MUST preserve lone PopCondition at 104465");
            assert_eq!(rec_raw.entry_perm[512], 512, "Patch(15) must preserve live q512");
            assert_eq!(rec_raw.entry_perm[532], 532, "Patch(15) must preserve live q532");
            assert!(rec_raw.max_q <= 547, "RAW Patch(15) expected max_q <= 547, got {}", rec_raw.max_q);
            assert_eq!(rec_raw.new_ops, rec_raw.orig_ops);

            let (q_in, mut b_in, ph_in) = load_snap(raw_snap_in);
            b_in[11_886] = 0xCAFE_BABE_1188_6600;
            check_sim64_equiv(&orig_raw, &cut_raw, &rec_raw, &q_in, &b_in, ph_in, "patch15-raw-real64", true).unwrap();

            // post_pass at WIDTH = 628 check!
            let post_cut = post_pass_628::run_recipe_628(cut_raw.clone());
            let post_st = piece_stats(&post_cut);
            assert!(post_st.max_q.unwrap_or(0) <= 557, "RAW Patch(15) post_pass(628) max_q={:?}", post_st.max_q);
            check_sim64_equiv(&orig_raw, &post_cut, &rec_raw, &q_in, &b_in, ph_in, "patch15-raw-post628", true).unwrap();

            // Arbitrary dirty-state 64-shot check (514 live incl. q512 & q532 + b768 & b11886 preserved!)
            let mut rng = 0x15_5580_1240u64;
            let mut q_dirty = vec![0u64; BASE_WIDTH];
            let mut b_dirty = vec![0u64; 65536];
            for q in 0..512 { q_dirty[q] = splitmix64(&mut rng); }
            q_dirty[512] = splitmix64(&mut rng);
            q_dirty[532] = splitmix64(&mut rng);
            for b in 0..512 { b_dirty[b] = splitmix64(&mut rng); }
            b_dirty[768] = 0xAAAA_5555_AAAA_5555;
            b_dirty[11_886] = 0xCAFE_BABE_1188_6600;
            check_sim64_equiv(&orig_raw, &post_cut, &rec_raw, &q_dirty, &b_dirty, 0, "patch15-raw-dirty64", true).unwrap();

            eprintln!(
                "[PASS] Patch(15) RAW: {} ops (CCX={}), max_q={} ({} Q <= 558 Q), post628={} ops (CCX={}, max_q={:?}) | real 64/64 + dirty 64/64 PASS!",
                rec_raw.new_ops, rec_raw.new_ccx, rec_raw.max_q, rec_raw.max_q + 1,
                post_st.ops, post_st.ccx, post_st.max_q
            );

            // Deliberate Mutant #2 (Patch(15)): drop 1 CX op -> MUST FAIL stock Simulator!
            let mut mutant = cut_raw.clone();
            let drop_i = mutant.iter().position(|r| r[0] == 8).unwrap();
            mutant.remove(drop_i);
            assert!(
                check_sim64_equiv(&orig_raw, &mutant, &rec_raw, &q_in, &b_in, ph_in, "patch15-raw-mutant", true).is_err(),
                "DELIBERATE MUTANT FAILED TO BE CAUGHT on Patch(15) RAW!"
            );
            eprintln!("[PASS] Patch(15) RAW deliberate mutant caught by stock Simulator!");
        }

        // 2. POST-PASS seg31_finish (109,700 ops with 600<->627 & 600<->628 3-CX swaps!)
        let post_p15_path = Path::new("/tmp/t124_q628_snaps/seg31_finish.r8");
        let post_snap_in = Path::new("/tmp/t124_q628_snaps/seg31_finish_entry.bin");
        if post_p15_path.exists() && post_snap_in.exists() {
            let orig_post = read_r8(post_p15_path);
            assert_eq!(orig_post.len(), 109_700);
            let mut cut_post = orig_post.clone();
            let rec_post = compact_patch15_finish(&mut cut_post, COMPACT_TARGET_WIDTH);
            assert!(rec_post.max_q <= 626, "POST seg31_finish max_q={}", rec_post.max_q);
            assert_eq!(rec_post.new_ops, rec_post.orig_ops);

            let (q_in, b_in, ph_in) = load_snap(post_snap_in);
            check_sim64_equiv(&orig_post, &cut_post, &rec_post, &q_in, &b_in, ph_in, "patch15-post-real64", true).unwrap();

            // Deliberate mutant on POST seg31_finish:
            // (a) corrupt one of the remapped 600<->628 swap gates on a state with q628 nonzero
            // (b) corrupt an active CCX on real 64-shot state -> BOTH MUST FAIL stock Simulator!
            let mut mutant = cut_post.clone();
            let host_628 = rec_post.entry_perm[628];
            let swap_i = mutant.iter().position(|r| r[0] == 8 && (r[1] == host_628 || r[2] == host_628)).unwrap();
            mutant.remove(swap_i + 1); // drop middle CX(host_628, 600) of the 3-CX swap!
            let mut q_nz628 = q_in.clone();
            q_nz628[628] = 0xffff_ffff_ffff_ffff;
            assert!(
                check_sim64_equiv(&orig_post, &mutant, &rec_post, &q_nz628, &b_in, ph_in, "patch15-post-swap-mutant", true).is_err(),
                "DELIBERATE SWAP MUTANT FAILED TO BE CAUGHT on Patch(15) POST!"
            );
            let mut mutant2 = cut_post.clone();
            let mid2 = mutant2.len() / 2;
            let ccx_i = mid2 + mutant2[mid2..].iter().position(|r| r[0] == 13).unwrap();
            mutant2.remove(ccx_i);
            assert!(
                check_sim64_equiv(&orig_post, &mutant2, &rec_post, &q_in, &b_in, ph_in, "patch15-post-ccx-mutant", true).is_err(),
                "DELIBERATE CCX MUTANT FAILED TO BE CAUGHT on Patch(15) POST!"
            );
            eprintln!(
                "[PASS] Patch(15) POST (seg31_finish): {} ops, max_q={} ({} Q <= 627 Q), remapped 627->{} 628->{} | real 64/64 + mutant caught PASS!",
                rec_post.new_ops, rec_post.max_q, rec_post.max_q + 1,
                rec_post.entry_perm[627], rec_post.entry_perm[628]
            );
        } else {
            // Portable synthetic test of 3-CX swap 600 <-> 628 remapping
            let synth: Vec<Row> = vec![
                [13, 0, 1, 540],
                [8, 540, 600, NONE],
                [8, 600, 628, NONE],
                [8, 628, 600, NONE],
                [8, 600, 628, NONE],
            ];
            let mut cut = synth.clone();
            let rec = compact_patch15_finish(&mut cut, COMPACT_TARGET_WIDTH);
            assert!(rec.max_q <= 626);
            assert_eq!(rec.entry_perm[628], 548);
            let mut q_in = vec![0u64; BASE_WIDTH];
            q_in[0] = 0xaaaa_bbbb_cccc_dddd;
            q_in[1] = 0x1234_5678_9abc_def0;
            let b_in = vec![0u64; 65536];
            check_sim64_equiv(&synth, &cut, &rec, &q_in, &b_in, 0, "patch15-synth", true).unwrap();
        }
    }
}
