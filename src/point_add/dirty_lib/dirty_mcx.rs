//! Certified 0-clean-ancilla, dirty-borrowed-ancilla Multi-Controlled NOT (`MCX`)
//! and Multi-Controlled Z (`MCZ`) for `k = 0..=48+` controls and `m = 1..=k-2` dirty wires.
//!
//! Guarantees (certified by 4,096-shot arbitrary-dirty-state tests + dirty-bit flip invariance + negative controls):
//! - `clean_anc = 0` (ZERO clean `|0>` qubits needed).
//! - Arbitrary dirty initial state restored bit-exact on every borrowed wire.
//! - Exact phase (`0` phase leak for `MCX`; exact `(-1)^{\prod c_i}` for `MCZ`).
//! - Zero qubit aliasing, `max_q` strictly bounded by input + borrowed wires.
//!
//! Complexity (CCX / CCZ):
//! - `mcx_dirty`:
//!   - `k = 0, 1, 2`: `0, 0, 1` CCX (`0` dirty)
//!   - `k = 3`, `m >= 1`: `4` CCX (`1` dirty)
//!   - `k >= 4`, `m >= k - 2`: `4k - 8` CCX (`k - 2` dirty, Barenco Lemma 7.2 linear toggle ladder)
//!   - `k >= 4`, `2 <= m < k - 2` and `k <= 3m + 2`: `8k - 4m - 18` CCX (`m` dirty, hybrid tail-collapsed ladder)
//!   - `k >= 4`, `m >= 1` (even a SINGLE dirty wire for `k = 48`!): `8k - 24` CCX (`k = 4`: `10` CCX; `k >= 5`: `8k - 24` CCX, Barenco Lemma 7.3 balanced 2-half split borrowing opposite controls!)
//! - `mcz_dirty` (with `CCZ` apex):
//!   - `k = 1, 2, 3`: `Z`, `CZ`, `CCZ` (`0` dirty)
//!   - `k >= 4`, `m >= k - 3`: `4k - 14` CCX + `2` CCZ (`k - 3` dirty)
//!   - `k >= 4`, `m >= 1`: `2 * mcx_dirty(k - 2)` + `2` CCZ (`1` dirty)
//! - `mcz_dirty_pure_z` (zero `CCZ`, only `{CCX, Z, CZ}`):
//!   - `k >= 3`, `m >= 1`: `Z(d)` sandwich around `mcx_dirty(ctrls, d)` (`0` CCZ!)

use crate::point_add::dirty_lib::{disjoint_pool, DirtyBuilder};

/// Linear Barenco Lemma 7.2 dirty-ancilla MCX requiring `dirty.len() >= ctrls.len() - 2`.
/// Emits exactly `4k - 8` CCX (`k >= 3`), `0` X, `0` CX, `0` clean wires.
pub fn mcx_dirty_linear(b: &mut DirtyBuilder, ctrls: &[u16], tgt: u16, dirty: &[u16]) {
    match ctrls.len() {
        0 => b.x(tgt),
        1 => b.cx(ctrls[0], tgt),
        2 => b.ccx(ctrls[0], ctrls[1], tgt),
        k => {
            let need = k - 2;
            assert!(
                dirty.len() >= need,
                "mcx_dirty_linear: need {} dirty wires for k={}, got {}",
                need, k, dirty.len()
            );
            let d = &dirty[..need];
            for _s in 0..2 {
                b.ccx(ctrls[k - 1], d[need - 1], tgt);
                for i in (1..need).rev() {
                    b.ccx(ctrls[i + 1], d[i - 1], d[i]);
                }
                b.ccx(ctrls[0], ctrls[1], d[0]);
                for i in 1..need {
                    b.ccx(ctrls[i + 1], d[i - 1], d[i]);
                }
            }
        }
    }
}

/// Optimal general dirty-ancilla MCX for ANY `k >= 0` controls and ANY `m >= 1` dirty wires
/// (even `m = 1` for `k = 48`!). Automatically picks the minimum-CCX exact schedule:
/// - `m >= k - 2`: `4k - 8` CCX (`mcx_dirty_linear`)
/// - `2 <= m < k - 2` and `k <= 3m + 2` and `8k - 4m - 18 < 8k - 24`: hybrid tail-collapsed ladder (`8k - 4m - 18` CCX)
/// - `m >= 1`: Barenco Lemma 7.3 balanced 2-half split (`10` CCX at `k=4`, `8k - 24` CCX at `k >= 5`).
pub fn mcx_dirty(b: &mut DirtyBuilder, ctrls: &[u16], tgt: u16, dirty_pool: &[u16]) {
    let k = ctrls.len();
    match k {
        0 => { b.x(tgt); return; }
        1 => { b.cx(ctrls[0], tgt); return; }
        2 => { b.ccx(ctrls[0], ctrls[1], tgt); return; }
        _ => {}
    }
    let pool = disjoint_pool(dirty_pool, &[ctrls, &[tgt]]);
    let m = pool.len();
    assert!(m >= 1, "mcx_dirty(k={}) requires >= 1 disjoint dirty wire, got 0", k);

    // Regime 1: Full linear Barenco Lemma 7.2 (`4k - 8` CCX)
    if m >= k - 2 {
        mcx_dirty_linear(b, ctrls, tgt, &pool);
        return;
    }

    // Regime 2: Hybrid tail-collapsed ladder when `2 <= m < k - 2`, `k <= 3m + 2`,
    // and strictly cheaper than balanced split (`8k - 4m - 18 < 8k - 24`, i.e., `m >= 2`).
    // Collapses `s = k - m` controls into `d[0]` using `ctrls[s..k] ++ [tgt] ++ d[1..m]` (`2m` wires >= `s - 2`)
    // and cascades the remaining `m` controls through `d[0..m]` -> `tgt`.
    let s = k - m;
    if m >= 2 && s >= 3 && s - 2 <= 2 * m {
        let cost_hybrid = 8 * k - 4 * m - 18;
        let cost_split = if k == 4 { 10 } else { 8 * k - 24 };
        if cost_hybrid < cost_split {
            let d = &pool[..m];
            let mut sub_dirty = Vec::with_capacity(2 * m);
            sub_dirty.extend_from_slice(&ctrls[s..k]);
            sub_dirty.push(tgt);
            sub_dirty.extend_from_slice(&d[1..m]);
            for _pass in 0..2 {
                b.ccx(ctrls[k - 1], d[m - 1], tgt);
                for i in (1..m).rev() {
                    b.ccx(ctrls[s + i - 1], d[i - 1], d[i]);
                }
                mcx_dirty_linear(b, &ctrls[..s], d[0], &sub_dirty);
                for i in 1..m {
                    b.ccx(ctrls[s + i - 1], d[i - 1], d[i]);
                }
            }
            return;
        }
    }

    // Regime 3: Barenco Lemma 7.3 balanced 2-half split using ONLY 1 external dirty wire `d0`!
    // Left half `L = (k + 1) / 2`, right half `R = k - L` (`L >= 2, R >= 2`).
    // - `MCX(ctrls[0..L] -> d0)` borrows `ctrls[L..k] ++ [tgt]` (`R + 1 >= L` dirty wires >= `L - 2`).
    // - `MCX(ctrls[L..k] ++ [d0] -> tgt)` has `R + 1` controls, borrows `ctrls[0..L]` (`L >= R >= (R+1)-2` dirty wires).
    let d0 = pool[0];
    let left_n = (k + 1) / 2;
    let left = &ctrls[..left_n];
    let right = &ctrls[left_n..];

    let mut left_dirty = Vec::with_capacity(right.len() + 1);
    left_dirty.extend_from_slice(right);
    left_dirty.push(tgt);

    let mut right_ctrls = Vec::with_capacity(right.len() + 1);
    right_ctrls.extend_from_slice(right);
    right_ctrls.push(d0);

    for _pass in 0..2 {
        mcx_dirty_linear(b, &right_ctrls, tgt, left);
        mcx_dirty_linear(b, left, d0, &left_dirty);
    }
}

/// Exact 0-clean dirty-ancilla `MCZ(ctrls)` using `CCZ` at the apex (`(-1)^{\prod ctrls}`).
/// - `k = 1`: `Z` (0 CCX/CCZ, 0 dirty)
/// - `k = 2`: `CZ` (0 CCX/CCZ, 0 dirty)
/// - `k = 3`: `CCZ` (1 CCZ, 0 dirty)
/// - `k >= 4`, `m >= k - 3`: `4k - 14` CCX + `2` CCZ (`k - 3` dirty)
/// - `k >= 4`, `m >= 1`: `2 * mcx_dirty(k - 2)` + `2` CCZ (`1` dirty)
pub fn mcz_dirty(b: &mut DirtyBuilder, ctrls: &[u16], dirty_pool: &[u16]) {
    let k = ctrls.len();
    match k {
        0 => return,
        1 => { b.z(ctrls[0]); return; }
        2 => { b.cz(ctrls[0], ctrls[1]); return; }
        3 => { b.ccz(ctrls[0], ctrls[1], ctrls[2]); return; }
        _ => {}
    }
    let pool = disjoint_pool(dirty_pool, &[ctrls]);
    let m = pool.len();
    assert!(m >= 1, "mcz_dirty(k={}) requires >= 1 disjoint dirty wire, got 0", k);

    if m >= k - 3 {
        // Direct fused toggle ladder with CCZ(d[need-1], ctrls[k-2], ctrls[k-1]) at apex:
        // Total = 4k - 14 CCX + 2 CCZ!
        let need = k - 3;
        let d = &pool[..need];
        for _pass in 0..2 {
            b.ccz(d[need - 1], ctrls[k - 2], ctrls[k - 1]);
            for i in (1..need).rev() {
                b.ccx(ctrls[i + 1], d[i - 1], d[i]);
            }
            b.ccx(ctrls[0], ctrls[1], d[0]);
            for i in 1..need {
                b.ccx(ctrls[i + 1], d[i - 1], d[i]);
            }
        }
    } else {
        // Tight dirty pool (`1 <= m < k - 3`): use d0 = pool[0], borrow ctrls[k-2..k] ++ pool[1..] for MCX(k-2 -> d0).
        let d0 = pool[0];
        let mut sub_pool = Vec::with_capacity(m + 1);
        sub_pool.extend_from_slice(&pool[1..]);
        sub_pool.push(ctrls[k - 2]);
        sub_pool.push(ctrls[k - 1]);
        for _pass in 0..2 {
            b.ccz(d0, ctrls[k - 2], ctrls[k - 1]);
            mcx_dirty(b, &ctrls[..k - 2], d0, &sub_pool);
        }
    }
}

/// Exact 0-clean dirty-ancilla `MCZ(ctrls)` using ZERO `CCZ` gates (strictly `{CCX, Z, CZ}`).
/// Uses `Z(d0)` sandwich around `mcx_dirty(ctrls[..k-1] -> d0)` or `CZ(d0, ctrls[k-1])`!
/// - `k = 3`: `2` CCX + `2` CZ (`1` dirty wire, 0 CCZ)
/// - `k >= 4`, `m >= k - 2`: `4k - 10` CCX + `2` CZ (`k - 2` dirty)
/// - `k >= 4`, `m >= 1`: `2 * mcx_dirty(k - 1)` + `2` CZ (`1` dirty)
pub fn mcz_dirty_no_ccz(b: &mut DirtyBuilder, ctrls: &[u16], dirty_pool: &[u16]) {
    let k = ctrls.len();
    match k {
        0 => return,
        1 => { b.z(ctrls[0]); return; }
        2 => { b.cz(ctrls[0], ctrls[1]); return; }
        _ => {}
    }
    let pool = disjoint_pool(dirty_pool, &[ctrls]);
    let m = pool.len();
    assert!(m >= 1, "mcz_dirty_no_ccz(k={}) requires >= 1 disjoint dirty wire", k);

    if m >= k - 2 {
        let need = k - 2;
        let d = &pool[..need];
        for _pass in 0..2 {
            b.cz(d[need - 1], ctrls[k - 1]);
            for i in (1..need).rev() {
                b.ccx(ctrls[i + 1], d[i - 1], d[i]);
            }
            b.ccx(ctrls[0], ctrls[1], d[0]);
            for i in 1..need {
                b.ccx(ctrls[i + 1], d[i - 1], d[i]);
            }
        }
    } else {
        let d0 = pool[0];
        let mut sub_pool = Vec::with_capacity(m);
        sub_pool.extend_from_slice(&pool[1..]);
        sub_pool.push(ctrls[k - 1]);
        for _pass in 0..2 {
            b.cz(d0, ctrls[k - 1]);
            mcx_dirty(b, &ctrls[..k - 1], d0, &sub_pool);
        }
    }
}

/// Zero-test: `tgt ^= all(ctrls) & [word == 0]` with `0` clean wires and `>= 1` dirty wire.
pub fn zero_test_dirty(b: &mut DirtyBuilder, ctrls: &[u16], word: &[u16], tgt: u16, dirty_pool: &[u16]) {
    b.xs(word);
    let mut all = Vec::with_capacity(ctrls.len() + word.len());
    all.extend_from_slice(ctrls);
    all.extend_from_slice(word);
    mcx_dirty(b, &all, tgt, dirty_pool);
    b.xs(word);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::dirty_lib::{BitSim64, Rng64};

    fn verify_mcx_case(k: usize, m: usize, shots_batches: usize) -> (usize, usize, u16) {
        let ctrls: Vec<u16> = (0..k as u16).collect();
        let tgt = k as u16;
        let dirty: Vec<u16> = ((k + 1) as u16..(k + 1 + m) as u16).collect();
        let total_q = k + 1 + m;

        let mut b = DirtyBuilder::new();
        mcx_dirty(&mut b, &ctrls, tgt, &dirty);
        let cnt = b.counts();
        assert!(cnt.max_q < total_q as u16, "max_q overflow");

        let mut rng = Rng64::new(0x1111_0000 ^ ((k as u64) << 16) ^ (m as u64));
        for batch in 0..shots_batches {
            let mut sim = BitSim64::new(total_q);
            // Make sure ~25% of shots hit all-1s even for k=48 so MCX ACTUALLY FIRES!
            let all1_mask = rng.next_u64() & rng.next_u64(); // ~25% ones
            // Also include single-0-control near-miss shots on half the remaining lanes
            let near_miss_mask = (!all1_mask) & (rng.next_u64() & rng.next_u64());
            for (ci, &q) in ctrls.iter().enumerate() {
                let mut v = rng.next_u64() | all1_mask | near_miss_mask;
                // For near-miss lanes, clear exactly one control bit based on shot index
                for lane in 0..64 {
                    if ((near_miss_mask >> lane) & 1) != 0 && (lane % k) == ci {
                        v &= !(1u64 << lane);
                    }
                }
                sim.qubits[q as usize] = v;
            }
            sim.qubits[tgt as usize] = rng.next_u64();
            for &d in &dirty {
                sim.qubits[d as usize] = rng.next_u64();
            }
            // Ensure non-zero dirty state on batch 0
            if batch == 0 {
                for (i, &d) in dirty.iter().enumerate() {
                    sim.qubits[d as usize] |= 1u64 << (i % 64);
                }
            }

            let init = sim.qubits.clone();
            let mut prod = u64::MAX;
            for &q in &ctrls {
                prod &= init[q as usize];
            }
            sim.apply_rows(&b.rows);

            assert_eq!(sim.phase, 0, "MCX(k={k},m={m}) phase leak: {:#x}", sim.phase);
            assert_eq!(
                sim.qubits[tgt as usize],
                init[tgt as usize] ^ prod,
                "MCX(k={k},m={m}) value mismatch"
            );
            for &q in &ctrls {
                assert_eq!(sim.qubits[q as usize], init[q as usize], "ctrl q{q} corrupted");
            }
            for &d in &dirty {
                assert_eq!(sim.qubits[d as usize], init[d as usize], "dirty q{d} NOT restored");
            }

            // Dirty-state flip invariance on batch 0: flip every dirty bit independently and assert identical output
            if batch == 0 {
                for &df in &dirty {
                    let mut sim2 = BitSim64 { qubits: init.clone(), phase: 0 };
                    sim2.qubits[df as usize] ^= u64::MAX;
                    let init2 = sim2.qubits.clone();
                    sim2.apply_rows(&b.rows);
                    assert_eq!(sim2.phase, 0);
                    assert_eq!(sim2.qubits[tgt as usize], init[tgt as usize] ^ prod);
                    assert_eq!(sim2.qubits[df as usize], init2[df as usize]);
                }
            }
        }

        // Negative control 1: drop last uncompute gate -> MUST fail dirty/ctrl restoration or value!
        {
            let mut bad = b.rows.clone();
            bad.pop();
            let mut rng_nc = Rng64::new(0xDEAD_0001 ^ (k as u64) ^ ((m as u64) << 8));
            let mut sim = BitSim64::new(total_q);
            for &q in &ctrls { sim.qubits[q as usize] = u64::MAX; }
            sim.qubits[tgt as usize] = rng_nc.next_u64();
            for &d in &dirty { sim.qubits[d as usize] = rng_nc.next_u64(); }
            let init = sim.qubits.clone();
            sim.apply_rows(&bad);
            let mut caught = sim.qubits[tgt as usize] != (init[tgt as usize] ^ u64::MAX);
            for q in 0..total_q {
                if q as u16 != tgt && sim.qubits[q] != init[q] { caught = true; }
            }
            assert!(caught, "NEG_CTRL(drop-last) NOT caught on MCX(k={k},m={m})!");
        }
        // Negative control 2: inject 1 phase flip Z on dirty[0] -> MUST fail phase check!
        {
            let mut bad = b.rows.clone();
            bad.push([7, dirty[0], crate::point_add::dirty_lib::NONE, crate::point_add::dirty_lib::NONE]);
            let mut sim = BitSim64::new(total_q);
            sim.qubits[dirty[0] as usize] = 0x1;
            sim.apply_rows(&bad);
            assert_ne!(sim.phase, 0, "NEG_CTRL(phase) NOT caught on MCX(k={k},m={m})!");
        }

        (cnt.ops, cnt.ccx, cnt.max_q)
    }

    #[test]
    fn cert_mcx_dirty_4096_all_regimes() {
        // Test full sweep k = 4..=48 across m = 1, 2, (k-2)/2, k-3, k-2 (4,096 shots = 64 batches x 64 shots!)
        let cases: Vec<(usize, usize)> = vec![
            (4, 1), (4, 2),
            (5, 1), (5, 2), (5, 3),
            (6, 1), (6, 2), (6, 3), (6, 4),
            (8, 1), (8, 2), (8, 4), (8, 5), (8, 6),
            (12, 1), (12, 4), (12, 9), (12, 10),
            (16, 1), (16, 6), (16, 13), (16, 14),
            (24, 1), (24, 8), (24, 21), (24, 22),
            (32, 1), (32, 11), (32, 29), (32, 30),
            (40, 1), (40, 14), (40, 38),
            (48, 1), (48, 16), (48, 45), (48, 46),
        ];
        for (k, m) in cases {
            let (ops, ccx, mq) = verify_mcx_case(k, m, 64);
            eprintln!(
                "[M] CERT MCX_DIRTY k={:2} dirty_m={:2} clean=0 | ops={:3} ccx={:3} max_q={:2} | 4096/4096 PASS + dirty-flip PASS + 2x NEG_CTRL CAUGHT",
                k, m, ops, ccx, mq
            );
        }
    }

    #[test]
    fn cert_mcz_dirty_4096_both_variants() {
        for &(k, m) in &[
            (4usize, 1usize), (6, 1), (6, 3), (12, 1), (12, 9),
            (24, 1), (24, 21), (32, 1), (32, 29), (48, 1), (48, 45),
        ] {
            let ctrls: Vec<u16> = (0..k as u16).collect();
            let dirty: Vec<u16> = (k as u16..(k + m) as u16).collect();
            let total_q = k + m;

            for &no_ccz in &[false, true] {
                let mut b = DirtyBuilder::new();
                if no_ccz {
                    mcz_dirty_no_ccz(&mut b, &ctrls, &dirty);
                } else {
                    mcz_dirty(&mut b, &ctrls, &dirty);
                }
                let cnt = b.counts();
                if no_ccz {
                    assert_eq!(cnt.ccz, 0, "mcz_dirty_no_ccz emitted CCZ");
                }

                let mut rng = Rng64::new(0x2222_0000 ^ ((k as u64) << 16) ^ (m as u64) ^ (no_ccz as u64));
                for _batch in 0..64 {
                    let mut sim = BitSim64::new(total_q);
                    let all1 = rng.next_u64() & rng.next_u64();
                    let near = (!all1) & (rng.next_u64() & rng.next_u64());
                    for (ci, &q) in ctrls.iter().enumerate() {
                        let mut v = rng.next_u64() | all1 | near;
                        for lane in 0..64 {
                            if ((near >> lane) & 1) != 0 && (lane % k) == ci {
                                v &= !(1u64 << lane);
                            }
                        }
                        sim.qubits[q as usize] = v;
                    }
                    for &d in &dirty {
                        sim.qubits[d as usize] = rng.next_u64();
                    }
                    let init = sim.qubits.clone();
                    let mut prod = u64::MAX;
                    for &q in &ctrls { prod &= init[q as usize]; }

                    sim.apply_rows(&b.rows);
                    assert_eq!(sim.phase, prod, "MCZ(k={k},m={m},no_ccz={no_ccz}) phase mismatch");
                    for q in 0..total_q {
                        assert_eq!(sim.qubits[q], init[q], "MCZ mutated q{q}");
                    }
                }

                // Negative control: remove first gate -> phase or dirty state must mismatch
                let mut bad = b.rows.clone();
                bad.remove(0);
                let mut sim = BitSim64::new(total_q);
                for &q in &ctrls { sim.qubits[q as usize] = u64::MAX; }
                for &d in &dirty { sim.qubits[d as usize] = 0x5555_AAAA_3333_CCCC; }
                let init = sim.qubits.clone();
                sim.apply_rows(&bad);
                let mut caught = sim.phase != u64::MAX;
                for q in 0..total_q { if sim.qubits[q] != init[q] { caught = true; } }
                assert!(caught, "NEG_CTRL NOT caught on MCZ(k={k},m={m},no_ccz={no_ccz})");

                eprintln!(
                    "[M] CERT {:16} k={:2} dirty_m={:2} clean=0 | ops={:3} ccx={:3} ccz={:2} cz={:2} max_q={:2} | 4096/4096 PASS + NEG_CTRL CAUGHT",
                    if no_ccz { "MCZ_DIRTY_NOCZ3" } else { "MCZ_DIRTY_CCZ" },
                    k, m, cnt.ops, cnt.ccx, cnt.ccz, cnt.cz, cnt.max_q
                );
            }
        }
    }
}
