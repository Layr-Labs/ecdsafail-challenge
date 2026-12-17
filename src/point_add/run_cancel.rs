//! Semantic toggle-run & Hmr+CZ cancellation (`run_cancel`, upgraded `R_v2` pass).
//!
//! Tracks exact symbolic qubit & classical-bit values using our polarity-complete
//! 128-bit XOR-homomorphic `and_hash` (`and_hash(a, b) ^ and_hash(!a, b) == b`).
//!
//! 1. **Equal- and complementary-value toggle cancellation within read-free runs**:
//!    Between any two reads of a qubit `q`, all depth-0 unconditional toggles
//!    (`X`, `CX`, `CCX` targeting `q`) commute as a multiset.
//!    - Two toggles with identical symbolic value `v` cancel completely (-2 T for CCX+CCX,
//!      -1 T for CCX+CX, -2 CX for CX+CX, -2 X for X+X).
//!    - Two toggles with complementary values `v` and `v ^ ONE` collapse to a single `X(q)`
//!      (which itself cancels against any pending `X(q)` in the same run).
//!    - Zero-valued toggles (`v == 0`) are dropped immediately.
//! 2. **Dead compute + `Hmr(q -> m)` + `CZ(c, d | m)` / `Z(c | m)` / `Neg | m` cancellation**:
//!    When a read-free run on `q` ends at depth-0 unconditional `Hmr(q -> m)`, the measurement
//!    phase `(-1)^{m * q}` factorises over every toggle in the run. A subsequent depth-0
//!    `CZ(c, d | m)` whose product equals a toggle `v` in that run cancels BOTH the toggle
//!    and the `CZ` (leaving `Hmr(q -> m)` intact so `m` receives the exact same random bit,
//!    and removing ALL reads of `c, d` so upstream dead compute/uncompute trees unwind!).
//!    Complementary matches (`v ^ ONE`) drop the toggle and replace `CZ` with `Neg | m`.
//!
//! Streams directly over `Chunks` + `Pool` (~1x stream RAM, single pass + bitset filter).

use super::lane_a_post::counts::Lite as Counts;
use super::lane_a_post::{ChunkOut, Chunks, Drain, FxMap as HashMap, Pool};
use crate::circuit::{Op, OperationType, QubitId, NO_BIT, NO_QUBIT};
use std::time::Instant;

const NONE: u32 = u32::MAX;
const ONE: u128 = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c834;

#[inline]
fn mix(mut z: u128) -> u128 {
    z = (z ^ (z >> 67)).wrapping_mul(0xbf58_476d_1ce4_e5b9_94d0_49bb_1331_11eb);
    z = (z ^ (z >> 61)).wrapping_mul(0x94d0_49bb_1331_11eb_bf58_476d_1ce4_e5b9);
    z ^ (z >> 59)
}

#[inline]
fn canon(x: u128) -> (u128, bool) {
    let nx = x ^ ONE;
    if x <= nx {
        (x, false)
    } else {
        (nx, true)
    }
}

#[inline]
fn and_hash(x: u128, y: u128) -> u128 {
    if x == 0 || y == 0 || x ^ y == ONE {
        return 0;
    }
    if x == y || y == ONE {
        return x;
    }
    if x == ONE {
        return y;
    }
    let (xc, xn) = canon(x);
    let (yc, yn) = canon(y);
    let (a, b) = if xc < yc { (xc, yc) } else { (yc, xc) };
    let mut base = mix(
        mix(a ^ 0x5851_f42d_4c95_7f2d_1405_7b7e_f767_814f).wrapping_add(b.rotate_left(17))
            ^ 0x2545_f491_4f6c_dd1d,
    );
    if base == 0 || base == ONE {
        base = 1;
    }
    let mut res = base;
    if xn {
        res ^= yc;
    }
    if yn {
        res ^= xc;
    }
    if xn && yn {
        res ^= ONE;
    }
    res
}

#[inline]
fn mk_x(q: usize) -> Op {
    let mut o = Op::empty();
    o.kind = OperationType::X;
    o.q_target = QubitId(q as u64);
    o
}

#[derive(Clone, Copy)]
struct RunEntry {
    idx: u32,
    neg: bool,
    is_ccx: bool,
    /// Guard in force where the toggle sits: ONE at depth 0, else the and_hash of the enclosing PushCondition
    /// frames. Two toggles with equal EFFECTIVE value cancel under any guards, but rewriting a complementary
    /// pair into one `X(t)` is only exact when both share this guard, since the replacement inherits it.
    k: u128,
}

struct HmrRun {
    map: HashMap<u128, RunEntry>,
    x_idx: u32,
}

pub fn run_chunks(chunks: Chunks, pool: &Pool) -> (Chunks, String) {
    let t0 = Instant::now();
    let n = chunks.n as usize;
    if n < 2 {
        return (chunks, "RUN_CANCEL skipped".to_string());
    }
    // op indices are u32 with u32::MAX as a sentinel (Carbon review 5 C3-5)
    assert!(n < u32::MAX as usize - 1, "run_cancel: stream too long");

    // Prescan for nq, nb, and ALL AppendToRegister input qubits & bits
    let (mut nq, mut nb) = (0usize, 0usize);
    let mut input_q: Vec<usize> = Vec::new();
    let mut input_b: Vec<usize> = Vec::new();
    for op in chunks.iter() {
        for q in [op.q_control2, op.q_control1, op.q_target] {
            if q != NO_QUBIT {
                nq = nq.max(q.0 as usize + 1);
            }
        }
        for b in [op.c_target, op.c_condition] {
            if b != NO_BIT {
                nb = nb.max(b.0 as usize + 1);
            }
        }
        if op.kind == OperationType::AppendToRegister {
            if op.q_target != NO_QUBIT {
                input_q.push(op.q_target.0 as usize);
            }
            if op.c_target != NO_BIT {
                input_b.push(op.c_target.0 as usize);
            }
        }
    }
    if nq == 0 {
        return (chunks, "RUN_CANCEL skipped (empty)".to_string());
    }

    let mut fresh_ctr: u128 = 1;
    let mut fresh = || {
        fresh_ctr += 1;
        let h = mix(fresh_ctr ^ 0x6a09_e667_f3bc_c908_bb67_ae85_84ca_a73b);
        if h == 0 || h == ONE { 2 } else { h }
    };

    let mut val = vec![0u128; nq];
    let mut bits = vec![0u128; nb.max(1)];
    for &q in &input_q {
        if val[q] == 0 {
            val[q] = fresh();
        }
    }
    for &b in &input_b {
        if bits[b] == 0 {
            bits[b] = fresh();
        }
    }

    // Per-op edits: 0 = keep, 1 = delete, 2 = replace with X(q_target), 3 = replace with Neg(c_condition)
    let mut edit = vec![0u8; n];
    let mut run_map: Vec<HashMap<u128, RunEntry>> = (0..nq).map(|_| HashMap::default()).collect();
    let mut run_x: Vec<u32> = vec![NONE; nq];
    let mut hmr_by_bit: Vec<Option<HmrRun>> = (0..nb.max(1)).map(|_| None).collect();
    let mut hmr_dirty: Vec<usize> = Vec::new();

    let mut kbase = ONE;
    let mut kstack: Vec<u128> = Vec::new();
    let mut depth = 0usize;

    let (mut n_zero, mut n_pair_ccx, mut n_pair_mix, mut n_pair_cliff) = (0u64, 0u64, 0u64, 0u64);
    // turbo_v11 (claude-v52-turbo11): guarded toggle runs. A toggle carrying an explicit condition acts on
    // exactly the shots where its condition holds, so its effective toggle value is `and_hash(k, prod)` -- the
    // same value the pass already writes into `val[t]`. Two guarded toggles with equal effective value, with no
    // intervening read of t, therefore cancel exactly, and one whose effective value is 0 is dead. The run key
    // below is that effective value, which reduces to `prod` for a depth-0 unconditional toggle (k == ONE), so
    // guarded and unguarded toggles share one rule and can even cancel against each other.
    let cond_runs = std::env::var("RUN_CANCEL_COND").map(|v| v != "0").unwrap_or(true);
    // turbo_v11: frame-spanning toggle runs. A toggle inside a PushCondition frame is treated as unconditional
    // by this pass, so keying its run by the raw toggled value would let it pair with a toggle under a different
    // guard -- which is why every frame boundary used to wipe every run (this stream has 177k frames, one per
    // ~1.2k ops). Keying instead by the EFFECTIVE value and_hash(k, v) makes such a collision impossible, so a
    // run may safely survive the boundary: reads of the target still end it, exactly as at depth 0.
    let frame_runs = std::env::var("RUN_CANCEL_FRAME").map(|v| v != "0").unwrap_or(true);
    let effv = |k: u128, v: u128| if frame_runs { and_hash(k, v) } else { v };
    let (mut n_zero_cond, mut n_pair_cond) = (0u64, 0u64);
    let (mut n_hmr_cz_ccx, mut n_hmr_cz_cx, mut n_hmr_z, mut n_hmr_neg) = (0u64, 0u64, 0u64, 0u64);

    let clear_q = |q: usize, rm: &mut [HashMap<u128, RunEntry>], rx: &mut [u32]| {
        if !rm[q].is_empty() {
            rm[q].clear();
        }
        rx[q] = NONE;
    };

    let clear_all_runs = |rm: &mut [HashMap<u128, RunEntry>],
                          rx: &mut [u32],
                          hmr: &mut [Option<HmrRun>],
                          dirty: &mut Vec<usize>| {
        for m in rm.iter_mut() {
            if !m.is_empty() {
                m.clear();
            }
        }
        rx.fill(NONE);
        for m in dirty.drain(..) {
            hmr[m] = None;
        }
    };

    for (idx, op) in chunks.iter().enumerate() {
        let i = idx as u32;
        use OperationType::*;
        match op.kind {
            PushCondition => {
                if frame_runs {
                    // `run_x` and `hmr_by_bit` are keyed by position, not by effective value, so they do not
                    // carry across a guard change; `run_map` does.
                    run_x.fill(NONE);
                    for m in hmr_dirty.drain(..) {
                        hmr_by_bit[m] = None;
                    }
                } else {
                    clear_all_runs(&mut run_map, &mut run_x, &mut hmr_by_bit, &mut hmr_dirty);
                }
                depth += 1;
                kstack.push(kbase);
                kbase = and_hash(kbase, bits[op.c_condition.0 as usize]);
                continue;
            }
            PopCondition => {
                if frame_runs {
                    // `run_x` and `hmr_by_bit` are keyed by position, not by effective value, so they do not
                    // carry across a guard change; `run_map` does.
                    run_x.fill(NONE);
                    for m in hmr_dirty.drain(..) {
                        hmr_by_bit[m] = None;
                    }
                } else {
                    clear_all_runs(&mut run_map, &mut run_x, &mut hmr_by_bit, &mut hmr_dirty);
                }
                depth -= 1;
                kbase = kstack.pop().unwrap();
                continue;
            }
            _ => {}
        }

        let has_cc = op.c_condition != NO_BIT;
        let uncond = !has_cc;
        let depth0_uncond = depth == 0 && !has_cc;
        let k = if has_cc {
            and_hash(kbase, bits[op.c_condition.0 as usize])
        } else {
            kbase
        };

        // Invalidate hmr_by_bit on classical bit writes
        match op.kind {
            BitInvert => {
                let b = op.c_target.0 as usize;
                hmr_by_bit[b] = None;
                bits[b] ^= k;
                continue;
            }
            BitStore0 => {
                let b = op.c_target.0 as usize;
                hmr_by_bit[b] = None;
                bits[b] = if k == ONE { 0 } else { and_hash(k ^ ONE, bits[b]) };
                continue;
            }
            BitStore1 => {
                let b = op.c_target.0 as usize;
                hmr_by_bit[b] = None;
                bits[b] = if k == ONE { ONE } else { and_hash(k ^ ONE, bits[b]) ^ k };
                continue;
            }
            _ => {}
        }

        // First: handle reads & depth-0 Hmr phase cancellations BEFORE updating values
        match op.kind {
            X => {
                let t = op.q_target.0 as usize;
                if uncond {
                    if run_x[t] != NONE {
                        edit[run_x[t] as usize] = 1;
                        edit[idx] = 1;
                        run_x[t] = NONE;
                        n_pair_cliff += 1;
                    } else {
                        run_x[t] = i;
                    }
                } else {
                    clear_q(t, &mut run_map, &mut run_x);
                }
                val[t] ^= k;
            }
            CX => {
                let c = op.q_control1.0 as usize;
                let t = op.q_target.0 as usize;
                clear_q(c, &mut run_map, &mut run_x);
                let vc = val[c];
                if uncond {
                    if vc == 0 {
                        edit[idx] = 1;
                        n_zero += 1;
                    } else if vc == ONE {
                        if run_x[t] != NONE {
                            edit[run_x[t] as usize] = 1;
                            edit[idx] = 1;
                            run_x[t] = NONE;
                            n_pair_cliff += 1;
                        } else {
                            edit[idx] = 2; // CX(1 -> t) => X(t)
                            run_x[t] = i;
                        }
                    } else {
                        let (ck, neg) = canon(effv(k, vc));
                        let hit = match run_map[t].remove(&ck) {
                            Some(prev) if prev.neg == neg || prev.k == k => Some(prev),
                            Some(prev) => {
                                run_map[t].insert(ck, prev);
                                None
                            }
                            None => None,
                        };
                        if let Some(prev) = hit {
                            edit[prev.idx as usize] = 1;
                            if prev.neg == neg {
                                edit[idx] = 1;
                            } else if run_x[t] != NONE {
                                edit[run_x[t] as usize] = 1;
                                edit[idx] = 1;
                                run_x[t] = NONE;
                            } else {
                                edit[idx] = 2; // X(t)
                                run_x[t] = i;
                            }
                            if prev.is_ccx {
                                n_pair_mix += 1;
                            } else {
                                n_pair_cliff += 1;
                            }
                        } else {
                            run_map[t].insert(ck, RunEntry { idx: i, neg, is_ccx: false, k });
                        }
                    }
                } else {
                    clear_q(t, &mut run_map, &mut run_x);
                }
                if vc != 0 {
                    val[t] ^= and_hash(k, vc);
                }
            }
            CCX => {
                let a = op.q_control1.0 as usize;
                let b = op.q_control2.0 as usize;
                let t = op.q_target.0 as usize;
                clear_q(a, &mut run_map, &mut run_x);
                clear_q(b, &mut run_map, &mut run_x);
                let prod = and_hash(val[a], val[b]);
                if uncond {
                    if prod == 0 {
                        edit[idx] = 1;
                        n_zero += 1;
                    } else if prod == ONE {
                        if run_x[t] != NONE {
                            edit[run_x[t] as usize] = 1;
                            edit[idx] = 1;
                            run_x[t] = NONE;
                            n_pair_mix += 1;
                        } else {
                            edit[idx] = 2; // CCX(1, 1 -> t) => X(t)
                            run_x[t] = i;
                            n_zero += 1;
                        }
                    } else {
                        let (ck, neg) = canon(effv(k, prod));
                        let hit = match run_map[t].remove(&ck) {
                            Some(prev) if prev.neg == neg || prev.k == k => Some(prev),
                            Some(prev) => {
                                run_map[t].insert(ck, prev);
                                None
                            }
                            None => None,
                        };
                        if let Some(prev) = hit {
                            edit[prev.idx as usize] = 1;
                            if prev.neg == neg {
                                edit[idx] = 1;
                            } else if run_x[t] != NONE {
                                edit[run_x[t] as usize] = 1;
                                edit[idx] = 1;
                                run_x[t] = NONE;
                            } else {
                                edit[idx] = 2; // X(t)
                                run_x[t] = i;
                            }
                            if prev.is_ccx {
                                n_pair_ccx += 1;
                            } else {
                                n_pair_mix += 1;
                            }
                        } else {
                            run_map[t].insert(ck, RunEntry { idx: i, neg, is_ccx: true, k });
                        }
                    }
                } else if cond_runs {
                    // guarded: key the run by the effective toggle value (condition folded in)
                    let eff = and_hash(k, prod);
                    if eff == 0 {
                        edit[idx] = 1;
                        n_zero_cond += 1;
                    } else {
                        let (ck, neg) = canon(eff);
                        match run_map[t].remove(&ck) {
                            // equal effective value: both toggles are dead (same shots, same product)
                            Some(prev) if prev.neg == neg => {
                                edit[prev.idx as usize] = 1;
                                edit[idx] = 1;
                                n_pair_cond += 1;
                            }
                            // complementary: the pair is an unconditional X(t); only safe to re-form when the
                            // surviving op would itself be unconditional, which a guarded op never is.
                            Some(prev) => {
                                run_map[t].insert(ck, prev);
                            }
                            None => {
                                run_map[t].insert(ck, RunEntry { idx: i, neg, is_ccx: true, k });
                            }
                        }
                    }
                } else {
                    clear_q(t, &mut run_map, &mut run_x);
                }
                if prod != 0 {
                    val[t] ^= and_hash(k, prod);
                }
            }
            Hmr => {
                let t = op.q_target.0 as usize;
                let m = op.c_target.0 as usize;
                if uncond {
                    let mut prev_map = std::mem::take(&mut run_map[t]);
                    // The Hmr phase `(-1)^{m*q}` only factorises over toggles that run on the SAME shots as the
                    // measurement, so with frame-spanning runs an Hmr may absorb only entries emitted under its
                    // own guard; a toggle from an enclosing scope must not be offered to the later CZ|m trick.
                    if frame_runs {
                        prev_map.retain(|_, e| e.k == k);
                    }
                    let prev_x = run_x[t];
                    run_x[t] = NONE;
                    if !prev_map.is_empty() || prev_x != NONE {
                        if hmr_by_bit[m].is_none() {
                            hmr_dirty.push(m);
                        }
                        hmr_by_bit[m] = Some(HmrRun { map: prev_map, x_idx: prev_x });
                    } else {
                        hmr_by_bit[m] = None;
                    }
                    if depth0_uncond {
                        val[t] = 0;
                    } else if val[t] != 0 {
                        val[t] = and_hash(k ^ ONE, val[t]);
                    }
                    bits[m] = fresh();
                } else {
                    clear_q(t, &mut run_map, &mut run_x);
                    hmr_by_bit[m] = None;
                    if val[t] != 0 {
                        val[t] = and_hash(k ^ ONE, val[t]);
                    }
                    bits[m] = fresh();
                }
            }
            R => {
                let t = op.q_target.0 as usize;
                clear_q(t, &mut run_map, &mut run_x);
                val[t] = if depth0_uncond || val[t] == 0 { 0 } else { and_hash(k ^ ONE, val[t]) };
            }
            Swap => {
                let a = op.q_control1.0 as usize;
                let b = op.q_target.0 as usize;
                clear_q(a, &mut run_map, &mut run_x);
                clear_q(b, &mut run_map, &mut run_x);
                if val[a] != val[b] {
                    let m = and_hash(k, val[a] ^ val[b]);
                    val[a] ^= m;
                    val[b] ^= m;
                }
            }
            CZ => {
                let c = op.q_control1.0 as usize;
                let d = op.q_target.0 as usize;
                let mut cancelled = false;
                if has_cc {
                    let m = op.c_condition.0 as usize;
                    if let Some(hr) = hmr_by_bit[m].as_mut() {
                        let prod = and_hash(val[c], val[d]);
                        if prod != 0 && prod != ONE {
                            let (ck, cz_neg) = canon(prod);
                            if let Some(prev) = hr.map.remove(&ck) {
                                edit[prev.idx as usize] = 1;
                                if prev.neg == cz_neg {
                                    edit[idx] = 1;
                                } else {
                                    edit[idx] = 3; // Neg if m
                                }
                                if prev.is_ccx {
                                    n_hmr_cz_ccx += 1;
                                } else {
                                    n_hmr_cz_cx += 1;
                                }
                                cancelled = true;
                            }
                        }
                    }
                }
                if !cancelled {
                    clear_q(c, &mut run_map, &mut run_x);
                    clear_q(d, &mut run_map, &mut run_x);
                }
            }
            Z => {
                let c = op.q_target.0 as usize;
                let mut cancelled = false;
                if has_cc {
                    let m = op.c_condition.0 as usize;
                    if let Some(hr) = hmr_by_bit[m].as_mut() {
                        let vc = val[c];
                        if vc != 0 && vc != ONE {
                            let (ck, z_neg) = canon(vc);
                            if let Some(prev) = hr.map.remove(&ck) {
                                edit[prev.idx as usize] = 1;
                                if prev.neg == z_neg {
                                    edit[idx] = 1;
                                } else {
                                    edit[idx] = 3; // Neg if m
                                }
                                if prev.is_ccx {
                                    n_hmr_cz_ccx += 1;
                                } else {
                                    n_hmr_z += 1;
                                }
                                cancelled = true;
                            }
                        }
                    }
                }
                if !cancelled {
                    clear_q(c, &mut run_map, &mut run_x);
                }
            }
            Neg => {
                if has_cc {
                    let m = op.c_condition.0 as usize;
                    if let Some(hr) = hmr_by_bit[m].as_mut() {
                        if hr.x_idx != NONE {
                            edit[hr.x_idx as usize] = 1;
                            edit[idx] = 1;
                            hr.x_idx = NONE;
                            n_hmr_neg += 1;
                        }
                    }
                }
            }
            CCZ => {
                clear_q(op.q_control1.0 as usize, &mut run_map, &mut run_x);
                clear_q(op.q_control2.0 as usize, &mut run_map, &mut run_x);
                clear_q(op.q_target.0 as usize, &mut run_map, &mut run_x);
            }
            _ => {}
        }
    }

    drop(run_map);
    drop(hmr_by_bit);

    let total_edits = n_zero + n_pair_ccx + n_pair_mix + n_pair_cliff + n_hmr_cz_ccx + n_hmr_cz_cx + n_hmr_z + n_hmr_neg
        + n_zero_cond + n_pair_cond;
    if total_edits == 0 {
        return (
            chunks,
            format!("RUN_CANCEL edits=0 wall_s={:.1}", t0.elapsed().as_secs_f64()),
        );
    }

    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut out = ChunkOut::new(pool.clone());
    for (idx, op) in Drain::new(chunks, pool.clone()).enumerate() {
        cin.add(&op);
        match edit[idx] {
            0 => {
                cout.add(&op);
                out.push(op);
            }
            1 => {}
            2 => {
                let x = mk_x(op.q_target.0 as usize);
                cout.add(&x);
                out.push(x);
            }
            3 => {
                let mut neg = Op::empty();
                neg.kind = OperationType::Neg;
                neg.c_condition = op.c_condition;
                cout.add(&neg);
                out.push(neg);
            }
            _ => unreachable!(),
        }
    }
    let out_c = out.finish();
    let line = format!(
        "RUN_CANCEL before=({}, {}, {:.1}) after=({}, {}, {:.1}) ccx_pair={} mix={} hmr_cz_ccx={} hmr_cz_cx={} hmr_z={} hmr_neg={} zero={} cliff={} cond_pair={} cond_zero={} wall_s={:.1}",
        cin.ops,
        cin.native,
        cin.expected(),
        cout.ops,
        cout.native,
        cout.expected(),
        n_pair_ccx,
        n_pair_mix,
        n_hmr_cz_ccx,
        n_hmr_cz_cx,
        n_hmr_z,
        n_hmr_neg,
        n_zero,
        n_pair_cliff,
        n_pair_cond,
        n_zero_cond,
        t0.elapsed().as_secs_f64()
    );
    (out_c, line)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::BitId;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    fn mk_op(kind: OperationType, t: usize, c1: usize, c2: usize) -> Op {
        let mut o = Op::empty();
        o.kind = kind;
        o.q_target = QubitId(t as u64);
        if c1 != usize::MAX {
            o.q_control1 = QubitId(c1 as u64);
        }
        if c2 != usize::MAX {
            o.q_control2 = QubitId(c2 as u64);
        }
        o
    }

    fn sim_64(ops: &[Op], nq: usize, nb: usize) -> (Vec<u64>, u64) {
        let mut h = sha3::Shake256::default();
        h.update(b"run-cancel-unit");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(nq, nb.max(32), &mut xof);
        for k in 0..64usize {
            for q in 0..4.min(nq) {
                if (k >> q) & 1 != 0 {
                    sim.qubits[q] |= 1u64 << k;
                }
            }
        }
        sim.apply_iter(ops.iter());
        (sim.qubits.clone(), sim.phase)
    }

    #[test]
    fn run_cancel_exact_randomized_6q() {
        let nq = 7usize;
        let mut seed = 0xfeed_face_1234_5678u64;
        let mut rng = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            seed
        };
        let mut total_saved = 0i64;
        for trial in 0..100 {
            let mut ops = Vec::new();
            let mut r = Op::empty();
            r.kind = OperationType::Register;
            r.r_target = crate::circuit::RegisterId(0);
            ops.push(r);
            for q in 0..4 {
                let mut a = Op::empty();
                a.kind = OperationType::AppendToRegister;
                a.r_target = crate::circuit::RegisterId(0);
                a.q_target = QubitId(q as u64);
                ops.push(a);
            }
            let mut bctr = 0u64;
            for _ in 0..35 {
                let kind = (rng() >> 32) % 6;
                let a = (rng() as usize) % 4;
                let mut b = (rng() as usize) % 4;
                while b == a { b = (rng() as usize) % 4; }
                let t = 4 + ((rng() as usize) % 3);
                match kind {
                    0 => {
                        // Compute + other write + Hmr + CZ (dead CCX+CZ!)
                        ops.push(mk_op(OperationType::CCX, t, a, b));
                        if (rng() & 1) != 0 {
                            ops.push(mk_op(OperationType::X, t, usize::MAX, usize::MAX));
                        }
                        let m = BitId(bctr % 4);
                        bctr += 1;
                        let mut hm = Op::empty();
                        hm.kind = OperationType::Hmr;
                        hm.q_target = QubitId(t as u64);
                        hm.c_target = m;
                        ops.push(hm);
                        let mut cz = mk_op(OperationType::CZ, b, a, usize::MAX);
                        cz.c_condition = m;
                        ops.push(cz);
                        if (rng() & 2) != 0 {
                            let mut neg = Op::empty();
                            neg.kind = OperationType::Neg;
                            neg.c_condition = m;
                            ops.push(neg);
                        }
                    }
                    1 => {
                        // Equal-value CCX pair with intervening control flip & restore!
                        ops.push(mk_op(OperationType::CCX, t, a, b));
                        ops.push(mk_op(OperationType::X, a, usize::MAX, usize::MAX));
                        ops.push(mk_op(OperationType::X, t, usize::MAX, usize::MAX));
                        ops.push(mk_op(OperationType::X, a, usize::MAX, usize::MAX));
                        ops.push(mk_op(OperationType::CCX, t, a, b));
                    }
                    2 => {
                        // Complementary-value CCX + CX/X + Hmr + CZ
                        ops.push(mk_op(OperationType::CCX, t, a, b));
                        ops.push(mk_op(OperationType::CX, t, a, usize::MAX));
                        let m = BitId(bctr % 4);
                        bctr += 1;
                        let mut hm = Op::empty();
                        hm.kind = OperationType::Hmr;
                        hm.q_target = QubitId(t as u64);
                        hm.c_target = m;
                        ops.push(hm);
                        let mut z = mk_op(OperationType::Z, a, usize::MAX, usize::MAX);
                        z.c_condition = m;
                        ops.push(z);
                        let mut cz = mk_op(OperationType::CZ, b, a, usize::MAX);
                        cz.c_condition = m;
                        ops.push(cz);
                    }
                    3 => ops.push(mk_op(OperationType::X, t, usize::MAX, usize::MAX)),
                    4 => ops.push(mk_op(OperationType::CX, t, a, usize::MAX)),
                    _ => {
                        // Read t onto another wire to test read boundaries!
                        let u = 4 + ((t - 4 + 1) % 3);
                        ops.push(mk_op(OperationType::CX, u, t, usize::MAX));
                    }
                }
            }
            let ref_state = sim_64(&ops, nq, 16);
            let t_before = ops.iter().filter(|o| o.kind == OperationType::CCX).count() as i64;
            let pool: Pool = Default::default();
            let (out_c, _) = run_chunks(Chunks::from_vec(ops), &pool);
            let out = out_c.into_vec(0);
            let t_after = out.iter().filter(|o| o.kind == OperationType::CCX).count() as i64;
            total_saved += t_before - t_after;
            let got = sim_64(&out, nq, 16);
            assert_eq!(got, ref_state, "run_cancel mismatch trial {trial}");
        }
        eprintln!("run_cancel_exact_randomized_6q: 100/100 exact, total_saved_T={total_saved}");
        assert!(total_saved > 0);
    }
}
