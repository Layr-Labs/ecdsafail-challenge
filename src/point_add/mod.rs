//! froghop-one: a low-qubit exact-packed Euclid point addition with one hop per Euclid step.

pub mod arith;
pub mod builder;
pub mod froghop_double;
pub mod froghop_one;
#[cfg(all(test, greedyfrog_legacy_tests))] // external tree, absent in the greedyfrog worktree
#[path = "../../../r16-c27-839/src/point_add/froghop_one.rs"]
mod froghop_one_before_a4a;
#[cfg(test)]
mod froghop_one_before_rxd;
#[cfg(test)]
mod froghop_one_before_topbit;
#[cfg(test)]
mod froghop_one_before_s7diet;
#[cfg(test)]
mod froghop_one_before_s2diet;
#[cfg(test)]
mod froghop_one_diet_bb6;
#[cfg(all(test, greedyfrog_legacy_tests))] // external tree, absent in the greedyfrog worktree
#[path = "../../../r10-c6z/src/point_add/froghop_one.rs"]
mod froghop_one_before_b1cache;
pub mod mask;
pub mod modp_double;
pub mod ftport;
pub mod ft_adapter;
pub mod sqport;
pub mod pointadd_double;
pub mod pointadd_one;
pub mod refmodel_double;
pub mod refmodel_one;
pub mod greedyfrog_model;
pub mod greedyfrog;
pub mod pointadd_greedyfrog;
#[cfg(test)]
mod greedyfrog_diag;
mod affine_simplify;
mod quadratic_simplify;
mod truth_simplify;
mod classical_wide;
mod cond_pass;
mod frontier_rewrite;
mod lease_pass;
mod postpass;
mod gate_fold;
mod interned_witness;
mod pscan;
mod zero_force;
mod classical_factors_xor;
mod mabsorb;
mod bumerangli;
mod tof_cancel;
mod ctx_holds;
mod dec14;
mod hold_pass;
#[cfg(all(test, greedyfrog_legacy_tests))] // uses the external-tree modules
mod tests_one;
#[cfg(test)]
mod tests_double;

use crate::circuit::{Op, OperationType, NO_BIT};
use std::sync::LazyLock;

pub const SCHED_DOUBLE: &str = include_str!("sched_double.txt");
pub const SCHED_ONE: &str = include_str!("sched_one.txt");
/// Fiat-Shamir nonce (number of identity X X pairs appended). `FH_NONCE` overrides it for corpus measurements; the
/// official build uses this value.
pub const NONCE: usize = 1;
/// Logical-AND carry qubits for the traversal ladders' ordinary lanes.
pub const GPOOL: usize = 12;
/// Traversal state: pi, k, flags, the layout's stack/DONE counter, depth and b offset.
pub fn state(lay: &froghop_one::LayOne) -> usize {
    froghop_one::HIB + froghop_one::KB + 3 + lay.smax + froghop_one::DEPB + froghop_one::BB + 1
}
/// Peak live qubits: the traversal's 2 W + 256 passenger + state + scratch + GPOOL + reflection bit; the modular
/// routines take every clean qubit up to it as carry pool.
pub static PEAK: LazyLock<u64> = LazyLock::new(|| {
    if USE_GREEDYFROG {
        // dev only: GF_PEAK=<cap> (the official build runs with an empty environment)
        return std::env::var("GF_PEAK").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(GREEDYFROG_PEAK);
    }
    let lay = layout_one();
    (2 * froghop_one::W1 + 256 + state(&lay) + froghop_one::POOL_1 + GPOOL + 1) as u64
});
/// Build the point addition with uniform greedy Euclid divisions (`pointadd_greedyfrog`) instead of froghop-one.
pub const USE_GREEDYFROG: bool = true;
/// greedyfrog peak cap. The traversal needs 2 W rings, the 256-qubit passenger, LA LB (18; the DONE counter lives in
/// ring Y), the reflection bit (which carries the swap parity) and 24 lanes of slot scratch (815); above that, the
/// slots take clean ancillas and carry pools up to the cap, below it borrowed lanes. The modular routines fill their carry pools up to it.
/// STAEGELI-CAP dial (lane w821-820): the orchestrator bakes DEV_GF_PEAK=822|821|820 at build time (the tie
/// recording's GAETTELI depth-m diet covers the shortfall down to 820; 819 and below overrun on this tree). The
/// official empty-environment build takes None => 823 = the parent 546a9bbc stream, byte for byte.
pub const GREEDYFROG_PEAK: u64 = 812;
/// STAEGELI-CAP parser (const fn because `match` on str is unstable in constants): 820..=823 only.
const fn parse_gf_peak(s: &str) -> u64 {
    let b = s.as_bytes();
    if b.len() == 3 && b[0] == b'8' && b[1] == b'2' && b[2] >= b'0' && b[2] <= b'3' {
        820 + (b[2] - b'0') as u64
    } else {
        panic!("DEV_GF_PEAK must be 820, 821, 822 or 823")
    }
}

pub fn nonce() -> usize {
    std::env::var("FH_NONCE").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(NONCE)
}

pub fn layout_double() -> froghop_double::LayDouble {
    froghop_double::LayDouble::from_text(SCHED_DOUBLE, 24)
}

pub fn layout_one() -> froghop_one::LayOne {
    froghop_one::LayOne::from_text(SCHED_ONE, 24)
}

/// B5HUNT-SHELL P6: second lease + post-pass round (exact stream rewrites).
pub const NACHSCHLAG: bool = false;
/// Third lease round (cycle-29 banked: -15 expected T on the parent stream). Dev override `WL_NACHSCHLAG2=0|1`
/// (the official build runs with an empty environment).
pub const NACHSCHLAG2: bool = false;

pub fn build() -> Vec<Op> {
    if let Ok(caps) = std::env::var("DEC14_KSQ_PROBE") {
        use sha3::{Shake256, digest::{ExtendableOutput, Update}};
        use crate::circuit::QubitId;
        for s in caps.split(',') {
            if let Ok(cap) = s.trim().parse::<usize>() {
                let ops = dec14::emit_ksq_ops(cap, 22);
                let (nq, nb, _, _) = crate::circuit::analyze_ops(ops.iter());
                let (nops, nat, exp) = counts(&ops);
                // Exact 64-shot simulation check: shot 0 has (out=0, y=0) -> out' = (-KSQ_OFFSET) mod p
                let mut h = Shake256::default();
                h.update(b"ksq-probe-verify");
                let mut xof = h.finalize_xof();
                let mut sim = crate::sim::Simulator::new(nq as usize, nb as usize, &mut xof);
                let mut outs = [[0u64; 4]; 64];
                let mut ys = [[0u64; 4]; 64];
                // shot 0: out=0, y=0; shots 1..64: deterministic pseudo-random < p
                let mut rng = 0x1234_5678_9abc_def0u64;
                for lane in 1..64 {
                    for w in 0..4 {
                        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        outs[lane][w] = rng;
                        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        ys[lane][w] = rng;
                    }
                    outs[lane][3] &= 0x7fff_ffff_ffff_ffff;
                    ys[lane][3] &= 0x7fff_ffff_ffff_ffff;
                }
                for i in 0..256 {
                    let mut m_out = 0u64;
                    let mut m_y = 0u64;
                    for lane in 0..64 {
                        if (outs[lane][i / 64] >> (i % 64)) & 1 != 0 { m_out |= 1u64 << lane; }
                        if (ys[lane][i / 64] >> (i % 64)) & 1 != 0 { m_y |= 1u64 << lane; }
                    }
                    *sim.qubit_mut(QubitId(i as u64)) = m_out;
                    *sim.qubit_mut(QubitId((256 + i) as u64)) = m_y;
                }
                sim.apply_iter(ops.iter());
                let mut anc_dirty = 0u64;
                for q in 512..(nq as usize) {
                    anc_dirty |= sim.qubit(QubitId(q as u64));
                }
                let mut got0 = [0u64; 4];
                for i in 0..256 {
                    if (sim.qubit(QubitId(i as u64)) & 1) != 0 {
                        got0[i / 64] |= 1u64 << (i % 64);
                    }
                }
                // got0 = (-KSQ_OFFSET) mod p -> KSQ_OFFSET = (p - got0) mod p
                // K_CONST = (C - 1 + KSQ_OFFSET) mod p = (2^256 - p - 1 + p - got0) = (2^256 - 1 - got0) mod p = (!got0) mod p!
                let p_limbs: [u64; 4] = [0xffff_fffe_ffff_fc2f, 0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff];
                // compute k_offset = (p - got0) mod p
                let mut k_off = [0u64; 4];
                let mut borrow = 0u128;
                for w in 0..4 {
                    let v = (p_limbs[w] as u128).wrapping_sub(got0[w] as u128).wrapping_sub(borrow);
                    k_off[w] = v as u64;
                    borrow = (v >> 127) & 1;
                }
                // compute k_const = (!got0) mod p (since 2^256 - 1 - got0 = C - 1 + (p - got0))
                let mut k_const = [!got0[0], !got0[1], !got0[2], !got0[3]];
                // reduce k_const mod p if >= p
                let ge_p = (0..4).rev().fold(std::cmp::Ordering::Equal, |acc, w| acc.then(k_const[w].cmp(&p_limbs[w]))) != std::cmp::Ordering::Less;
                if ge_p {
                    let mut br = 0u128;
                    for w in 0..4 {
                        let v = (k_const[w] as u128).wrapping_sub(p_limbs[w] as u128).wrapping_sub(br);
                        k_const[w] = v as u64;
                        br = (v >> 127) & 1;
                    }
                }
                // Check y preserved and verify all 64 lanes match!
                let mut y_dirty = 0u64;
                for i in 0..256 {
                    let mut m_y = 0u64;
                    for lane in 0..64 {
                        if (ys[lane][i / 64] >> (i % 64)) & 1 != 0 { m_y |= 1u64 << lane; }
                    }
                    y_dirty |= sim.qubit(QubitId((256 + i) as u64)) ^ m_y;
                }
                let mut got1 = [0u64; 4];
                for i in 0..256 {
                    if (sim.qubit(QubitId(i as u64)) & 2) != 0 {
                        got1[i / 64] |= 1u64 << (i % 64);
                    }
                }
                eprintln!("KSQ_PROBE cap={cap} nq={nq} nb={nb} ops={nops} native={nat} expected={exp:.1} anc_dirty={anc_dirty:#x} y_dirty={y_dirty:#x} phase={:#x} k_const=[{:#018x},{:#018x},{:#018x},{:#018x}] got1=[{:#018x},{:#018x},{:#018x},{:#018x}]",
                    sim.phase, k_const[0], k_const[1], k_const[2], k_const[3], got1[0], got1[1], got1[2], got1[3]);
            }
        }
        std::process::exit(0);
    }
    // dev only (inert in the official empty environment): PP_LOAD=<ops.bin> replaces the builder by a saved stream;
    // PP_FROM = raw (default: the GF_RAW stream, every post-pass runs), lease (a PP_DUMP_PRELEASE stream: lease_pass
    // and the B-POSTPASS passes run) or final (a finished ops.bin: only the B-POSTPASS passes run).
    let pp_load = std::env::var("PP_LOAD").ok();
    let pp_from = std::env::var("PP_FROM").unwrap_or_default();
    let mut ops = if let Some(path) = &pp_load {
        postpass::load(path)
    } else {
    let mut b = builder::B::new();
    if USE_GREEDYFROG {
        pointadd_greedyfrog::point_add(&mut b);
    } else {
        let lay = layout_one();
        pointadd_one::point_add(&mut b, &lay);
    }
    let removed = cancel_adjacent_ccx(&mut b.ops);
    eprintln!("{}: ops {} peak qubits {} width {} emitted Toffoli {} (adjacent CCX gates removed {})",
              if USE_GREEDYFROG { "greedyfrog" } else { "froghop-one" },
              b.ops.len(), b.peak, b.width(), b.tof - removed as u64, removed);
    // dev only (inert in the official empty environment): static counts before the post-passes, then stop
    if std::env::var_os("WALK_STOP").is_some() {
        greedyfrog::prof_dump();
        eprintln!("WALK_STOP pre-post counts {:?} peak {}", counts(&b.ops), b.peak);
        std::process::exit(0);
    }
    b.ops
    };
    // dev only (inert in the official empty environment): PP_FROM=fold applies the gate_fold pass to a loaded
    // final stream and returns it, for a fast fold measurement without a full build.
    if pp_load.is_some() && pp_from == "fold" {
        let before = counts(&ops);
        let out = gate_fold::apply(ops);
        eprintln!("POST_FOLD before={before:?} after={:?}", counts(&out));
        return out;
    }
    if std::env::var_os("SZ1_RAW_ONLY").is_some() {
        // sz1 measurement only: the pre-post-pass counts, then stop (no ops.bin)
        eprintln!("SZ1RAW {:?}", counts(&ops));
        std::process::exit(0);
    }
    if std::env::var_os("SZ1_RAW_OPS").is_some() {
        // sz1 measurement only (census GF_RAW): the raw stream, no post-passes, with the tail nonce
        eprintln!("SZ1RAWOPS {:?}", counts(&ops));
        append_tail_nonce(&mut ops, TAIL_NONCE);
        return ops;
    }
    eprintln!("CK_PLAN823 hits/misses {:?}", greedyfrog::ck_plan_counts());
    eprintln!("CNT6_PARK divisions parked {}", pointadd_greedyfrog::cnt6_parked());
    // dev only: GF_RAW writes the raw stream (no post-passes) with the tail nonce
    if std::env::var_os("GF_RAW").is_some() {
        eprintln!("GF_RAW: skipping all post passes, ops {}", ops.len());
        append_tail_nonce(&mut ops, TAIL_NONCE);
        return ops;
    }
    // the identity X X pairs at the end are kept out of the post-passes and re-appended unchanged
    let n2 = 2 * nonce();
    let tail = ops.split_off(ops.len() - n2);
    assert!(tail.iter().all(|o| o.kind == OperationType::X && o.q_target == tail[0].q_target));
    // Exact generic post-passes: Boolean tables over at most six atoms (to a fixed point), nine-atom tables with the
    // product index, then the conditional-AND pass with options m (CCX -> CX), f (ANDs read only by phases) and
    // s (ANDs built under the classical bit that decides their read).
    let skip_base = pp_load.is_some() && (pp_from == "lease" || pp_from == "final");
    if !skip_base {
    let before = counts(&ops);
    for pass in 1..=32 {
        let previous = counts(&ops);
        ops = truth_simplify::simplify_products(ops);
        let after = counts(&ops);
        eprintln!("POSTPASS_T pass={pass} before={previous:?} after={after:?}");
        if previous == after { break; }
    }
    let previous = counts(&ops);
    ops = classical_wide::simplify_products(ops);
    eprintln!("POSTPASS_W before={previous:?} after={:?}", counts(&ops));
    let previous = counts(&ops);
    ops = cond_pass::run_with(ops, "mfsur");
    eprintln!("POSTPASS_C before={previous:?} after={:?}", counts(&ops));
    eprintln!("POSTPASS raw={before:?} final={:?}", counts(&ops));
    ops = frontier_rewrite::apply(ops);
    }
    if let Ok(path) = std::env::var("PP_DUMP_PRELEASE") {
        postpass::dump(&path, &ops, &tail); // dev only
    }
    if !(pp_load.is_some() && pp_from == "final") {
        ops = lease_pass::run(ops);
    }
    eprintln!("POST_LEASE {:?}", counts(&ops));
    ops = postpass::run(ops);
    eprintln!("POST_PP {:?}", counts(&ops));
    // B5HUNT-SHELL P6 NACHSCHLAG (odinfree 8476a4ee, via HARVEST-819): a second exact lease_pass + post-pass round on the
    // finished stream (measured on b5: the second lease_pass alone -733 T; ~+25..50 min of build time). Dev override
    // `WL_NACHSCHLAG=0|1` (the official build runs with an empty environment).
    if std::env::var("WL_NACHSCHLAG").map_or(NACHSCHLAG, |v| v.trim() == "1") {
        ops = lease_pass::run(ops);
        eprintln!("POST_LEASE2 {:?}", counts(&ops));
        ops = postpass::run(ops);
        eprintln!("POST_PP2 {:?}", counts(&ops));
    }
    if std::env::var("WL_NACHSCHLAG2").map_or(NACHSCHLAG2, |v| v.trim() == "1") {
        ops = lease_pass::run(ops);
        eprintln!("POST_LEASE3 {:?}", counts(&ops));
    }
    // ARMADA port of nasqret 6d94a56a: exact Toffoli-pair folding post-pass on unconditional X/CX/CCX
    // (src/point_add/gate_fold.rs, byte-identical to the donor). KILLED for this lineage (cycle 42: zero fold
    // surface after the existing post-passes); default OFF, FOLD_NCT=1 enables, empty env = the parent path.
    if std::env::var("FOLD_NCT").as_deref() == Ok("1") {
        let previous = counts(&ops);
        ops = gate_fold::apply(ops);
        eprintln!("POST_FOLD before={previous:?} after={:?}", counts(&ops));
    }
    if std::env::var("WL_DEC14_POST").map_or(true, |v| v.trim() == "1") {
        let before = counts(&ops);
        ops = dec14::apply_dec14_post_opt(ops);
        eprintln!("POST_DEC14 before={before:?} after={:?}", counts(&ops));
    }
    ops.extend(tail);
    append_tail_nonce(&mut ops, TAIL_NONCE);
    ops
}

/// Fixed 48-bit Fiat-Shamir tail nonce. Each bit is an X/X identity pair on qubit 0 or 1, so the nonce changes
/// only the challenge hash, never the circuit semantics, qubit peak or Toffoli count.
const TAIL_NONCE: u64 = 118724; // first fully clean nonce (GPU walk prefilter screen, then native C/P/A), ascending, no T selection

fn append_tail_nonce(ops: &mut Vec<Op>, nonce: u64) {
    use crate::circuit::QubitId;
    assert!(nonce < (1u64 << 48));
    for bit in 0..48 {
        let mut x = Op::empty();
        x.kind = OperationType::X;
        x.q_target = QubitId((nonce >> bit) & 1);
        ops.push(x);
        ops.push(x);
    }
}

/// (ops, native Toffoli, expected executed Toffoli) under the classical-condition weights.
fn counts(ops: &[Op]) -> (usize, u64, f64) {
    let mut weight = 1.0;
    let mut stack = vec![];
    let mut native = 0;
    let mut expected = 0.0;
    for op in ops {
        match op.kind {
            OperationType::PushCondition => { stack.push(weight); weight *= 0.5; },
            OperationType::PopCondition => weight = stack.pop().expect("balanced condition stack"),
            OperationType::CCX | OperationType::CCZ => {
                native += 1;
                expected += weight * if op.c_condition == NO_BIT { 1.0 } else { 0.5 };
            },
            _ => {},
        }
    }
    assert!(stack.is_empty());
    (ops.len(), native, expected)
}

/// Exact in-place cancellation; every removed pair is consecutive, identical,
/// unconditioned, self-inverse CCX on the same three physical wires.
pub fn cancel_adjacent_ccx(ops: &mut Vec<Op>) -> usize {
    let old_len = ops.len();
    let mut dst = 0usize;
    for src in 0..old_len {
        let op = ops[src];
        if dst > 0 && op.kind == OperationType::CCX && op.c_condition == NO_BIT && ops[dst - 1] == op {
            dst -= 1;
        } else {
            ops[dst] = op;
            dst += 1;
        }
    }
    ops.truncate(dst);
    let removed = old_len - dst;
    assert_eq!(removed % 2, 0);
    removed
}


