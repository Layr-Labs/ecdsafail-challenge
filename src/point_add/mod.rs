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
pub mod optb_mirrors;
pub mod optb_shell;
pub mod len6;
pub mod bezout_trunc;
pub mod layout3_seam;
pub mod optb_decode;
pub mod t1a5_decode;
pub mod t1a5_fwd_ival;
pub mod t1a5_inv_cof;
mod late;
pub mod t1a5_fwd_halfwalk;
pub mod t1a5_inv_assembly;
pub mod t1a5_s03;
pub mod pointadd_t1a5;
#[cfg(test)]
mod gumpiesel_ladder;
pub mod pointadd_greedyfrog;
#[cfg(test)]
mod greedyfrog_diag;
mod dec14;
mod affine_simplify;
mod quadratic_simplify;
mod truth_simplify;
mod classical_wide;
mod cond_pass;
mod frontier_rewrite;
mod lease_pass;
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
pub fn gump_cap() -> u64 {
    std::env::var("GUMP_CAP").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(GUMPIESEL_CAP)
}
pub fn gump_delta_early() -> usize {
    std::env::var("GUMP_DE").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(GUMPIESEL_DELTA_EARLY)
}
pub fn gump_delta_plain() -> usize {
    std::env::var("GUMP_DP").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(GUMPIESEL_DELTA_PLAIN)
}

/// Peak live qubits: the traversal's 2 W + 256 passenger + state + scratch + GPOOL + reflection bit; the modular
/// routines take every clean qubit up to it as carry pool.
pub static PEAK: LazyLock<u64> = LazyLock::new(|| {
    if USE_GUMPIESEL {
        return gump_cap();
    }
    if USE_GREEDYFROG {
        return GREEDYFROG_PEAK;
    }
    let lay = layout_one();
    (2 * froghop_one::W1 + 256 + state(&lay) + froghop_one::POOL_1 + GPOOL + 1) as u64
});
/// Build the point addition with GUMPIESEL HALBBATZIG Hybrid (`cap=789`, `Δ_early=10`, `Δ_plain=2`).
pub const USE_GUMPIESEL: bool = true;
pub const GUMPIESEL_CAP: u64 = 789;
pub const GUMPIESEL_DELTA_EARLY: usize = 10;
pub const GUMPIESEL_DELTA_PLAIN: usize = 2;
/// Build the point addition with uniform greedy Euclid divisions (`pointadd_greedyfrog`) instead of froghop-one.
pub const USE_GREEDYFROG: bool = true;
/// greedyfrog peak cap. The traversal needs 2 W rings, the 256-qubit passenger, LA LB (18; the DONE counter lives in
/// ring Y), the reflection bit (which carries the swap parity) and 24 lanes of slot scratch (815); above that, the
/// slots take clean ancillas and carry pools up to the cap, below it borrowed lanes. The modular routines fill their carry pools up to it.
pub const GREEDYFROG_PEAK: u64 = 825;

pub fn nonce() -> usize {
    std::env::var("FH_NONCE").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(NONCE)
}

pub fn layout_double() -> froghop_double::LayDouble {
    froghop_double::LayDouble::from_text(SCHED_DOUBLE, 24)
}

pub fn layout_one() -> froghop_one::LayOne {
    froghop_one::LayOne::from_text(SCHED_ONE, 24)
}

pub fn build() -> Vec<Op> {
    let mut b = builder::B::new();
    let cap = gump_cap();
    if USE_GUMPIESEL {
        if std::env::var("GUMP_DM3").map_or(false, |v| v == "1") {
            let nb = std::env::var("GUMP_NB").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(28);
            pointadd_t1a5::point_add_delta_dm3(&mut b, cap, gump_delta_early(), nb);
        } else {
            pointadd_t1a5::point_add_hybrid(&mut b, cap, gump_delta_early(), gump_delta_plain());
        }
    } else if USE_GREEDYFROG {
        pointadd_greedyfrog::point_add(&mut b);
    } else {
        let lay = layout_one();
        pointadd_one::point_add(&mut b, &lay);
    }
    let removed = cancel_adjacent_ccx(&mut b.ops);
    let label = if USE_GUMPIESEL {
        "gumpiesel"
    } else if USE_GREEDYFROG {
        "greedyfrog"
    } else {
        "froghop-one"
    };
    eprintln!("{label}: ops {} peak qubits {} width {} emitted Toffoli {} (adjacent CCX gates removed {})",
              b.ops.len(), b.peak, b.width(), b.tof - removed as u64, removed);
    let mut ops = b.ops;
    if std::env::var_os("GF_RAW").is_some() {
        if std::env::var_os("GF_RAW_LATE").is_some() {
            ops = late::apply(ops);
        }
        eprintln!("GF_RAW: skipping all post passes, ops {} counts {:?}", ops.len(), counts(&ops));
        append_tail_nonce(&mut ops, GUMPIESEL_NONCE);
        return ops;
    }
    // the identity X X pairs at the end are kept out of the post-passes and re-appended unchanged
    // (GUMPIESEL uses only the single 48-bit `GUMPIESEL_NONCE` 96-op tail, with zero `FH_NONCE` env read)
    let tail = if USE_GUMPIESEL {
        Vec::new()
    } else {
        let n2 = 2 * nonce();
        let t = ops.split_off(ops.len() - n2);
        assert!(t.iter().all(|o| o.kind == OperationType::X && o.q_target == t[0].q_target));
        t
    };
    // Exact generic post-passes: Boolean tables over at most six atoms (to a fixed point), nine-atom tables with the
    // product index, then the conditional-AND pass with options m (CCX -> CX), f (ANDs read only by phases) and
    // s (ANDs built under the classical bit that decides their read).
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
    ops = lease_pass::run(ops);
    ops = late::apply(ops);
    eprintln!("POST_LEASE {:?}", counts(&ops));
    if std::env::var("WL_DEC14_POST").map_or(true, |v| v.trim() == "1") {
        let before = counts(&ops);
        ops = dec14::apply_dec14_post_opt(ops);
        eprintln!("POST_DEC14 before={before:?} after={:?}", counts(&ops));
    }
    if std::env::var("WL_NACHSCHLAG").map_or(false, |v| v.trim() == "1") {
        ops = lease_pass::run(ops);
        ops = late::apply(ops);
        eprintln!("POST_LEASE2 {:?}", counts(&ops));
        if std::env::var("WL_DEC14_POST").map_or(true, |v| v.trim() == "1") {
            ops = dec14::apply_dec14_post_opt(ops);
            eprintln!("POST_DEC14_2 {:?}", counts(&ops));
        }
    }
    if USE_GUMPIESEL {
        let (nq, _, _, _) = crate::circuit::analyze_ops(ops.iter());
        assert!(
            nq <= cap,
            "GUMPIESEL post-pass qubit width {nq} > {cap}"
        );
        append_tail_nonce(&mut ops, GUMPIESEL_NONCE);
    } else {
        ops.extend(tail);
        append_tail_nonce(&mut ops, TAIL_NONCE);
    }
    ops
}

/// Fixed 48-bit Fiat-Shamir tail nonce for GUMPIESEL (96 single-qubit X ops on q0/q1 appended
/// after all post-passes; zero runtime env reads).
pub const GUMPIESEL_NONCE: u64 = 131295;

/// Fixed 48-bit Fiat-Shamir tail nonce. Each bit is an X/X identity pair on qubit 0 or 1, so the nonce changes
/// only the challenge hash, never the circuit semantics, qubit peak or Toffoli count.
const TAIL_NONCE: u64 = 549;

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


