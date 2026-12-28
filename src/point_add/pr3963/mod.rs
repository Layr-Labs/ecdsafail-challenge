//! Exact, zero-failure-cost post-optimization passes adapted from public closed PR
//! `Layr-Labs/ecdsafail-challenge#3963` (head `ce74638cf748`, submission `c6f52f6d`).
//!
//! Runs strictly on the emitted op stream while preserving the 96-op trailing `X`
//! tail nonce verbatim: relative `Hmr+CZ_if` uncompute and witness reuse
//! (`fast_sym_opt`), Clifford toggle-run cancellation (`run_cancel`,
//! `fast_peep::clifford_cancel_chunks`), Vorchoechli/nullspace product hold loans
//! (`hold_v2`), and K3a measurement absorption (`mabsorb`).

#![allow(dead_code, unused_imports, unused_variables, unused_mut, unused_assignments)]

mod affine_simplify;
mod quadratic_simplify;
mod truth_simplify;
pub mod lane_a_post;

pub mod fast_peep;
pub mod fast_sym_opt;
pub mod hold_v2;
pub mod mabsorb;
pub mod run_cancel;

use crate::circuit::{Op, OperationType, NO_BIT};
use lane_a_post::{Chunks, Pool};

/// Apply the verified `pr3963` exact pass chain to `ops`, preserving any 96-op
/// unconditional trailing `X` tail nonce verbatim.
pub fn apply_keep_tail(mut ops: Vec<Op>) -> Vec<Op> {
    let n = ops.len();
    let has_tail = n >= 96
        && ops[n - 96..]
            .iter()
            .all(|o| o.kind == OperationType::X && o.c_condition == NO_BIT);
    let tail = if has_tail {
        ops.split_off(n - 96)
    } else {
        Vec::new()
    };

    let stat = |v: &[Op]| {
        v.iter()
            .filter(|o| matches!(o.kind, OperationType::CCX | OperationType::CCZ))
            .count()
    };
    let t_init = stat(&ops);
    let pool: Pool = Default::default();

    let run_step = |cur: Vec<Op>, name: &str| -> Vec<Op> {
        let chunks = Chunks::from_vec(cur);
        let (out_c, msg) = match name {
            "fast_sym_opt" => {
                fast_sym_opt::run_chunks(chunks, &pool, fast_sym_opt::SymOptCfg::default())
            }
            "run_cancel" => run_cancel::run_chunks(chunks, &pool),
            "cliff_cancel" => fast_peep::clifford_cancel_chunks(chunks),
            "onion_peel" => fast_peep::onion_peel_chunks(chunks, &pool),
            "x_peep_fwd" => fast_peep::x_peep_chunks(chunks, &pool, false),
            "x_peep_rev" => fast_peep::x_peep_chunks(chunks, &pool, true),
            "hold_v2" => {
                let mut cfg = hold_v2::HoldV2Cfg::default();
                cfg.tz_thread = false;
                hold_v2::run_chunks(chunks, &pool, cfg)
            }
            "mabsorb" => mabsorb::absorb_chunks(chunks, &pool),
            _ => unreachable!(),
        };
        pool.borrow_mut().clear();
        eprintln!("[pr3963/{name}] {msg}");
        out_c.into_vec(0)
    };

    for step in [
        "fast_sym_opt",
        "run_cancel",
        "cliff_cancel",
        "onion_peel",
        "x_peep_fwd",
        "x_peep_rev",
        "hold_v2",
        "run_cancel",
        "mabsorb",
        "fast_sym_opt",
        "run_cancel",
    ] {
        ops = run_step(ops, step);
    }

    let t_fin = stat(&ops);
    eprintln!(
        "[pr3963] static T {} -> {} ({:+}), ops {} -> {} ({:+})",
        t_init,
        t_fin,
        t_fin as isize - t_init as isize,
        n - tail.len(),
        ops.len(),
        ops.len() as isize - (n - tail.len()) as isize,
    );
    ops.extend_from_slice(&tail);
    ops
}
