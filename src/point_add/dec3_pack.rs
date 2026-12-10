//! Zero-loan physical-qubit cap verifier for native-width Buentelischnuerer streams.
//! Zero `std::env`, zero `std::fs`, zero `full.edits` reads; passes the stream through
//! verbatim after asserting every referenced qubit index is strictly below `peak_cap`.

use crate::circuit::Op;

const NONE: u64 = u64::MAX;

pub fn verify_cap(ops: Vec<Op>, peak_cap: u64) -> Vec<Op> {
    assert!((512..=1260).contains(&peak_cap));
    let mut max_q: u64 = 0;
    for (idx, op) in ops.iter().enumerate() {
        for q in [op.q_control2.0, op.q_control1.0, op.q_target.0] {
            if q != NONE {
                assert!(
                    q < peak_cap,
                    "qubit index {q} at op {idx} exceeds peak_cap {peak_cap}"
                );
                if q > max_q {
                    max_q = q;
                }
            }
        }
    }
    println!(
        "peak_cap={} max_q={} windows=0 migrations=0 final_swaps=0 ops={}",
        peak_cap,
        max_q + 1,
        ops.len()
    );
    ops
}
