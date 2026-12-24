//! `Zwüschestecker` (the in-between plug): bridge from the host reversible IR to the
//! standalone `db1_ir_peep` peephole pass, and back.
//!
//! `db1_ir_peep` is a self-contained drop-in module developed in a separate lane. It
//! declares its own `StreamOp` with the same seven fields as `circuit::Op`, but as a
//! *distinct* nominal type with plain `u8`/`u64` fields instead of the host's
//! `OperationType`/`QubitId`/`BitId`/`RegisterId` newtypes. The two are therefore not
//! layout-compatible by contract even when they happen to agree today, so this bridge
//! converts **field by field in both directions and never transmutes**. The pass module
//! itself is vendored verbatim and must not be edited here.
//!
//! RAM: `optimize_stream` takes a slice, i.e. it is O(records) in the segment handed to
//! it. The finished stream is ~8e8 ops, so it is fed one `Chunks` chunk at a time
//! (`CHUNK` = 4.19M ops) through the same `Chunks + Pool` store the other post-passes
//! use. Peak extra RAM is therefore one chunk of `StreamOp` in and one out
//! (~2 x 4.19M x 56 B ~ 470 MB), not a second copy of the stream.
//!
//! Exactness: the pass is a local peephole over quantum gates. It renames nothing, adds
//! no qubit, and preserves every `R`/`Hmr` in order (so the grader's XOF draw sequence is
//! untouched). Splitting the stream into chunks is sound for the same reason — the pass
//! carries no state across a flush — and costs only the optimizations that would have
//! crossed a chunk seam. On the Q=640 stream the output op count is identical at chunk
//! sizes from 1e5 to 4.19M, so the seam cost at `CHUNK` is nil in practice.
//!
//! Placement: immediately after `turbo_post`, before `compact_bits` and before the
//! canonical nonce tail is appended. It must stay ahead of the tail: the tail is 96 `X`
//! ops on two qubits, which a peephole would happily cancel in pairs and destroy.

use super::db1_ir_peep::{self, PeepStats, StreamOp, NO_ID};
use super::lane_a_post::{Chunks, Pool};
use crate::circuit::{BitId, Op, OperationType, QubitId, RegisterId, NO_BIT, NO_QUBIT, NO_REG};
use std::time::Instant;

/// Run the `db1_ir_peep` peephole after `turbo_post` (`DB1_PEEP=0` disables, for A/B).
pub const DB1_PEEP: bool = true;
/// Peephole window in ops. 256 is the measured knee on this family of streams: 1024 and
/// 4096 return the same CCX delta for several times the wall time.
pub const DB1_PEEP_WINDOW: usize = 256;

pub fn on() -> bool {
    std::env::var("DB1_PEEP").map(|v| v != "0").unwrap_or(DB1_PEEP)
}

fn window() -> usize {
    std::env::var("DB1_PEEP_WINDOW")
        .ok()
        .and_then(|v| v.trim().parse().ok())
        .unwrap_or(DB1_PEEP_WINDOW)
}

#[inline]
fn to_stream(o: &Op) -> StreamOp {
    StreamOp {
        kind: o.kind as u8,
        q_control2: o.q_control2.0,
        q_control1: o.q_control1.0,
        q_target: o.q_target.0,
        c_target: o.c_target.0,
        c_condition: o.c_condition.0,
        r_target: o.r_target.0,
    }
}

#[inline]
fn kind_from_u8(k: u8) -> OperationType {
    match k {
        0 => OperationType::Neg,
        1 => OperationType::Register,
        2 => OperationType::AppendToRegister,
        3 => OperationType::BitInvert,
        4 => OperationType::BitStore0,
        5 => OperationType::BitStore1,
        6 => OperationType::X,
        7 => OperationType::Z,
        8 => OperationType::CX,
        9 => OperationType::CZ,
        10 => OperationType::Swap,
        11 => OperationType::R,
        12 => OperationType::Hmr,
        13 => OperationType::CCX,
        14 => OperationType::CCZ,
        15 => OperationType::PushCondition,
        16 => OperationType::PopCondition,
        17 => OperationType::DebugPrint,
        // The pass is documented to emit only the 18 host opcodes. Anything else is a
        // contract break, and silently coercing it would corrupt the stream.
        other => panic!("db1_ir_peep emitted unknown opcode {other}"),
    }
}

#[inline]
fn from_stream(o: &StreamOp) -> Op {
    Op {
        kind: kind_from_u8(o.kind),
        q_control2: if o.q_control2 == NO_ID { NO_QUBIT } else { QubitId(o.q_control2) },
        q_control1: if o.q_control1 == NO_ID { NO_QUBIT } else { QubitId(o.q_control1) },
        q_target: if o.q_target == NO_ID { NO_QUBIT } else { QubitId(o.q_target) },
        c_target: if o.c_target == NO_ID { NO_BIT } else { BitId(o.c_target) },
        c_condition: if o.c_condition == NO_ID { NO_BIT } else { BitId(o.c_condition) },
        r_target: if o.r_target == NO_ID { NO_REG } else { RegisterId(o.r_target) },
    }
}

fn add(acc: &mut PeepStats, s: &PeepStats) {
    acc.input_ops += s.input_ops;
    acc.output_ops += s.output_ops;
    acc.input_ccx += s.input_ccx;
    acc.output_ccx += s.output_ccx;
    acc.fence_ops += s.fence_ops;
    acc.uniform_blocks += s.uniform_blocks;
    acc.cancelled_pairs += s.cancelled_pairs;
    acc.phase_rewrites += s.phase_rewrites;
    acc.swap_rewrites += s.swap_rewrites;
    acc.product_fusions += s.product_fusions;
    acc.dirty_groups += s.dirty_groups;
    acc.dirty_ccx_saved += s.dirty_ccx_saved;
    acc.peak_pending_ops = acc.peak_pending_ops.max(s.peak_pending_ops);
    acc.effective_window = acc.effective_window.max(s.effective_window);
}

/// Largest quantum wire id actually referenced, plus one. The pass uses this to choose
/// borrowable wires, so it is derived from the stream rather than passed in: a value
/// larger than the true width would let it borrow a wire the circuit does not own.
fn max_qubits_of(ops: &[Op]) -> usize {
    let mut hi: Option<u64> = None;
    for o in ops {
        for id in [o.q_control2, o.q_control1, o.q_target] {
            if id != NO_QUBIT {
                hi = Some(hi.map_or(id.0, |h: u64| h.max(id.0)));
            }
        }
    }
    hi.map_or(0, |h| h as usize + 1)
}

/// Apply the peephole chunk by chunk.
pub fn apply(ops: Vec<Op>) -> Vec<Op> {
    if !on() || ops.len() < 2 {
        return ops;
    }
    let win = window();
    if win == 0 {
        return ops;
    }
    let t = Instant::now();
    let max_qubits = max_qubits_of(&ops);
    let pool: Pool = Default::default();
    let mut chunks = Chunks::from_vec(ops);
    let mut acc = PeepStats::default();

    let mut buf: Vec<StreamOp> = Vec::with_capacity(super::lane_a_post::CHUNK);
    for c in chunks.v.iter_mut() {
        buf.clear();
        buf.extend(c.iter().map(to_stream));
        let (out, st) = db1_ir_peep::optimize_stream(&buf, max_qubits, win);
        add(&mut acc, &st);
        c.clear();
        c.extend(out.iter().map(from_stream));
    }
    drop(buf);
    drop(pool);

    let n: usize = chunks.v.iter().map(|c| c.len()).sum();
    chunks.n = n as u64;
    let out = chunks.into_vec(0);

    eprintln!(
        "DB1_PEEP window={win} max_qubits={max_qubits} ops {}->{} ({:+}) ccx {}->{} ({:+}) cancelled={} phase={} swap={} fused={} dirty_groups={} dirty_ccx={} peak_pending={} s={:.1}",
        acc.input_ops,
        acc.output_ops,
        acc.output_ops as i64 - acc.input_ops as i64,
        acc.input_ccx,
        acc.output_ccx,
        acc.output_ccx as i64 - acc.input_ccx as i64,
        acc.cancelled_pairs,
        acc.phase_rewrites,
        acc.swap_rewrites,
        acc.product_fusions,
        acc.dirty_groups,
        acc.dirty_ccx_saved,
        acc.peak_pending_ops,
        t.elapsed().as_secs_f64()
    );
    out
}
