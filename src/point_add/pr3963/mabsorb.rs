//! K3a measurement absorption (`MABSORB` + `MABSORB-Z`, `turbo_v5`): an exact, generic op-stream post-pass.
//!
//! An X-basis measurement turns every X-type write into its target into a phase:
//! `CCX(a,b,t); ...; Hmr(t)->m` equals `Hmr(t)->m'` placed BEFORE the write, the write replaced by
//! `CZ(a,b) if m'`, and `m <- m'` where the old `Hmr` stood.  It holds whenever `t` is never READ between the
//! write and the measurement (it may be XOR-written: `X` -> `Neg if m'`, `CX(c,t)` -> `Z(c) if m'`,
//! `CCX(a,b,t)` -> `CZ(a,b) if m'`), because the measurement's phase kick `(-1)^(m*t_final)` factorises over
//! the writes and each factor is applied with the operands' values AT THAT WRITE.  `t` is |0> after the moved
//! measurement, which is what the old one left.  Each rewritten CCX saves one Toffoli.
//!
//! `MABSORB-Z` (`turbo_v5`): also absorbs through intermediate `Z(t | m2)` phase gates inside the window!
//! - Subcase B (`t_0 == |0>` provably clean before the first write AND controls of all prior writes in the
//!   window are unmodified up to `Z(t | m2)`): `Z(t | m2)` is replaced in-place by `phase(W_j | m2)` for
//!   each prior write `W_j` (since `(-1)^(m2 * t_0) = 1`).
//! - Subcase A (`m2 == NO_BIT` or `m2` not overwritten between the first write and `Z(t | m2)` — valid for
//!   BOTH clean and dirty `t_0`!): `Z(t | m2)` moves immediately BEFORE `Hmr(t -> m')` (kicking `m2 * t_0`),
//!   and each prior write `W_j` additionally emits `phase(W_j | m2)`.
//!
//! Streams over `Chunks` via `Drain -> ChunkOut` (~1x stream RAM, zero per-op HashMap lookups).
use super::lane_a_post::{ChunkOut, Chunks, Drain, Pool};
use crate::circuit::{BitId, Op, OperationType as K, QubitId, NO_BIT, NO_QUBIT};
use std::time::Instant;

#[inline]
fn phase_for_write(w: Op, cond: BitId) -> Op {
    let mut p = Op::empty();
    p.c_condition = cond;
    match w.kind {
        K::X => {
            p.kind = K::Neg;
        }
        K::CX => {
            p.kind = K::Z;
            p.q_target = w.q_control1;
        }
        K::CCX => {
            p.kind = K::CZ;
            p.q_control1 = w.q_control1;
            p.q_target = w.q_control2;
        }
        _ => unreachable!(),
    }
    p
}

#[derive(Clone, Copy)]
enum WinEntry {
    Write { idx: u32, op: Op, c1_ver: u32, c2_ver: u32 },
    ZOp { idx: u32, op: Op, use_sub_b: bool },
}

pub fn absorb_chunks(chunks: Chunks, pool: &Pool) -> (Chunks, String) {
    let t0 = Instant::now();
    let mut nb: u64 = 0;
    let mut nq: u64 = 0;
    for op in chunks.iter() {
        for b in [op.c_target, op.c_condition] {
            if b != NO_BIT {
                nb = nb.max(b.0 + 1);
            }
        }
        for q in [op.q_control1, op.q_control2, op.q_target] {
            if q != NO_QUBIT {
                nq = nq.max(q.0 + 1);
            }
        }
    }
    if nq == 0 {
        return (chunks, "MABSORB skipped (empty)".to_string());
    }
    // op indices are u32; fresh bits are BitId(nb + q) and must stay below NO_BIT (Carbon review 5 C3-5)
    assert!(chunks.n < u32::MAX as u64 - 1, "mabsorb: stream too long");
    assert!(
        nb.checked_add(nq).is_some_and(|m| m < u64::MAX),
        "mabsorb: bit ids out of range"
    );

    // Conservative global scan for Register/AppendToRegister qubits (handles late register declarations).
    let mut is_reg_q = vec![false; nq as usize];
    for op in chunks.iter() {
        if matches!(op.kind, K::Register | K::AppendToRegister) && op.q_target != NO_QUBIT {
            is_reg_q[op.q_target.0 as usize] = true;
        }
    }
    let mut z_cur: Vec<bool> = is_reg_q.iter().map(|&r| !r).collect();
    let mut z_stack: Vec<Vec<bool>> = Vec::new();
    let mut q_ver: Vec<u32> = vec![0; nq as usize];
    let mut last_bit_write: Vec<u32> = vec![u32::MAX; nb as usize];

    // window[t]: writes (X/CX/CCX) and absorbable Z(t|m2) since t's last read; ok[t] = window valid.
    let mut window: Vec<Vec<WinEntry>> = vec![Vec::new(); nq as usize];
    let mut has_ccx: Vec<bool> = vec![false; nq as usize];
    let mut ok: Vec<bool> = vec![true; nq as usize];
    let mut t0_zero: Vec<bool> = vec![false; nq as usize];

    let mut before: Vec<(u32, Op)> = Vec::new();
    let mut reps: Vec<(u32, Vec<Op>)> = Vec::new();
    let mut sites = 0usize;
    let mut z_sites = 0usize;
    let mut saved = 0usize;

    let read = |q: QubitId,
                window: &mut Vec<Vec<WinEntry>>,
                has_ccx: &mut Vec<bool>,
                ok: &mut Vec<bool>| {
        if q != NO_QUBIT {
            let qi = q.0 as usize;
            window[qi].clear();
            has_ccx[qi] = false;
            ok[qi] = true;
        }
    };

    for (idx, op) in chunks.iter().enumerate() {
        let i = idx as u32;
        if op.c_target != NO_BIT {
            last_bit_write[op.c_target.0 as usize] = i;
        }
        match op.kind {
            K::PushCondition => {
                z_stack.push(z_cur.clone());
                for w in window.iter_mut() {
                    if !w.is_empty() {
                        w.clear();
                    }
                }
                has_ccx.fill(false);
                ok.fill(true);
                continue;
            }
            K::PopCondition => {
                if let Some(prev) = z_stack.pop() {
                    for q in 0..z_cur.len() {
                        z_cur[q] = prev[q] && z_cur[q];
                    }
                }
                for w in window.iter_mut() {
                    if !w.is_empty() {
                        w.clear();
                    }
                }
                has_ccx.fill(false);
                ok.fill(true);
                continue;
            }
            _ => {}
        }
        let t = op.q_target;
        match op.kind {
            K::X | K::CX | K::CCX => {
                if op.kind != K::X {
                    read(op.q_control1, &mut window, &mut has_ccx, &mut ok);
                }
                if op.kind == K::CCX {
                    read(op.q_control2, &mut window, &mut has_ccx, &mut ok);
                }
                let ti = t.0 as usize;
                if window[ti].is_empty() {
                    t0_zero[ti] = z_cur[ti];
                }
                if op.c_condition != NO_BIT {
                    ok[ti] = false;
                }
                if op.kind == K::CCX {
                    has_ccx[ti] = true;
                }
                let c1_ver = if op.kind != K::X {
                    q_ver[op.q_control1.0 as usize]
                } else {
                    0
                };
                let c2_ver = if op.kind == K::CCX {
                    q_ver[op.q_control2.0 as usize]
                } else {
                    0
                };
                window[ti].push(WinEntry::Write {
                    idx: i,
                    op,
                    c1_ver,
                    c2_ver,
                });
                z_cur[ti] = false;
                q_ver[ti] = q_ver[ti].wrapping_add(1);
            }
            K::CZ | K::Swap => {
                read(op.q_control1, &mut window, &mut has_ccx, &mut ok);
                read(t, &mut window, &mut has_ccx, &mut ok);
                if op.kind == K::Swap {
                    let a = op.q_control1.0 as usize;
                    let b = t.0 as usize;
                    if op.c_condition == NO_BIT {
                        z_cur.swap(a, b);
                    } else if !z_cur[a] || !z_cur[b] {
                        z_cur[a] = false;
                        z_cur[b] = false;
                    }
                    q_ver[a] = q_ver[a].wrapping_add(1);
                    q_ver[b] = q_ver[b].wrapping_add(1);
                }
            }
            K::CCZ => {
                read(op.q_control1, &mut window, &mut has_ccx, &mut ok);
                read(op.q_control2, &mut window, &mut has_ccx, &mut ok);
                read(t, &mut window, &mut has_ccx, &mut ok);
            }
            K::Z => {
                let ti = t.0 as usize;
                if !window[ti].is_empty() && ok[ti] {
                    // Check Subcase B first (t0 == |0>, all prior writes' controls unchanged since write)
                    let sub_b_ok = t0_zero[ti]
                        && window[ti].iter().all(|e| match *e {
                            WinEntry::Write {
                                op: wop,
                                c1_ver,
                                c2_ver,
                                ..
                            } => match wop.kind {
                                K::X => true,
                                K::CX => q_ver[wop.q_control1.0 as usize] == c1_ver,
                                K::CCX => {
                                    q_ver[wop.q_control1.0 as usize] == c1_ver
                                        && q_ver[wop.q_control2.0 as usize] == c2_ver
                                }
                                _ => false,
                            },
                            WinEntry::ZOp { .. } => true,
                        });
                    // Check Subcase A: m2 == NO_BIT or m2 not written since window[ti][0]
                    let w0 = match window[ti][0] {
                        WinEntry::Write { idx: wi, .. } => wi,
                        WinEntry::ZOp { idx: zi, .. } => zi,
                    };
                    let m2 = op.c_condition;
                    let sub_a_ok = m2 == NO_BIT
                        || last_bit_write[m2.0 as usize] == u32::MAX
                        || last_bit_write[m2.0 as usize] < w0;

                    if sub_b_ok {
                        window[ti].push(WinEntry::ZOp {
                            idx: i,
                            op,
                            use_sub_b: true,
                        });
                    } else if sub_a_ok {
                        window[ti].push(WinEntry::ZOp {
                            idx: i,
                            op,
                            use_sub_b: false,
                        });
                    } else {
                        read(t, &mut window, &mut has_ccx, &mut ok);
                    }
                } else {
                    read(t, &mut window, &mut has_ccx, &mut ok);
                }
            }
            K::Hmr | K::R => {
                let ti = t.0 as usize;
                if op.kind == K::Hmr && has_ccx[ti] && ok[ti] && op.c_condition == NO_BIT {
                    let entries = std::mem::take(&mut window[ti]);
                    let w0 = match entries[0] {
                        WinEntry::Write { idx: wi, .. } => wi,
                        WinEntry::ZOp { idx: zi, .. } => zi,
                    };
                    let fresh = BitId(nb + t.0);
                    let m = op.c_target;

                    // Collect Subcase-A Zs: they must be emitted BEFORE Hmr(t -> fresh) at w0!
                    let mut had_z = false;
                    let mut sub_a_conds: Vec<(u32, BitId)> = Vec::new();
                    for &e in &entries {
                        if let WinEntry::ZOp {
                            idx: zi,
                            op: zop,
                            use_sub_b,
                        } = e
                        {
                            had_z = true;
                            if !use_sub_b {
                                before.push((w0, zop));
                                sub_a_conds.push((zi, zop.c_condition));
                            }
                        }
                    }

                    // Emit Hmr(t -> fresh) at w0 (strictly AFTER any Subcase-A Zs!)
                    let mut hm = Op::empty();
                    hm.kind = K::Hmr;
                    hm.q_target = t;
                    hm.c_target = fresh;
                    before.push((w0, hm));

                    // Rewrite each Write and ZOp in the window
                    let mut prior_writes: Vec<Op> = Vec::new();
                    for &e in &entries {
                        match e {
                            WinEntry::Write { idx: j, op: w, .. } => {
                                if w.kind == K::CCX {
                                    saved += 1;
                                }
                                let mut emit = Vec::with_capacity(1 + sub_a_conds.len());
                                emit.push(phase_for_write(w, fresh));
                                // For every Subcase-A Z after j, also kick phase(w | m2) right at j!
                                for &(zi, m2) in &sub_a_conds {
                                    if j < zi {
                                        emit.push(phase_for_write(w, m2));
                                    }
                                }
                                reps.push((j, emit));
                                prior_writes.push(w);
                            }
                            WinEntry::ZOp {
                                idx: zi,
                                op: zop,
                                use_sub_b,
                            } => {
                                if use_sub_b {
                                    // Replace Z(t | m2) in-place with phase(w | m2) for all prior writes!
                                    let emit: Vec<Op> = prior_writes
                                        .iter()
                                        .map(|&w| phase_for_write(w, zop.c_condition))
                                        .collect();
                                    reps.push((zi, emit));
                                } else {
                                    // Subcase A: already moved before Hmr and factored into prior writes; delete here!
                                    reps.push((zi, Vec::new()));
                                }
                            }
                        }
                    }

                    // Replace Hmr(t -> m) with m <- fresh
                    let mut s0 = Op::empty();
                    s0.kind = K::BitStore0;
                    s0.c_target = m;
                    let mut inv = Op::empty();
                    inv.kind = K::BitInvert;
                    inv.c_target = m;
                    inv.c_condition = fresh;
                    reps.push((i, vec![s0, inv]));

                    sites += 1;
                    if had_z {
                        z_sites += 1;
                    }
                }
                window[ti].clear();
                has_ccx[ti] = false;
                ok[ti] = true;
                if op.c_condition == NO_BIT {
                    z_cur[ti] = true;
                }
                q_ver[ti] = q_ver[ti].wrapping_add(1);
            }
            _ => {}
        }
    }

    if sites == 0 {
        let line = format!(
            "MABSORB sites=0 saved=0 wall_s={:.1}",
            t0.elapsed().as_secs_f64()
        );
        return (chunks, line);
    }

    // Stable sort preserves Subcase-A Zs strictly BEFORE Hmr(t -> fresh) at the same w0!
    before.sort_by_key(|x| x.0);
    reps.sort_unstable_by_key(|x| x.0);

    let mut out = ChunkOut::new(pool.clone());
    let (mut bi, mut ri) = (0usize, 0usize);
    for (idx, op) in Drain::new(chunks, pool.clone()).enumerate() {
        let i = idx as u32;
        while bi < before.len() && before[bi].0 == i {
            out.push(before[bi].1);
            bi += 1;
        }
        if ri < reps.len() && reps[ri].0 == i {
            for &rop in &reps[ri].1 {
                out.push(rop);
            }
            ri += 1;
        } else {
            out.push(op);
        }
    }
    assert!(bi == before.len() && ri == reps.len());
    let out_c = out.finish();
    let line = format!(
        "MABSORB sites={} (z_sites={}) saved_T={} wall_s={:.1}",
        sites,
        z_sites,
        saved,
        t0.elapsed().as_secs_f64()
    );
    (out_c, line)
}

pub fn absorb(ops: Vec<Op>) -> Vec<Op> {
    let pool: Pool = Default::default();
    let (out_c, line) = absorb_chunks(Chunks::from_vec(ops), &pool);
    pool.borrow_mut().clear();
    eprintln!("{line}");
    out_c.into_vec(0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};

    fn sim_64(ops: &[Op], nq: usize, nb: usize) -> (Vec<u64>, u64) {
        let mut h = sha3::Shake256::default();
        h.update(b"mabsorb-unit");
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
    fn mabsorb_exact_randomized_6q() {
        let nq = 7usize;
        let mut seed = 0x1122_3344_5566_7788u64;
        let mut rng = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed
        };
        let mut total_saved = 0i64;
        for trial in 0..80 {
            let mut ops = Vec::new();
            // Register inputs 0..4 (so 0..4 are dirty, 4..7 start clean)
            for q in 0..4 {
                let mut r = Op::empty();
                r.kind = K::AppendToRegister;
                r.q_target = QubitId(q as u64);
                ops.push(r);
            }
            let mut bctr = 0u64;
            for _ in 0..25 {
                let t = 4 + ((rng() as usize) % 3);
                let a = (rng() as usize) % 4;
                let mut b = (rng() as usize) % 4;
                while b == a {
                    b = (rng() as usize) % 4;
                }
                // Optionally make t dirty before window (exercises Subcase A!)
                if (rng() & 8) != 0 {
                    let mut pre_cx = Op::empty();
                    pre_cx.kind = K::CX;
                    pre_cx.q_control1 = QubitId(a as u64);
                    pre_cx.q_target = QubitId(t as u64);
                    ops.push(pre_cx);
                    let mut read_t = Op::empty();
                    read_t.kind = K::CZ;
                    read_t.q_control1 = QubitId(b as u64);
                    read_t.q_target = QubitId(t as u64);
                    ops.push(read_t);
                }
                let mut ccx = Op::empty();
                ccx.kind = K::CCX;
                ccx.q_control1 = QubitId(a as u64);
                ccx.q_control2 = QubitId(b as u64);
                ccx.q_target = QubitId(t as u64);
                ops.push(ccx);
                if (rng() & 1) != 0 {
                    let mut x = Op::empty();
                    x.kind = K::X;
                    x.q_target = QubitId(t as u64);
                    ops.push(x);
                }
                if (rng() & 2) != 0 {
                    let mut cx = Op::empty();
                    cx.kind = K::CX;
                    cx.q_control1 = QubitId(a as u64);
                    cx.q_target = QubitId(t as u64);
                    ops.push(cx);
                }
                // Exercise MABSORB-Z (both unconditional Z, pre-existing m2 Subcase A, and fresh mid-window m2 Subcase B!)
                if (rng() & 4) != 0 {
                    let mut zop = Op::empty();
                    zop.kind = K::Z;
                    zop.q_target = QubitId(t as u64);
                    match rng() % 3 {
                        0 => {} // unconditional Z(t)
                        1 => {
                            zop.c_condition = BitId(bctr % 4);
                        }
                        _ => {
                            // Mid-window bit write (forces Subcase B when t_0 == 0, aborts when dirty!)
                            let mid_b = BitId(5);
                            let mut bs = Op::empty();
                            bs.kind = K::BitInvert;
                            bs.c_target = mid_b;
                            ops.push(bs);
                            zop.c_condition = mid_b;
                        }
                    }
                    ops.push(zop);
                }
                let m = BitId(bctr % 4);
                bctr += 1;
                let mut hm = Op::empty();
                hm.kind = K::Hmr;
                hm.q_target = QubitId(t as u64);
                hm.c_target = m;
                ops.push(hm);
                let mut cz = Op::empty();
                cz.kind = K::CZ;
                cz.q_control1 = QubitId(a as u64);
                cz.q_target = QubitId(b as u64);
                cz.c_condition = m;
                ops.push(cz);
            }
            let ref_state = sim_64(&ops, nq, 32);
            let t_before = ops.iter().filter(|o| o.kind == K::CCX).count() as i64;
            let opt = absorb(ops);
            let t_after = opt.iter().filter(|o| o.kind == K::CCX).count() as i64;
            total_saved += t_before - t_after;
            let got = sim_64(&opt, nq, 32);
            assert_eq!(got, ref_state, "mabsorb mismatch trial {trial}");
        }
        eprintln!("mabsorb_exact_randomized_6q: 80/80 exact, total_saved_T={total_saved}");
        assert!(total_saved > 0);
    }
}
