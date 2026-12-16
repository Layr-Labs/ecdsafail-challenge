//! Shared-factor Toffoli fusion rewrite (dev pass `F`, our own code; analysis in `holdx::analyze_fuse`). Deletes the
//! earlier CCX of each fused pair and replaces the later CCX(a, b -> t) by CX(v -> w); CCX(u, w -> t); CX(v -> w).
use super::counts::Lite as Counts;
use super::holdx::FuseAct;
use crate::circuit::{Op, OperationType, QubitId};

pub fn rewrite<C: Iterator<Item = Op>, O: FnMut(Op)>(acts: &[FuseAct], log: &str, input: C, out: &mut O) -> String {
    let t0 = std::time::Instant::now();
    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut ai = 0usize;
    let mut i: u32 = 0;
    for op in input {
        cin.add(&op);
        let mut emit = |o: Op| {
            cout.add(&o);
            out(o);
        };
        if ai < acts.len() && acts[ai].pos == i {
            let a = acts[ai];
            ai += 1;
            assert_eq!(op.kind, OperationType::CCX);
            if !a.del {
                let (c1, c2) = (op.q_control1.0 as u32, op.q_control2.0 as u32);
                assert!((a.u, a.w) == (c1, c2) || (a.u, a.w) == (c2, c1), "fuse: controls changed at {i}");
                let mut cx = Op::empty();
                cx.kind = OperationType::CX;
                cx.q_control1 = QubitId(a.v as u64);
                cx.q_target = QubitId(a.w as u64);
                let mut ccx = op;
                ccx.q_control1 = QubitId(a.u as u64);
                ccx.q_control2 = QubitId(a.w as u64);
                emit(cx);
                emit(ccx);
                emit(cx);
            }
        } else {
            emit(op);
        }
        i += 1;
    }
    assert_eq!(ai, acts.len());
    format!(
        "FUSE before=({}, {}, {:.1}) after=({}, {}, {:.1}) {} rewrite_s {:.1}",
        cin.ops, cin.native, cin.expected(), cout.ops, cout.native, cout.expected(), log, t0.elapsed().as_secs_f64()
    )
}

#[cfg(test)]
mod tests {
    use crate::circuit::{Op, OperationType, QubitId, RegisterId};
    use sha3::digest::{ExtendableOutput, Update};

    fn g(kind: OperationType, t: u64, c1: u64, c2: u64) -> Op {
        let mut o = Op::empty();
        o.kind = kind;
        o.q_target = QubitId(t);
        if c1 != u64::MAX { o.q_control1 = QubitId(c1); }
        if c2 != u64::MAX { o.q_control2 = QubitId(c2); }
        o
    }

    /// register 0 = inputs q0..q4 (x, y, y2, z, t); every other qubit is scratch
    fn header() -> Vec<Op> {
        let mut v = vec![];
        let mut r = Op::empty();
        r.kind = OperationType::Register;
        r.r_target = RegisterId(0);
        v.push(r);
        for q in 0..5u64 {
            let mut a = Op::empty();
            a.kind = OperationType::AppendToRegister;
            a.r_target = RegisterId(0);
            a.q_target = QubitId(q);
            v.push(a);
        }
        v
    }

    fn sim(ops: &[Op]) -> (Vec<u64>, u64) {
        let (nq, nb, _, _) = crate::circuit::analyze_ops(ops.iter());
        let mut h = sha3::Shake256::default();
        h.update(b"fuse-test");
        let mut xof = h.finalize_xof();
        let mut s = crate::sim::Simulator::new(nq as usize, nb as usize + 1, &mut xof);
        for shot in 0..64 {
            for q in 0..5 {
                if (shot >> q) & 1 == 1 { s.qubits[q] |= 1 << shot; }
            }
        }
        s.apply_iter(ops.iter());
        (s.qubits.clone(), s.phase)
    }

    fn run(ops: &[Op]) -> (Vec<Op>, usize) {
        let cfg = crate::point_add::lane_a_post::HOLD;
        let (acts, log) = super::super::holdx::analyze_fuse(&|| ops.iter().copied(), ops.len() as u64, &cfg);
        let mut out = vec![];
        super::rewrite(&acts, &log, ops.iter().copied(), &mut |o| out.push(o));
        let pairs = acts.iter().filter(|a| a.del).count();
        (out, pairs)
    }

    #[test]
    fn vorchoechli_holds_dirty_products_exactly() {
        use OperationType::*;
        let n = u64::MAX;
        // q0 = x, q1 = y, q2 = acc (dirty input), q3 = out, q4 = z; q5..q7 idle scratch, q8 pins the width
        // acc ^= x.y ; out ^= acc ; acc ^= x.y (the product was never on a wire of its own)
        let mut ops = header();
        ops.extend([g(X, 8, n, n), g(CCX, 2, 0, 1), g(CX, 3, 2, n), g(CCX, 2, 1, 0), g(CX, 3, 4, n), g(CCX, 2, 0, 1), g(X, 8, n, n)]);
        let plain = crate::point_add::lane_a_post::apply_chain(ops.clone(), 0, &[crate::point_add::lane_a_post::Pass::Hold(crate::point_add::lane_a_post::HOLD)]);
        let mat = crate::point_add::lane_a_post::apply_chain(ops.clone(), 0, &[crate::point_add::lane_a_post::Pass::Hold(crate::point_add::lane_a_post::HOLD_MAT)]);
        let nccx = |v: &[Op]| v.iter().filter(|o| o.kind == CCX).count();
        assert_eq!(nccx(&ops), 3);
        assert_eq!(nccx(&plain), 3);
        assert_eq!(nccx(&mat), 1, "{:?}", mat.iter().map(|o| o.kind).collect::<Vec<_>>());
        let (q0, p0) = sim(&ops);
        let (q1, p1) = sim(&mat);
        assert_eq!(p0, p1);
        assert_eq!(&q0[..9], &q1[..9]);
        assert!(q1[9..].iter().all(|&w| w == 0));
    }

    #[test]
    fn hold_cond_two_deliveries_in_one_frame_release_once() {
        // Gemini 4 Carbon review 4 reproducer: two conditional recomputes of one held product in the same frame
        // resolve at the same PopCondition; only the last may release the hold (used to panic on a double release)
        use crate::circuit::BitId;
        use OperationType::*;
        let n = u64::MAX;
        let mut ops = header();
        let mut m = g(Hmr, 10, n, n);
        m.c_target = BitId(0);
        let mut push = Op::empty();
        push.kind = PushCondition;
        push.c_condition = BitId(0);
        let mut pop = Op::empty();
        pop.kind = PopCondition;
        ops.extend([g(X, 12, n, n), m, g(CCX, 6, 0, 1), g(X, 6, n, n), push, g(CCX, 7, 0, 1), g(CCX, 7, 0, 1), pop, g(CX, 11, 7, n), g(X, 12, n, n)]);
        let cfg = crate::point_add::lane_a_post::HoldCfg { hold_cond: true, ..crate::point_add::lane_a_post::HOLD };
        let out = crate::point_add::lane_a_post::apply_chain(ops.clone(), 0, &[crate::point_add::lane_a_post::Pass::Hold(cfg)]);
        let nccx = |v: &[Op]| v.iter().filter(|o| o.kind == CCX).count();
        assert_eq!(nccx(&ops), 3);
        assert!(nccx(&out) < 3, "{:?}", out.iter().map(|o| o.kind).collect::<Vec<_>>());
        let (q0, p0) = sim(&ops);
        let (q1, p1) = sim(&out);
        assert_eq!(p0, p1);
        assert_eq!(&q0[..13], &q1[..13]);
        assert!(q1[13..].iter().all(|&w| w == 0));
    }

    #[test]
    fn fuse_shared_factor_exactly() {
        use OperationType::*;
        let n = u64::MAX;
        // t ^= x.y; scratch toggle; z ^= x (a CX into another wire); t ^= x.y2  ->  one CCX
        let mut ops = header();
        ops.extend([g(CCX, 4, 0, 1), g(CX, 6, 3, n), g(CCX, 4, 2, 0)]);
        let (out, pairs) = run(&ops);
        assert_eq!(pairs, 1);
        assert_eq!(out.iter().filter(|o| o.kind == CCX).count(), 1);
        assert_eq!(sim(&ops), sim(&out));
        // shared factor by value on different wires: copy x into q5 first (q5 = x), then t ^= q5.y2
        let mut ops2 = header();
        ops2.extend([g(CCX, 4, 0, 1), g(CX, 5, 0, n), g(CCX, 4, 5, 2), g(CX, 5, 0, n)]);
        let (out2, pairs2) = run(&ops2);
        assert_eq!(pairs2, 1);
        assert_eq!(sim(&ops2), sim(&out2));
        // a read of t between the two blocks
        let mut ops3 = header();
        ops3.extend([g(CCX, 4, 0, 1), g(CX, 6, 4, n), g(CCX, 4, 0, 2)]);
        assert_eq!(run(&ops3).1, 0);
        // y overwritten before the later CCX: no wire holds y any more
        let mut ops4 = header();
        ops4.extend([g(CCX, 4, 0, 1), g(CX, 1, 3, n), g(CCX, 4, 0, 2)]);
        let (out4, pairs4) = run(&ops4);
        assert_eq!(pairs4, 0);
        assert_eq!(sim(&ops4), sim(&out4));
        // three toggles sharing x: two fuse, the third stays; outputs still exact
        let mut ops5 = header();
        ops5.extend([g(CCX, 4, 0, 1), g(CCX, 4, 0, 2), g(CCX, 4, 0, 3)]);
        let (out5, pairs5) = run(&ops5);
        assert_eq!(pairs5, 1);
        assert_eq!(sim(&ops5), sim(&out5));
    }
}
