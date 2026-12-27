//! Measurement-based uncompute pass (dev pass `M`, our own code). A CCX(a, b -> t) whose target the value model
//! proves zero after the op on every shot uncomputes the product a.b, so it is replaced by the X-basis measurement
//! Hmr(t -> m) and the phase fix CZ(a, b) conditioned on m (0 Toffoli instead of 1). Inside a condition frame the
//! pair sits in the same frame; a CCX with its own condition c clears m first and measures under c, so the fix fires
//! only on shots where the CCX would have. A CCX whose toggle is zero on every shot is dropped. m is one new bit.
use super::counts::Lite as Counts;
use crate::circuit::{BitId, Op, OperationType, NO_BIT};

pub fn rewrite<C: Iterator<Item = Op>, O: FnMut(Op)>(plan: &[(u32, u8)], nb: u64, log: &str, input: C, out: &mut O) -> String {
    let t0 = std::time::Instant::now();
    let m = BitId(nb);
    let (mut cin, mut cout) = (Counts::default(), Counts::default());
    let mut pi = 0usize;
    let mut i: u32 = 0;
    let (mut nu, mut nd) = (0u64, 0u64);
    for op in input {
        cin.add(&op);
        let mut emit = |o: Op| {
            cout.add(&o);
            out(o);
        };
        if pi < plan.len() && plan[pi].0 == i {
            assert_eq!(op.kind, OperationType::CCX);
            let kind = plan[pi].1;
            pi += 1;
            if kind == 1 {
                nd += 1;
            } else {
                if op.c_condition != NO_BIT {
                    let mut s = Op::empty();
                    s.kind = OperationType::BitStore0;
                    s.c_target = m;
                    emit(s);
                }
                let mut h = Op::empty();
                h.kind = OperationType::Hmr;
                h.q_target = op.q_target;
                h.c_target = m;
                h.c_condition = op.c_condition;
                emit(h);
                let mut z = Op::empty();
                z.kind = OperationType::CZ;
                z.q_target = op.q_control2;
                z.q_control1 = op.q_control1;
                z.c_condition = m;
                emit(z);
                nu += 1;
            }
        } else {
            emit(op);
        }
        i += 1;
    }
    assert_eq!(pi, plan.len());
    format!(
        "{log} | MBU before=({}, {}, {:.1}) after=({}, {}, {:.1}) uncomputes {} drops {} rewrite_s {:.1}",
        cin.ops, cin.native, cin.expected(), cout.ops, cout.native, cout.expected(), nu, nd, t0.elapsed().as_secs_f64()
    )
}

#[cfg(test)]
mod tests {
    use crate::circuit::{BitId, Op, OperationType, QubitId, RegisterId, NO_BIT};
    use sha3::digest::{ExtendableOutput, Update};

    fn op(kind: OperationType, t: u64, c1: u64, c2: u64, cond: u64) -> Op {
        let mut o = Op::empty();
        o.kind = kind;
        o.q_target = QubitId(t);
        if c1 != u64::MAX { o.q_control1 = QubitId(c1); }
        if c2 != u64::MAX { o.q_control2 = QubitId(c2); }
        if cond != u64::MAX { o.c_condition = BitId(cond); }
        o
    }

    /// inputs a=q0, b=q1, c=q2 (register 0), classical k = bit 0 (register 1); out = q3, tmp = q4
    fn circuit() -> Vec<Op> {
        use OperationType::*;
        let n = u64::MAX;
        let mut v = vec![];
        let mut r = Op::empty();
        r.kind = Register;
        r.r_target = RegisterId(0);
        v.push(r);
        for q in 0..3u64 {
            let mut a = Op::empty();
            a.kind = AppendToRegister;
            a.r_target = RegisterId(0);
            a.q_target = QubitId(q);
            v.push(a);
        }
        let mut r1 = Op::empty();
        r1.kind = Register;
        r1.r_target = RegisterId(1);
        v.push(r1);
        let mut a1 = Op::empty();
        a1.kind = AppendToRegister;
        a1.r_target = RegisterId(1);
        a1.c_target = BitId(0);
        v.push(a1);
        // depth 0: tmp = a.b ; out ^= tmp ; tmp ^= a.b (uncompute)
        v.push(op(CCX, 4, 0, 1, n));
        v.push(op(CX, 3, 4, n, n));
        v.push(op(CCX, 4, 0, 1, n));
        // own condition k: tmp ^= k.(b.c) ; out ^= tmp ; tmp ^= k.(b.c)
        v.push(op(CCX, 4, 1, 2, 0));
        v.push(op(CX, 3, 4, n, n));
        v.push(op(CCX, 4, 1, 2, 0));
        // frame k: tmp ^= a.c ; out ^= tmp ; tmp ^= a.c
        let mut p = Op::empty();
        p.kind = PushCondition;
        p.c_condition = BitId(0);
        v.push(p);
        v.push(op(CCX, 4, 0, 2, n));
        v.push(op(CX, 3, 4, n, n));
        v.push(op(CCX, 4, 0, 2, n));
        let mut pp = Op::empty();
        pp.kind = PopCondition;
        pp.c_condition = NO_BIT;
        v.push(pp);
        v
    }

    fn sim(ops: &[Op]) -> (Vec<u64>, u64) {
        let (nq, nb, _, _) = crate::circuit::analyze_ops(ops.iter());
        let mut h = sha3::Shake256::default();
        h.update(b"mbu-test");
        let mut xof = h.finalize_xof();
        let mut s = crate::sim::Simulator::new(nq as usize, nb as usize + 2, &mut xof);
        // all 16 assignments of (a, b, c, k), repeated over the 64 shots
        for shot in 0..64 {
            for q in 0..3 {
                if (shot >> q) & 1 == 1 { s.qubits[q] |= 1 << shot; }
            }
            if (shot >> 3) & 1 == 1 { s.bits[0] |= 1 << shot; }
        }
        s.apply_iter(ops.iter());
        (s.qubits.clone(), s.phase)
    }

    #[test]
    fn mbu_rewrites_uncomputes_exactly() {
        let ops = circuit();
        for tz in [false, true] {
            let mut cfg = super::super::HoldCfg::default();
            cfg.tz = tz;
            let n = ops.len() as u64;
            let (plan, nb, log) = super::super::holdx::analyze_mbu(&|| ops.iter().copied(), n, &cfg);
            eprintln!("{log} plan={plan:?}");
            assert_eq!(plan.iter().filter(|p| p.1 == 0).count(), 3, "three uncomputes");
            let mut out = vec![];
            let line = super::rewrite(&plan, nb, &log, ops.iter().copied(), &mut |o| out.push(o));
            eprintln!("{line}");
            let ccx = out.iter().filter(|o| o.kind == OperationType::CCX).count();
            assert_eq!(ccx, 3);
            let (q0, p0) = sim(&ops);
            let (q1, p1) = sim(&out);
            assert_eq!(p0, 0);
            assert_eq!(p1, 0, "phase after MBU");
            assert_eq!(q0[..5], q1[..5], "qubits after MBU");
        }
    }
}
