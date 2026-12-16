//! Ignored integration test for a default seed build, including its three
//! trailing X pairs. Keep the full baseline off the ordinary unit-test path.
use super::*;
use crate::circuit::{analyze_ops, QubitOrBit};
use crate::ops_io::{write_ops_file, OpsReader};
use crate::point_add::{
    frogdrop_sched::N, lane_a_post::is_tail, tests_frogdrop::Rng, NONCE, NONCE_Q1, NONCE_Q2,
};
use crate::sim::{SimExecState, Simulator};
use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
use ruint::aliases::U256;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use std::path::Path;

type Point = (U256, U256);
type Case = (Point, Point, Point);

fn cases() -> Vec<Case> {
    let to_u = |v: &N| -> U256 { U256::from_limbs(v.as_limbs()[0..4].try_into().unwrap()) };
    let hx = |h: &str| U256::from_str_radix(h, 16).unwrap();
    let curve = WeierstrassEllipticCurve {
        modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
        a: U256::ZERO,
        b: U256::from(7u64),
        gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
        gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
        order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
    };
    let mut rng = Rng::new(2026);
    let mut cases = Vec::with_capacity(64);
    for _ in 0..64 {
        let k1 = to_u(&(rng.below(250) + N::from(1u64)));
        let k2 = to_u(&(rng.below(250) + N::from(1u64)));
        let t = curve.mul(curve.gx, curve.gy, k1);
        let o = curve.mul(curve.gx, curve.gy, k2);
        let e = curve.add(t.0, t.1, o.0, o.1);
        cases.push((t, o, e));
    }
    cases
}

struct Tape {
    fixed: Option<u8>,
    random: sha3::Shake256Reader,
    words: usize,
}
impl XofReader for Tape {
    fn read(&mut self, buf: &mut [u8]) {
        assert_eq!(buf.len(), 8);
        self.words += 1;
        match self.fixed {
            Some(byte) => buf.fill(byte),
            None => self.random.read(buf),
        }
    }
}

struct Result64 {
    q: Vec<u64>,
    bits: Vec<u64>,
    phase: u64,
    measured: Vec<u64>,
    toffoli: u64,
}

fn simulate(
    ops: &[Op],
    cases: &[Case],
    nq: usize,
    nb: usize,
    regs: &[Vec<QubitOrBit>],
    fixed: Option<u8>,
) -> Result64 {
    let mut h = sha3::Shake256::default();
    h.update(b"lehmer-ec-e2e");
    let mut tape = Tape {
        fixed,
        random: h.finalize_xof(),
        words: 0,
    };
    let mut s = Simulator::new(nq, nb, &mut tape);
    for (k, (t, o, _)) in cases.iter().enumerate() {
        for (reg, value) in regs.iter().zip([t.0, t.1, o.0, o.1]) {
            s.set_register(reg, value, k);
        }
    }
    // Compare the physical value at every measurement, before demolition.
    let mut measured = Vec::new();
    let mut state = SimExecState::new();
    let mut start = 0;
    for (i, op) in ops.iter().enumerate() {
        if matches!(op.kind, K::Hmr | K::R) {
            s.apply_chunk(&mut state, ops[start..i].iter());
            measured.push(s.qubit(op.q_target));
            start = i;
        }
    }
    s.apply_chunk(&mut state, ops[start..].iter());
    assert_eq!(state, SimExecState::new());
    assert_eq!(measured.len(), s.xof.words);
    for (k, (_, _, expected)) in cases.iter().enumerate() {
        assert_eq!(
            (s.get_register(&regs[0], k), s.get_register(&regs[1], k)),
            *expected,
            "shot {k}"
        );
    }
    let mut data = vec![false; nq];
    for w in regs.iter().flatten() {
        if let QubitOrBit::Qubit(q) = *w {
            data[q.0 as usize] = true;
        }
    }
    assert!(
        s.qubits.iter().zip(data).all(|(&q, live)| live || q == 0),
        "dirty ancilla"
    );
    assert_eq!(s.phase, 0);
    Result64 {
        q: s.qubits,
        bits: s.bits,
        phase: s.phase,
        measured,
        toffoli: s.stats.toffoli_gates,
    }
}

#[test]
#[ignore = "requires AFFINE_SEED from the original default build"]
fn paired_stream() {
    let mut reader = OpsReader::open(std::env::var("AFFINE_SEED").unwrap()).unwrap();
    let mut ops = Vec::with_capacity(reader.total_ops() as usize);
    let mut buf = Vec::new();
    while reader.read_chunk(&mut buf, 1 << 17, true).unwrap() != 0 {
        ops.extend_from_slice(&buf);
    }
    drop(reader);
    let shape = analyze_ops(ops.iter());
    let (nq, nb, _, regs) = &shape;
    assert_eq!(regs.len(), 4);
    let cases = cases();
    let panel = |stream: &[Op]| {
        std::thread::scope(|scope| {
            [None, Some(0), Some(255)]
                .map(|fixed| {
                    let cases = &cases;
                    scope.spawn(move || {
                        simulate(stream, cases, *nq as usize, *nb as usize, regs, fixed)
                    })
                })
                .map(|task| task.join().unwrap())
        })
    };
    let p3 = std::env::var_os("AFFINE_PHASE3").is_some();
    let p2 = p3 || std::env::var_os("AFFINE_PHASE2").is_some();
    let protected = |o: &&Op| {
        if p2 {
            !matches!(o.kind, K::X | K::CX | K::CCX | K::Z | K::CZ | K::Neg)
        } else {
            !matches!(o.kind, K::X | K::CX | K::CCX) || o.c_condition != NO_BIT
        }
    };
    let frozen: Vec<_> = ops.iter().filter(protected).copied().collect();
    let cost = |s: &[Op]| {
        s.iter()
            .filter(|o| matches!(o.kind, K::CCX | K::CCZ))
            .count()
    };
    let original = cost(&ops);
    let reference = panel(&ops);
    eprintln!("baseline nq={nq} nb={nb} ops={} T={original} measurements={} tapes=shake256,00,ff paired=64 bad=0 phase=0 anc=0",ops.len(),reference[0].measured.len());
    let tail = ops.split_off(ops.len() - 6);
    for (pair, q) in tail.chunks_exact(2).zip([NONCE, NONCE_Q1, NONCE_Q2]) {
        assert!(is_tail(&pair[0], &pair[1], q));
    }
    let mut prev = original;
    let mut step = 0;
    let verify = |stream: &[Op], saved: usize| {
        step += 1;
        assert_eq!(analyze_ops(stream.iter()), shape);
        assert!(stream.iter().filter(protected).eq(frozen.iter()));
        let count = cost(stream);
        assert_eq!(count + saved, prev);
        prev = count;
        for (r, s) in reference.iter().zip(panel(stream)) {
            assert_eq!(r.q, s.q);
            assert_eq!(r.bits, s.bits);
            assert_eq!(r.phase, s.phase);
            assert!(
                r.measured == s.measured,
                "measurement inputs differ at step {step}"
            );
            assert_eq!(r.toffoli - s.toffoli, 64 * (original - count) as u64);
        }
        eprintln!("step={step} nq={nq} T={count} saved={saved} paired=64x3 bad=0 phase=0 anc=0 all_q_bits_and_measurements_equal=true");
    };
    if p3 {
        phase3(&mut ops, *nq as usize, verify);
    } else if p2 {
        phase2(&mut ops, *nq as usize, verify);
    } else {
        run(&mut ops, *nq as usize, verify);
    }
    assert!(prev < original);
    ops.extend_from_slice(&tail);
    for op in &ops {
        op.try_validate().unwrap();
    }
    if let Ok(file) = std::env::var("AFFINE_OUT") {
        let path = Path::new(&file);
        assert!(!path.exists());
        write_ops_file(&ops, path).unwrap();
        let mut r = OpsReader::open(path).unwrap();
        assert_eq!(r.total_ops(), ops.len() as u64);
        let mut i = 0;
        while r.read_chunk(&mut buf, 1 << 17, true).unwrap() != 0 {
            assert!(buf == ops[i..i + buf.len()]);
            i += buf.len();
        }
        assert_eq!(i, ops.len());
        eprintln!("serialized readback exact, {i} validated operations");
    }
    eprintln!(
        "VERIFIED nq={nq} T={original}->{prev} saved={} ops={} tail=6",
        original - prev,
        ops.len()
    );
}
