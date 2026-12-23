// Reproducible multi-packet audit for the narrow Lehmer circuits.
// Broadcast bounded chunks to standard Simulator instances. No postpass.
use super::*;
use crate::circuit::{BitId, Op, QubitOrBit, NO_BIT};
use crate::sim::{SimExecState, Simulator};
use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
use ruint::aliases::U256 as U;
use sha3::digest::{ExtendableOutput, Update};
use std::sync::{mpsc, Arc};

const CHUNK: usize = 65536;
const BATCHES: usize = 9024 / 64;

fn test_curve() -> WeierstrassEllipticCurve {
    let hx = |s| U::from_str_radix(s, 16).unwrap();
    WeierstrassEllipticCurve {
        modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
        a: U::ZERO,
        b: U::from(7u64),
        gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
        gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
        order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
    }
}

fn panel_worker(
    start: usize,
    stop: usize,
    rx: mpsc::Receiver<Arc<Vec<Op>>>,
) -> Vec<(usize, u64, u64, u64)> {
    let curve = test_curve();
    let qr = |n| {
        (n..n + 256)
            .map(|i| QubitOrBit::Qubit(QubitId(i)))
            .collect::<Vec<_>>()
    };
    let cr = |n| {
        (n..n + 256)
            .map(|i| QubitOrBit::Bit(BitId(i)))
            .collect::<Vec<_>>()
    };
    let (x, y, ox, oy) = (qr(0), qr(256), cr(2001), cr(3001));
    let mut rng = Rng::new(2026);
    for _ in 0..start * 128 {
        rng.below(250);
    }
    let mut xofs = (start..stop)
        .map(|pass| {
            let mut h = sha3::Shake256::default();
            h.update(b"lehmer-ec-e2e");
            if pass != 0 {
                h.update(&(pass as u64).to_le_bytes());
            }
            h.finalize_xof()
        })
        .collect::<Vec<_>>();
    let mut sims = Vec::new();
    for xof in &mut xofs {
        let mut sim = Simulator::new(800, 131072, xof);
        let mut expected = Vec::new();
        let mut point = || {
            let v = rng.below(250) + N::from(1u64);
            curve.mul(
                curve.gx,
                curve.gy,
                U::from_limbs(v.as_limbs()[..4].try_into().unwrap()),
            )
        };
        for k in 0..64 {
            let (a, b) = point();
            let (c, d) = point();
            sim.set_register(&x, a, k);
            sim.set_register(&y, b, k);
            sim.set_register(&ox, c, k);
            sim.set_register(&oy, d, k);
            expected.push(curve.add(a, b, c, d));
        }
        sims.push((sim, SimExecState::new(), expected));
    }
    for ops in rx {
        let nb = ops
            .iter()
            .flat_map(|op| [op.c_target, op.c_condition])
            .filter(|&v| v != NO_BIT)
            .map(|v| v.0 as usize + 1)
            .max()
            .unwrap_or(0);
        for (sim, state, _) in &mut sims {
            if nb > sim.bits.len() {
                sim.bits.resize(nb + 65536, 0);
                sim.num_bits = sim.bits.len();
            }
            sim.apply_chunk(state, ops.iter());
        }
    }
    sims.into_iter()
        .enumerate()
        .map(|(i, (sim, _, expected))| {
            let mut bad = 0u64;
            for (k, &e) in expected.iter().enumerate() {
                if (sim.get_register(&x, k), sim.get_register(&y, k)) != e {
                    bad |= 1 << k;
                }
            }
            let anc = sim.qubits[512..].iter().fold(0, |a, v| a | v);
            (i + start, bad, sim.phase, anc)
        })
        .collect()
}

#[test]
#[ignore]
fn lowq_panel() {
    assert_eq!(env_usize("LEHMER_STREAM_SIM", 0), 1);
    let cap = lehmer_q_cap();
    set_lehmer_outer_q_cap(cap);
    let batches = env_usize("PANEL_BATCHES", 3 * BATCHES);
    let workers = env_usize("PANEL_WORKERS", 16).clamp(1, batches);
    let mut senders = Vec::new();
    let mut handles = Vec::new();
    for i in 0..workers {
        let (tx, rx) = mpsc::sync_channel(3);
        senders.push(tx);
        handles.push(std::thread::spawn(move || {
            panel_worker(i * batches / workers, (i + 1) * batches / workers, rx)
        }));
    }
    let pl = if staged_products(cap) { vec![] } else { pl_sched_for_cap(cap) };
    let inv = inv_sched_for_cap(cap);
    for (s, sched) in [("PL", &pl), ("INV", &inv)] {
        for c in sched {
            eprintln!(
                "{s} {}..{} w={} q={} e={}",
                c.tprev, c.ti, c.w, c.q0_bits, c.emax
            );
        }
    }
    let mut b = B::new();
    let buf = std::rc::Rc::new(std::cell::RefCell::new(Vec::with_capacity(CHUNK)));
    let send = |ops: Vec<Op>, tx: &[mpsc::SyncSender<_>]| {
        let chunk = Arc::new(ops);
        for t in tx {
            t.send(chunk.clone()).unwrap();
        }
    };
    let mut_buf = buf.clone();
    let tx = senders.clone();
    b.op_sink = Some(Box::new(move |op| {
        let mut ops = mut_buf.borrow_mut();
        ops.push(*op);
        if ops.len() == CHUNK {
            send(std::mem::replace(&mut *ops, Vec::with_capacity(CHUNK)), &tx);
        }
    }));
    let (x, y) = point_add_lehmer_pair(&mut b, &pl, &inv);
    b.flush_dependency();
    b.op_sink = None;
    assert!(x.iter().chain(&y).enumerate().all(|(i, q)| q.0 == i as u64));
    send(buf.take(), &senders);
    drop(senders);
    eprintln!(
        "width={} peak={} bits={} emitted={}",
        b.width(),
        b.peak,
        b.bits_end(),
        b.tof
    );
    assert_eq!(b.width() as usize, cap);
    assert_eq!(b.peak as usize, cap);
    let mut counts = vec![[0u32; 4]; batches.div_ceil(BATCHES)];
    for h in handles {
        for (pass, bad, phase, anc) in h.join().unwrap() {
            let union = bad | phase | anc;
            for (c, m) in counts[pass / BATCHES]
                .iter_mut()
                .zip([bad, phase, anc, union])
            {
                *c += m.count_ones();
            }
            for k in 0..64 {
                if union >> k & 1 != 0 {
                    eprintln!(
                        "id={} pass={pass} k={k} wrong={} phase={} anc={}",
                        pass * 64 + k,
                        bad >> k & 1,
                        phase >> k & 1,
                        anc >> k & 1
                    );
                }
            }
        }
    }
    eprintln!(
        "cap={cap} shots={} [value,phase,anc,union] {counts:?}",
        batches * 64
    );
}

#[test]
#[ignore]
fn lowq_digest() {
    let cap = lehmer_q_cap();
    set_lehmer_outer_q_cap(cap);
    let pl = if staged_products(cap) { vec![] } else { pl_sched_for_cap(cap) };
    let inv = inv_sched_for_cap(cap);
    let mut b = B::new();
    let h = std::rc::Rc::new(std::cell::RefCell::new(sha3::Sha3_256::default()));
    let hh = h.clone();
    b.op_sink = Some(Box::new(move |o| {
        let mut bytes = [0u8; 49];
        bytes[0] = o.kind as u8;
        for (v, out) in [
            o.q_control2.0,
            o.q_control1.0,
            o.q_target.0,
            o.c_target.0,
            o.c_condition.0,
            o.r_target.0,
        ]
        .into_iter()
        .zip(bytes[1..].chunks_exact_mut(8))
        {
            out.copy_from_slice(&v.to_le_bytes());
        }
        hh.borrow_mut().update(&bytes);
    }));
    point_add_lehmer_pair(&mut b, &pl, &inv);
    b.flush_dependency();
    eprintln!(
        "cap={cap} width={} peak={} emitted={} digest={:x}",
        b.width(),
        b.peak,
        b.tof,
        sha3::Digest::finalize(h.take())
    );
}
// Diagnose one column at a time on the failed panel IDs. Supply both
// orientations of both Euclid walks. Reinitialize before every column
// so a wrong prefix cannot produce a cascade of false positives.
#[test]
#[ignore]
fn column_trace() {
    let cap = lehmer_q_cap();
    set_lehmer_outer_q_cap(cap);
    assert!(use_zero_refl(cap) && cap < 680);
    let log = std::fs::read_to_string(std::env::var("PANEL_LOG").unwrap()).unwrap();
    let mut ids = log
        .lines()
        .filter_map(|line| line.strip_prefix("id="))
        .map(|row| {
            row.split_whitespace()
                .next()
                .unwrap()
                .parse::<usize>()
                .unwrap()
        })
        .collect::<Vec<_>>();
    ids.sort_unstable();
    ids.dedup();
    assert!(!ids.is_empty());
    let mut cases = Vec::new();
    let curve = test_curve();
    let mut rng = Rng::new(2026);
    let widen = |v: U| N::from(v);
    let mut offset = 0;
    for id in ids {
        for _ in offset..id {
            rng.below(250);
            rng.below(250);
        }
        offset = id + 1;
        let mut point = || {
            let v = rng.below(250) + N::from(1u64);
            curve.mul(
                curve.gx,
                curve.gy,
                U::from_limbs(v.as_limbs()[..4].try_into().unwrap()),
            )
        };
        let (x, y) = point();
        let (ox, oy) = point();
        let (sx, sy) = curve.add(x, y, ox, oy);
        for (m, a, d) in [
            (0, x, widen(y) + p() - widen(oy)),
            (2, sx, p() + p() - widen(sy) - widen(oy)),
        ] {
            let dx = (widen(a) + p() - widen(ox)) % p();
            let xr = dx.min(p() - dx);
            let (r, t) = euclid_walk(xr, p());
            let j = t.iter().rposition(|v| v.bit_len() <= 128).unwrap();
            let k = j + usize::from(r[j - 1].bit_len() > 128);
            let lam = (d % p()).mul_mod(xr.inv_mod(p()).unwrap(), p());
            let (ri, ti) = euclid_walk(t[t.len() - 2], p());
            cases.push((id, m, r, t, d % p()));
            cases.push((
                id,
                m + 1,
                ri,
                ti,
                if k % 2 == 0 { (p() - lam) % p() } else { lam },
            ));
        }
    }
    for pl in if staged_products(cap) { vec![false] } else { vec![true, false] } {
        let sched = if pl {
            pl_sched_for_cap(cap)
        } else {
            inv_sched_for_cap(cap)
        };
        for cs in &sched {
            let mut b = B::new();
            b.allow_rec_free = true;
            let ring = b.alloc_n(256);
            let preg = b.alloc_n(if pl { 258 } else { 256 });
            let sig = b.alloc();
            let _mb = b.alloc();
            if !use_zero_refl(cap) {
                b.alloc();
            }
            let qr = b.alloc_n(cs.ti);
            let par = if pl && cs.ti <= pl_tie_cut(cap) {
                Some(b.alloc())
            } else {
                None
            };
            if pl {
                h_col_pl_mode(
                    &mut b,
                    &ring,
                    &qr,
                    &preg,
                    cs,
                    sig,
                    None,
                    par.map_or(TieMode::Zero, TieMode::ExactFromLane),
                );
            } else {
                h_col_256(&mut b, &ring, &qr, cs, sig, &preg);
            }
            b.flush_dependency();
            eprintln!(
                "col pl={pl} t={} B={} q={} pk={} T={}",
                cs.tprev, cs.b_step, cs.q0_bits, b.peak, b.tof
            );
            for chunk in cases.chunks(64) {
                let mut from = vec![0u64; b.width() as usize];
                let mut want = from.clone();
                for (s, (_, _, r, t, dy)) in chunk.iter().enumerate() {
                    for (w, n) in [(&mut from, cs.tprev), (&mut want, cs.ti)] {
                        let j = t.iter().rposition(|v| v.bit_len() <= n).unwrap().max(1);
                        put_n(w, &ring[..256 - n], s, &r[j]);
                        put_n(w, &qr, s, &t[j]);
                        let yr = ring.iter().rev().copied().take(n).collect::<Vec<_>>();
                        put_n(w, &yr, s, &t[j - 1]);
                        put_n(w, &[sig], s, &N::from((j - 1) & 1));
                        if let Some(ep) = par {
                            put_n(w, &[ep], s, &N::from((j - 1) & 1));
                        }
                        if pl {
                            let (d, l, neg) = payload_to(*dy, r, t, j);
                            put_n(w, &preg[..257], s, &d);
                            put_n(
                                w,
                                &preg[..257]
                                    .iter()
                                    .rev()
                                    .copied()
                                    .take(t[j].bit_len())
                                    .collect::<Vec<_>>(),
                                s,
                                &l,
                            );
                            put_n(w, &[preg[257]], s, &N::from(neg as usize));
                        } else {
                            put_n(w, &preg, s, dy);
                        }
                    }
                }
                let sim = run(&b.ops, from.len(), &|w| w.copy_from_slice(&from));
                let diff = sim
                    .q
                    .iter()
                    .zip(&want)
                    .map(|(x, y)| x ^ y)
                    .collect::<Vec<_>>();
                for (s, (id, m, r, t, _)) in chunk.iter().enumerate() {
                    let bad = |qs: &[QubitId]| qs.iter().any(|q| diff[q.0 as usize] >> s & 1 != 0);
                    let (br, by, bq, bp, bs) = (
                        bad(&ring[..256 - cs.ti]),
                        bad(&ring[256 - cs.ti..]),
                        bad(&qr),
                        bad(&preg),
                        bad(&[sig]),
                    );
                    let anc = diff
                        [qr.last().unwrap().0 as usize + 1 + usize::from(par.is_some())..]
                        .iter()
                        .any(|v| v >> s & 1 != 0);
                    if br || by || bq || bp || bs || anc {
                        let j = t
                            .iter()
                            .rposition(|v| v.bit_len() <= cs.tprev)
                            .unwrap()
                            .max(1);
                        eprintln!("FAIL id={id} m={m} pl={pl} t={} B={} diff={}{}{}{}{}{} lzt={} q={} v2r={} v2t={} residual={}",cs.tprev,cs.b_step,br as u8,by as u8,bq as u8,bp as u8,bs as u8,anc as u8,cs.tprev.saturating_sub(t[j].bit_len()),(r[j-1]/r[j]).bit_len(),r[j].trailing_zeros(),t[j].trailing_zeros(),256-(p()-r[j]*t[j+1]).bit_len());
                    }
                }
            }
        }
    }
}

#[test]
fn parity_waypoint_restores_inputs() {
    let original = lehmer_q_cap();
    for cap in [650, 651, 652] {
        set_lehmer_q_cap(cap);
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let dirty = b.alloc_n(258);
        let _lanes = b.alloc_n(2);
        let q = b.alloc_n(18);
        let y = ring.iter().rev().take(18).copied().collect::<Vec<_>>();
        let ep = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let pool = b.alloc_n(1);
        low_euclid_parity_probe(&mut b, &q, &y, ep, c0, h, &pool, &dirty);
        b.flush_dependency();
        assert_eq!(b.live, 538);
        assert_eq!(b.peak, 636);
        assert_eq!(b.width(), 636);
        let mut input = vec![0u64; b.width() as usize];
        let mut rng = Rng::new(2026);
        for wire in &dirty {
            input[wire.0 as usize] = rng.next();
        }
        input[ep.0 as usize] = rng.next();
        let mut parity = 0u64;
        for i in 0..64 {
            let (_, t) = euclid_walk(rng.below(255), p());
            let j = t.iter().rposition(|v| v.bit_len() <= 18).unwrap();
            put_n(&mut input, &q, i, &t[j]);
            put_n(&mut input, &y, i, &t[j - 1]);
            parity |= (((j - 1) & 1) as u64) << i;
        }
        let sim = run(&b.ops, input.len(), &|w| w.copy_from_slice(&input));
        input[ep.0 as usize] ^= parity;
        assert_eq!(sim.q, input);
        assert_eq!(sim.phase, 0);
    }
    set_lehmer_q_cap(original);
}
