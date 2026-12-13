use super::{cuts, cuts_big4_wire as w, div_p0b_628 as div};
use quantum_ecc::sim::{SimExecState, Simulator};
use ruint::aliases::U256 as U;
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
fn rnd(id: usize, k: usize, domain: &str) -> impl XofReader {
    let mut h = Shake256::default();
    h.update(b"t121-reserve-new-628-dec13-2026");
    h.update(domain.as_bytes());
    h.update(&id.to_le_bytes());
    h.update(&k.to_le_bytes());
    h.finalize_xof()
}
fn verify(id: usize, raw: &[[u16; 4]], batchcount: usize) {
    let l = if id == 2 {
        w::layout_item2()
    } else {
        w::layout_item12()
    };
    if id == 12 {
        assert_eq!(raw[0], [12, 112, 11869, 65535])
    }
    let p = U::MAX - U::from(0x1000003d0u64);
    let m = (U::ONE << 127usize) - U::ONE;
    let cases = [
        U::ONE,
        U::from(2),
        U::from(3),
        U::from(5),
        m,
        m - U::ONE,
        U::ONE << 126usize,
        (U::ONE << 126usize) + U::ONE,
    ];
    let vals = [
        U::ZERO,
        U::ONE,
        p - U::ONE,
        p - U::from(2),
        U::ONE << 255usize,
        m,
        U::from(7),
        U::ONE << 128usize,
    ];
    std::thread::scope(|scope| {
        for worker in 0..batchcount.min(8) {
            let l = &l;
            scope.spawn(move || {
                let groups: Vec<_> = (worker..batchcount).step_by(8).collect();
                let mut coins: Vec<_> = groups.iter().map(|&j| rnd(id, j, "coin")).collect();
                let mut states = vec![];
                for (&batch, h) in groups.iter().zip(coins.iter_mut()) {
                    let mut s = Simulator::new(628, 65536, h);
                    let mut expect = vec![0u64; 628];
                    let mut random = rnd(id, batch, "lane");
                    let mut word = || {
                        let mut v = [0u8; 32];
                        random.read(&mut v);
                        U::from_le_bytes(v)
                    };
                    for &q in &l.pass {
                        let x = word().as_limbs()[0];
                        s.qubits[q as usize] = x;
                        expect[q as usize] = x
                    }
                    let mut debt = 0u64;
                    if id == 12 {
                        debt = word().as_limbs()[0];
                        s.qubits[112] = debt
                    }
                    for j in 0..64 {
                        let (a, b) = if batch == 0 {
                            (cases[j / 8], vals[j % 8])
                        } else {
                            let r = (word() & m).max(U::ONE);
                            let y = match batch {
                                1 => r,
                                2 => r * U::from(81),
                                3 => p - r,
                                _ => word() % p,
                            };
                            (r, y)
                        };
                        let c = b.mul_mod(if id == 2 { a } else { a.inv_mod(p).unwrap() }, p);
                        for (t, x, y) in [(&l.r, a, a), (&l.y, b, c)] {
                            for (k, &q) in t.iter().enumerate() {
                                s.qubits[q as usize] |= (x.bit(k) as u64) << j;
                                expect[q as usize] |= (y.bit(k) as u64) << j;
                            }
                        }
                    }
                    states.push((s, SimExecState::new(), expect, debt, batch));
                }
                let mut ops = Vec::with_capacity(4096);
                for part in raw.chunks(4096) {
                    ops.clear();
                    ops.extend(part.iter().map(|&r| super::row_to_op(r)));
                    for (s, st, _, _, _) in &mut states {
                        s.apply_chunk(st, ops.iter())
                    }
                }
                for (s, _, exp, debt, batch) in states {
                    assert_eq!(s.phase, s.bits[11869] & debt, "phase id={id} batch={batch}");
                    for j in 0..628 {
                        assert_eq!(
                            s.qubits[j], exp[j],
                            "mismatch item={id} batch={batch} q={j}"
                        )
                    }
                    assert!(s.bits[14400..20900].iter().all(|&b| b == 0));
                }
            });
        }
    });
    eprintln!(
        "STOCK_OK id={id} shots={} q627_restored phase_ok all_output_ok",
        64 * batchcount
    );
}
#[test]
#[ignore]
fn reserve_stock() {
    for id in [2, 12] {
        let mode = w::WireMode::Compact628Core;
        let (mut g, rec) = if id == 2 {
            w::wired_2_with_spare(mode, true)
        } else {
            w::wired_12_with_spare(mode, true)
        };
        let exit = if id == 2 {
            &w::I2_EXIT_SWAPS[..]
        } else {
            &w::I12_EXIT_SWAPS[..]
        };
        assert_eq!(rec.core_ops + 3 * exit.len(), g.len());
        eprintln!(
            "WIRED id={id} rows={} exit_gates={}",
            g.len(),
            3 * exit.len()
        );
        g.truncate(rec.core_ops);
        let s = cuts::piece_stats(&g);
        eprintln!("RAW {id} reserve {s:?}");
        assert_eq!(s.max_q, Some(627));
        verify(id, &g, 64);
        let h = div::tests::run_post_pass_width(&g, 628);
        let s = cuts::piece_stats(&h);
        eprintln!("POST {id} reserve {s:?}");
        assert_eq!(s.max_q, Some(627));
        verify(id, &h, 64);
    }
}

// Compare both hybrid adapters on the same live high wires, with coupled Hmr outcomes.
#[test]
#[ignore]
fn reserve_seam() {
    for id in [2, 12] {
        let l = if id == 2 {
            w::layout_item2()
        } else {
            w::layout_item12()
        };
        let hi = if id == 2 {
            w::I2_HI_SWAPS
        } else {
            w::I12_HI_SWAPS
        };
        let mut lane = rnd(id, 0, "seam-data");
        let mut initial = vec![0u64; 633];
        for &q in l.pass.iter().chain(&l.r).chain(&l.y) {
            let mut x = [0; 8];
            lane.read(&mut x);
            initial[q as usize] = u64::from_le_bytes(x);
        }
        initial[l.r[0] as usize] = u64::MAX;
        initial[l.y[255] as usize] = 0;
        if id == 12 {
            initial[112] = 0x4697cd04b19ab30a;
        }
        assert_eq!(initial[627], 0);
        for (a, b) in hi {
            initial.swap(a as usize, b as usize);
        }
        assert_ne!(initial[627], 0);
        let execute = |spare| {
            let mode = w::WireMode::Hybrid633L;
            let (g, rec) = if id == 2 {
                w::wired_2_with_spare(mode, spare)
            } else {
                w::wired_12_with_spare(mode, spare)
            };
            let mut coins = rnd(id, 0, "seam-coins");
            let mut s = Simulator::new(633, 65536, &mut coins);
            s.qubits.copy_from_slice(&initial);
            let mut st = SimExecState::new();
            let mut ops = Vec::with_capacity(4096);
            let mut pos = 0;
            for end in [18, 18 + rec.core_ops, g.len()] {
                for part in g[pos..end].chunks(4096) {
                    ops.clear();
                    ops.extend(part.iter().map(|&r| super::row_to_op(r)));
                    s.apply_chunk(&mut st, ops.iter());
                }
                if end < g.len() {
                    assert_eq!(s.qubits[627], 0);
                }
                pos = end;
            }
            assert_eq!(s.qubits[627], initial[627]);
            (s.qubits.to_vec(), s.bits.to_vec(), s.phase)
        };
        let a = execute(false);
        let b = execute(true);
        assert!(a == b, "hybrid seam mismatch {id}");
        eprintln!("SEAM_OK id={id} shots=64 all633 coupled_phase all_bits entry_exit_q627");
    }
}
