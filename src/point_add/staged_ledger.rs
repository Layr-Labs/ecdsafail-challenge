//! Standalone pre-postpass product census. Run with --nocapture.
use super::builder::B;
use crate::circuit::{OperationType, NO_BIT};
use std::cell::Cell;
use std::rc::Rc;

/// Independently count the physical stream and compare it to the builder.
/// Each condition encountered by these kernels is one fair HMR outcome.
fn price(name: &str, work: usize, base: u64, kernel: impl FnOnce(&mut B)) {
    let mut b = B::new();
    b.peep = false;
    let counts = Rc::new(Cell::new((0u64, 0u64, false, NO_BIT)));
    let copy = Rc::clone(&counts);
    b.op_sink = Some(Box::new(move |op| {
        let (mut total, mut cond, mut gated, mut last) = copy.get();
        match op.kind {
            OperationType::PushCondition => {
                assert!(!gated);
                assert_ne!(last, NO_BIT);
                assert_eq!(last, op.c_condition);
                gated = true;
            }
            OperationType::PopCondition => {
                assert!(gated);
                gated = false;
            }
            OperationType::Hmr => last = op.c_target,
            OperationType::CCX | OperationType::CCZ => {
                assert_eq!(op.c_condition, NO_BIT);
                total += 1;
                cond += u64::from(gated);
            }
            _ => {}
        }
        copy.set((total, cond, gated, last));
    }));
    kernel(&mut b);
    b.flush_dependency();
    let (total, cond, gated, _) = counts.get();
    assert_eq!((total, cond, gated), (b.tof, b.map_conditional_tof, false));
    assert_eq!(b.live, base);
    assert_eq!(b.peak, base + work as u64);
    assert!(total > 0);
    let budget = if base == 515 { work - 256 } else { work };
    eprintln!(
        "PRODUCT {name:12} budget={budget:3} scratch={work:3} peak={} emit={total:6} cond={cond:5} expected={:.1}",
        b.peak,
        (2 * total - cond) as f64 / 2.0
    );
}

#[test]
fn product_repair_ledger() {
    use super::lehmer_pl::{lehmer_q_cap, repair_product, set_lehmer_q_cap};
    let old = lehmer_q_cap();
    let widths = std::env::var("PRODUCT_WORK").unwrap_or_else(|_| "24,67,79,129,169".into());
    for work in widths.split(',').map(|v| v.parse::<usize>().unwrap()) {
        set_lehmer_q_cap(771 + work);
        price("replace", work + 256, 515, |b| {
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            let _ = b.alloc_n(3);
            super::lehmer_pl::replace_by_product(b, &x, &y);
        });
        for signed in [false, true] {
            price(
                if signed { "repair.sign" } else { "repair" },
                work + 256,
                515,
                |b| {
                    let x = b.alloc_n(256);
                    let y = b.alloc_n(256);
                    let flags = b.alloc_n(3);
                    let mask = b.fresh_bits(256);
                    repair_product(b, &x, &y, &mask, signed.then_some((flags[0], flags[1])));
                },
            );
        }
    }
    set_lehmer_q_cap(old);
}

/// Verify the phase left for the *later* repair, including the old y
/// contribution from each individual digit before that wire is reused.
#[test]
fn product_consume_phase() {
    use super::frogdrop_sched::{p, N};
    use super::lehmer_pl::{lehmer_q_cap, replace_by_product, set_lehmer_q_cap};
    use super::tests_frogdrop::Rng;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};
    let old = lehmer_q_cap();
    let mut rng = Rng::new(0xdead_9a43);
    let mut shake = sha3::Shake256::default();
    shake.update(b"product_consume_phase");
    let mut xof = shake.finalize_xof();
    let prime = p();
    let one = N::from(1);
    let y3 = N::from_str_radix(
        "f0dd0e717692128c6f6661bb56471526a25ff6d322da7046463800a154560954",
        16,
    )
    .unwrap();
    for work in (4..=79).chain([100, 129, 150, 169, 256, 400]) {
        set_lehmer_q_cap(771 + work);
        let mut b = B::new();
        let x = b.alloc_n(256);
        let y = b.alloc_n(256);
        let flags = b.alloc_n(3);
        let mask = replace_by_product(&mut b, &x, &y);
        b.flush_dependency();
        assert_eq!(b.live, 515);
        assert!(b.peak <= (771 + work) as u64);
        let mut sim = Simulator::new(b.width() as usize, b.bits_end() as usize, &mut xof);
        for q in flags {
            sim.qubits[q.0 as usize] = rng.next();
        }
        let mut reference = [0u64; 256];
        for lane in 0..64 {
            let corners = [
                N::ZERO,
                one,
                prime - one,
                prime - N::from(2),
                one << 255,
                y3,
            ];
            let (a, d) = if lane < 36 {
                (corners[lane / 6], corners[lane % 6])
            } else {
                (rng.below(256) % prime, rng.below(256) % prime)
            };
            let mut z = N::ZERO;
            for i in (0..256).rev() {
                z = (z + z + if d.bit(i) { a } else { N::ZERO }) % prime;
            }
            for i in 0..256 {
                sim.qubits[x[i].0 as usize] |= u64::from(a.bit(i)) << lane;
                sim.qubits[y[i].0 as usize] |= u64::from(d.bit(i)) << lane;
                reference[i] |= u64::from(z.bit(i)) << lane;
            }
        }
        let mut expected = sim.qubits.clone();
        sim.apply_iter(b.ops.iter());
        let mut phase = 0;
        for (i, q) in y.iter().enumerate() {
            phase ^= expected[q.0 as usize] & sim.bits[mask[i].0 as usize];
            expected[q.0 as usize] = reference[i];
        }
        assert_eq!(
            sim.phase,
            phase,
            "phase work={work}, diff={:#x}",
            sim.phase ^ phase
        );
        for (i, (&want, &got)) in expected.iter().zip(&sim.qubits).enumerate() {
            assert_eq!(want, got, "wire {i}, work={work} diff={:#x}", want ^ got);
        }
    }
    set_lehmer_q_cap(old);
}

/// Select the V4 schedule once. Physical operation counts for each
/// cumulative step use identical precision, column boundaries and cap.
#[test]
#[ignore]
fn staged_product_ablation() {
    use super::builder::ProductOptions;
    use super::lehmer_pl::*;
    let cap = lehmer_q_cap();
    set_lehmer_outer_q_cap(cap);
    assert!(staged_v4());
    assert_eq!(lehmer_w0_max(), 26);
    let sched = inv_sched_for_cap(cap);
    set_lehmer_q_cap(cap);
    eprintln!(
        "SCHED {cap} {:?}",
        sched.iter().map(|c| c.b_step).collect::<Vec<_>>()
    );
    for (name, cofactor, ordinary, joint, loans) in [
        ("base", false, false, false, false),
        ("cofactor", true, false, false, false),
        ("ordinary", true, true, false, false),
        ("joint", true, true, true, false),
        ("loans", true, true, true, true),
    ] {
        let mut b = B::new();
        b.products = ProductOptions {
            cofactor,
            ordinary,
            joint,
            loans,
        };
        b.count_only = true;
        b.peep = false;
        point_add_lehmer_pair(&mut b, &[], &sched);
        b.flush_dependency();
        assert_eq!((b.width(), b.peak), (cap as u64, cap as u64));
        eprintln!(
            "MEASURE {cap} {name} {} {} {:.1}",
            b.tof,
            b.map_conditional_tof,
            b.tof as f64 - b.map_conditional_tof as f64 / 2.
        );
    }
}
