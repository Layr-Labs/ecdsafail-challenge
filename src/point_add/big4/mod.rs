//! Standalone 128-bit modular Mul (`y <- y * r mod p`) and Div (`y <- y / r mod p`)
//! inside `129` clean qubits (`Q = 623` canonical `pass = 110, C = 129`), adapted to `builder::B`.

#![allow(dead_code)]

pub type Row = [u16; 4];
pub const NONE: u16 = u16::MAX;

mod div_p0b;
pub(crate) mod relay;
mod ymask;

use crate::circuit::{BitId, QubitId};
use super::builder::B;

pub(crate) fn kg_schedule(k: usize) -> (std::rc::Rc<Vec<(usize, usize, usize)>>, (usize, usize)) {
    thread_local! {
        static CACHE: std::cell::RefCell<
            std::collections::HashMap<usize, (std::rc::Rc<Vec<(usize, usize, usize)>>, (usize, usize))>
        > = std::cell::RefCell::new(std::collections::HashMap::new());
    }
    CACHE.with(|c| {
        c.borrow_mut()
            .entry(k)
            .or_insert_with(|| {
                let mut marked = vec![false; k + 1];
                marked[0] = true;
                let mut ops: Vec<(usize, usize, usize)> = Vec::new();
                loop {
                    let mut pick = usize::MAX;
                    for t in (0..=k).rev() {
                        if marked[t] {
                            let cnt = (t + 1..=k).filter(|&i| !marked[i]).count();
                            if cnt >= 2 {
                                pick = t;
                                break;
                            }
                        }
                    }
                    if pick == usize::MAX {
                        break;
                    }
                    let mut un = (pick + 1..=k).filter(|&i| !marked[i]);
                    let (x, y) = (un.next().unwrap(), un.next().unwrap());
                    ops.push((pick, x, y));
                    marked[pick] = false;
                    marked[x] = true;
                    marked[y] = true;
                }
                let rest: Vec<usize> = (0..=k).filter(|&i| !marked[i]).collect();
                assert_eq!(rest.len(), 2, "mcx_kg schedule");
                (std::rc::Rc::new(ops), (rest[0], rest[1]))
            })
            .clone()
    })
}

/// Replay literal `Row` gates directly into `builder::B`, remapping logical wires `0..phys.len()`
/// onto physical `QubitId`s in `phys` and private bits `[bit0..bit0+n_bits)` onto fresh `B` bits.
fn replay_rows_mapped(b: &mut B, rows: &[Row], phys: &[QubitId], bit0: u16, n_bits: usize) {
    let bits: Vec<BitId> = b.fresh_bits(n_bits);
    let map_bit = |raw_b: u16| -> BitId {
        assert!(
            raw_b >= bit0 && ((raw_b - bit0) as usize) < n_bits,
            "big4 private bit {raw_b} outside [{bit0}..{})",
            bit0 as usize + n_bits
        );
        bits[(raw_b - bit0) as usize]
    };
    let map_q = |q: u16| -> QubitId { phys[q as usize] };
    for &[kind, x, y, z] in rows {
        match kind {
            6 => {
                assert_eq!(y, NONE);
                b.x(map_q(x));
            }
            7 => {
                if y == NONE {
                    b.z(map_q(x));
                } else {
                    b.z_if(map_q(x), map_bit(y));
                }
            }
            8 => {
                assert_eq!(z, NONE);
                b.cx(map_q(x), map_q(y));
            }
            9 => {
                if z == NONE {
                    b.cz(map_q(x), map_q(y));
                } else {
                    b.cz_if(map_q(x), map_q(y), map_bit(z));
                }
            }
            12 => {
                b.hmr_to(map_q(x), map_bit(y));
            }
            13 => {
                b.ccx(map_q(x), map_q(y), map_q(z));
            }
            other => panic!("unexpected big4 row kind {other}"),
        }
    }
}

/// Exact in-place `y <- (y * r) mod p` for `128`-bit `r`, `256`-bit `y`, `>= 129` clean qubits
/// (using up to 2 extra clean wires `clean[129..131]` as walk cache & MCX spare!),
/// and `>= 110` dirty passenger qubits. Zero phase, zero dirty ancillas.
pub fn mul_128_mod_p(
    b: &mut B,
    r: &[QubitId],
    y: &[QubitId],
    clean: &[QubitId],
    pass: &[QubitId],
) {
    assert_eq!(r.len(), 128);
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 129, "mul_128_mod_p needs >= 129 clean wires, got {}", clean.len());
    assert!(pass.len() >= 110, "mul_128_mod_p needs >= 110 pass wires, got {}", pass.len());
    let n_cache = (clean.len() - 129).min(2);
    let mut phys: Vec<QubitId> = Vec::with_capacity(623 + n_cache);
    phys.extend_from_slice(r);
    phys.extend_from_slice(y);
    phys.extend_from_slice(&clean[..129]);
    phys.extend_from_slice(&pass[..110]);
    phys.extend_from_slice(&clean[129..129 + n_cache]);
    let r_i: Vec<i32> = (0..128).collect();
    let y_i: Vec<i32> = (128..384).collect();
    let c_i: Vec<i32> = (384..513).collect();
    let p_i: Vec<i32> = (513..623).collect();
    let ec_i: Vec<i32> = (623..623 + n_cache as i32).collect();
    let bit0 = 1000u16;
    let rows = ymask::emit_impl_624_cached(&r_i, &y_i, &c_i, &p_i, &ec_i, bit0);
    replay_rows_mapped(b, &rows, &phys, bit0, 270);
}

/// Exact in-place `y <- (y * r^{-1}) mod p` for `128`-bit `r`, `256`-bit `y`, `>= 129` clean qubits
/// (using up to 2 extra clean wires `clean[129..131]` as walk cache & MCX spare!),
/// and `>= 110` dirty passenger qubits. Zero phase, zero dirty ancillas.
pub fn div_128_mod_p(
    b: &mut B,
    r: &[QubitId],
    y: &[QubitId],
    clean: &[QubitId],
    pass: &[QubitId],
) {
    assert_eq!(r.len(), 128);
    assert_eq!(y.len(), 256);
    assert!(clean.len() >= 129, "div_128_mod_p needs >= 129 clean wires, got {}", clean.len());
    assert!(pass.len() >= 110, "div_128_mod_p needs >= 110 pass wires, got {}", pass.len());
    let n_cache = (clean.len() - 129).min(2);
    let mut phys: Vec<QubitId> = Vec::with_capacity(623 + n_cache);
    phys.extend_from_slice(r);
    phys.extend_from_slice(y);
    phys.extend_from_slice(&clean[..129]);
    phys.extend_from_slice(&pass[..110]);
    phys.extend_from_slice(&clean[129..129 + n_cache]);
    let r_u: Vec<u16> = (0..128).collect();
    let y_u: Vec<u16> = (128..384).collect();
    let c_u: Vec<u16> = (384..513).collect();
    let p_u: Vec<u16> = (513..623).collect();
    let ec_u: Vec<u16> = (623..623 + n_cache as u16).collect();
    let bit0 = 1000u16;
    let (db, _sc) = div_p0b::emit_div_624_cached(&r_u, &y_u, &c_u, &p_u, &ec_u, bit0);
    replay_rows_mapped(b, &db.rows, &phys, bit0, 140);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::frogdrop_sched::{p, N};
    use crate::point_add::tests_frogdrop::{run, Rng};
    fn put_n(w: &mut [u64], reg: &[QubitId], lane: usize, val: N) { for (i, q) in reg.iter().enumerate() { if val.bit(i) { w[q.0 as usize] |= 1u64 << lane; } else { w[q.0 as usize] &= !(1u64 << lane); } } }

    fn mul_mod_p(a: N, b: N) -> N {
        let pp = p();
        let mut acc = N::ZERO;
        let mut cur = a % pp;
        for i in 0..256 {
            if b.bit(i) {
                acc = (acc + cur) % pp;
            }
            cur = (cur + cur) % pp;
        }
        acc
    }

    fn inv_mod_p(a: N) -> N {
        let pp = p();
        let exp = pp - N::from(2);
        let mut res = N::from(1);
        let mut base = a % pp;
        for i in 0..256 {
            if exp.bit(i) {
                res = mul_mod_p(res, base);
            }
            base = mul_mod_p(base, base);
        }
        res
    }

    #[test]
    fn big4_mul_div_623_cert() {
        let pp = p();
        let mut rng = Rng::new(20261221);
        let mut rs = Vec::with_capacity(64);
        let mut ys = Vec::with_capacity(64);
        for _ in 0..64 {
            let mut r = rng.below(128);
            if r < N::from(4) {
                r = N::from(5);
            }
            let y = rng.below(256) % pp;
            rs.push(r);
            ys.push(y);
        }

        for n_cache in [0usize, 2usize] {
            for is_div in [false, true] {
                let mut b = B::new();
                let r_q = b.alloc_n(128);
                let y_q = b.alloc_n(256);
                let clean_q = b.alloc_n(129 + n_cache);
                let pass_q = b.alloc_n(110);
                let expect_pk = 623 + n_cache;
                assert_eq!(b.peak as usize, expect_pk);
                if is_div {
                    div_128_mod_p(&mut b, &r_q, &y_q, &clean_q, &pass_q);
                } else {
                    mul_128_mod_p(&mut b, &r_q, &y_q, &clean_q, &pass_q);
                }
                b.flush_dependency();
                let raw_ops = b.ops.len();
                let raw_tof = b.tof;
                let raw_pk = b.peak as usize;
                assert_eq!(raw_pk, expect_pk);

                // Verify 64/64 exact value, clean ancillas, 0 phase, untouched pass!
                let mut init = vec![0u64; expect_pk];
                for &pq in &pass_q {
                    init[pq.0 as usize] = rng.next();
                }
                let mut want = init.clone();
                for lane in 0..64 {
                    put_n(&mut init, &r_q, lane, rs[lane]);
                    put_n(&mut init, &y_q, lane, ys[lane]);
                    put_n(&mut want, &r_q, lane, rs[lane]);
                    let y_out = if is_div {
                        mul_mod_p(ys[lane], inv_mod_p(rs[lane]))
                    } else {
                        mul_mod_p(ys[lane], rs[lane])
                    };
                    put_n(&mut want, &y_q, lane, y_out);
                }
                let sim = run(&b.ops, expect_pk, &|w| w.copy_from_slice(&init));
                let bad = sim.q.iter().zip(&want).fold(0u64, |acc, (a, e)| acc | (a ^ e));
                eprintln!(
                    "[M] BIG4 {} (cache={n_cache}) 64/64: peak={} raw_ops={} raw_tof={} bad={bad:#x} phase={:#x}",
                    if is_div { "DIV_128" } else { "MUL_128" },
                    raw_pk,
                    raw_ops,
                    raw_tof,
                    sim.phase
                );
                assert_eq!((bad, sim.phase), (0, 0), "big4 {} cache={n_cache} failed!", if is_div { "DIV" } else { "MUL" });
            }
        }
    }

    #[test]
    fn big4_stage_prof() {
        let _r_i: Vec<i32> = (0..128).collect();
        let _y_i: Vec<i32> = (128..384).collect();
        let _c_i: Vec<i32> = (384..513).collect();
        let _p_i: Vec<i32> = (513..623).collect();
        let r_u: Vec<u16> = (0..128).collect();
        let y_u: Vec<u16> = (128..384).collect();
        let c_u: Vec<u16> = (384..513).collect();
        let p_u: Vec<u16> = (513..623).collect();
        let (db, sc) = div_p0b::emit_div_624(&r_u, &y_u, &c_u, &p_u, 1000);
        let mut tot = 0usize;
        for (name, ops, ccx) in &sc.stages {
            tot += ccx;
            eprintln!("  DIV_STAGE {:22} ops={:10} ccx={:10}", name, ops, ccx);
        }
        eprintln!("  DIV_TOTAL ccx={} rows={}", tot, db.rows.len());

        // Profile Relay2n1 with 0, 1, 2 cache wires and sec_counts!
        let l_i: Vec<i32> = (0..128).collect();
        let r_i: Vec<i32> = (128..257).collect();
        let loan_i: Vec<i32> = (260..516).collect();
        for &(all_gcd, no_pre, has_sig, n_cache) in &[
            (false, true, false, 0usize),
            (false, false, true, 0usize),
            (false, false, true, 2usize),
            (true, false, true, 0usize),
            (true, false, true, 1usize),
            (true, false, true, 2usize),
        ] {
            let cache_i: Vec<i32> = (258..258 + n_cache as i32).collect();
            let cfg = relay::Relay2n1Cfg {
                n: 128,
                l: l_i.clone(),
                r: r_i.clone(),
                loan: loan_i.clone(),
                sign: if has_sig { Some(257) } else { None },
                back: false,
                all_gcd,
                no_prelude: no_pre,
            };
            let mut sc = [(0usize, 0usize); 10];
            let mut ccx = 0usize;
            let mut tot_ops = 0usize;
            relay::emit_2n1_profiled(&cfg, &cache_i, Some(&mut sc), |kind, _, _, _| {
                tot_ops += 1;
                if kind == 2 { ccx += 1; }
            }).unwrap();
            eprintln!("[M] RELAY2N1 ag={all_gcd} np={no_pre} sg={has_sig} c={n_cache}: ops={tot_ops} ccx={ccx}");
            for (s, &(so, st)) in sc.iter().enumerate() {
                if st > 0 { eprintln!("    sec[{s}]: ops={so:10} ccx={st:10}"); }
            }
        }
        return;

        // Check turbo_post on MUL and DIV!
        for is_div in [false, true] {
            let mut b = B::new();
            let rq = b.alloc_n(128);
            let yq = b.alloc_n(256);
            let cq = b.alloc_n(129);
            let pq = b.alloc_n(110);
            b.declare_qubits(0, &rq);
            b.declare_qubits(1, &yq);
            b.declare_qubits(2, &pq);
            if is_div { div_128_mod_p(&mut b, &rq, &yq, &cq, &pq); }
            else { mul_128_mod_p(&mut b, &rq, &yq, &cq, &pq); }
            b.flush_dependency();
            let raw_t = b.tof;
            let raw_ops = b.ops.len();
            let post = crate::point_add::turbo_post::apply(b.ops, crate::point_add::NONCE);
            let mut post_t = 0u64;
            let mut post_hmr = 0u64;
            for op in &post {
                match op.kind {
                    crate::circuit::OperationType::CCX | crate::circuit::OperationType::CCZ => post_t += 1,
                    crate::circuit::OperationType::Hmr => post_hmr += 1,
                    _ => {}
                }
            }
            eprintln!("  BIG4_TURBO {} raw_ops={} raw_T={} -> post_ops={} post_T={} post_hmr={}",
                if is_div { "DIV" } else { "MUL" }, raw_ops, raw_t, post.len(), post_t, post_hmr);
        }
    }
}
