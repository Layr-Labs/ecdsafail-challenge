//! Upgraded `Q <= 624` (`max_q <= 623`, `C = 129`, `pass = 111`) Big-4 cores (`mul_128_mod_p` and
//! `div_128_mod_p`) imported verbatim from `Q = 640 v10p` (`Relay2n1` + `factor_limb` + 5-Horner
//! `BLOCK_HORNER` + `B4_01..B4_13` exact levers). Zero extra qubits, exact 0-failure, exact phase.

#![allow(dead_code)]

pub(crate) use super::Row;
pub(crate) const NONE: u16 = u16::MAX;

pub(crate) mod div_p0b;
pub(crate) mod relay;
pub(crate) mod ymask;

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

/// Exact in-place `y <- (y * r) mod p` on `layout_canonical_624()` (`max_q <= 623`).
pub fn emit_mul_624_q640(
    r: &[u16],
    y: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> Vec<Row> {
    let to_i32 = |ws: &[u16]| -> Vec<i32> { ws.iter().map(|&q| q as i32).collect() };
    ymask::emit_impl_624_cached(&to_i32(r), &to_i32(y), &to_i32(clean), &to_i32(pass), &[], bit0)
}

/// Exact in-place `y <- (y * r^{-1}) mod p` on `layout_canonical_624()` (`max_q <= 623`).
pub fn emit_div_624_q640(
    r: &[u16],
    y: &[u16],
    clean: &[u16],
    pass: &[u16],
    bit0: u16,
) -> Vec<Row> {
    let (b, _sc) = div_p0b::emit_div_624(r, y, clean, pass, bit0);
    b.rows
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::cuts;
    use crate::point_add::cuts_624_wire::layout_canonical_624;
    use crate::point_add::cuts_big4_wire::{BIT0_ITEM2, BIT0_ITEM4};
    use crate::point_add::row_to_op;
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use sha3::{digest::{ExtendableOutput, Update}, Shake256};

    fn secp_p() -> U256 {
        U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
    }

    fn mul_mod_p(a: U256, b: U256) -> U256 {
        let p = secp_p();
        let mut acc = U256::ZERO;
        let mut cur = a % p;
        for i in 0..256 {
            if b.bit(i) {
                let (s, ov) = acc.overflowing_add(cur);
                acc = if ov || s >= p { s.wrapping_sub(p) } else { s };
            }
            let (d, ov) = cur.overflowing_add(cur);
            cur = if ov || d >= p { d.wrapping_sub(p) } else { d };
        }
        acc
    }

    fn inv_mod_p(a: U256) -> U256 {
        let p = secp_p();
        let exp = p - U256::from(2u64);
        let mut res = U256::from(1u64);
        let mut base = a % p;
        for i in 0..256 {
            if exp.bit(i) {
                res = mul_mod_p(res, base);
            }
            base = mul_mod_p(base, base);
        }
        res
    }

    #[test]
    fn verify_big4_q640_624_unit() {
        let lay = layout_canonical_624();
        let p = secp_p();
        let mut state: u64 = 0x2026_1225_6280_1234;
        let mut next_u64 = || -> u64 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };

        let mut rs = Vec::with_capacity(64);
        let mut ys = Vec::with_capacity(64);
        for _ in 0..64 {
            let mut r = U256::from_limbs([next_u64(), next_u64(), 0, 0]);
            if r < U256::from(8u64) {
                r = U256::from(11u64);
            }
            let y = U256::from_limbs([next_u64(), next_u64(), next_u64(), next_u64()]) % p;
            rs.push(r);
            ys.push(y);
        }

        for &(label, is_div, bit0) in &[
            ("BIG4_Q640_MUL_624", false, BIT0_ITEM2),
            ("BIG4_Q640_DIV_624", true, BIT0_ITEM4),
        ] {
            let rows = if is_div {
                emit_div_624_q640(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0)
            } else {
                emit_mul_624_q640(&lay.r, &lay.y, &lay.clean, &lay.pass, bit0)
            };
            let cs = cuts::piece_stats(&rows);
            let max_q = cs.max_q.unwrap();
            assert!(max_q < 624, "{label}: max_q={max_q} >= 624");

            let mut h = Shake256::default();
            h.update(label.as_bytes());
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(624, 65_535, &mut xof);
            let mut exec = SimExecState::new();

            let mut init = vec![0u64; 624];
            for &pq in &lay.pass {
                init[pq as usize] = next_u64();
            }
            let mut want = init.clone();
            for lane in 0..64 {
                let m = 1u64 << lane;
                for (i, &q) in lay.r.iter().enumerate() {
                    if rs[lane].bit(i) {
                        init[q as usize] |= m;
                        want[q as usize] |= m;
                    }
                }
                let y_out = if is_div {
                    mul_mod_p(ys[lane], inv_mod_p(rs[lane]))
                } else {
                    mul_mod_p(ys[lane], rs[lane])
                };
                for (i, &q) in lay.y.iter().enumerate() {
                    if ys[lane].bit(i) {
                        init[q as usize] |= m;
                    }
                    if y_out.bit(i) {
                        want[q as usize] |= m;
                    }
                }
            }
            sim.qubits.copy_from_slice(&init);
            let mut buf = Vec::with_capacity(65_536);
            for chunk in rows.chunks(65_536) {
                buf.clear();
                for &r in chunk {
                    buf.push(row_to_op(r));
                }
                sim.apply_chunk(&mut exec, buf.iter());
            }
            let bad = sim.qubits.iter().zip(&want).fold(0u64, |acc, (a, e)| acc | (a ^ e));
            let dirty_bits: u64 = (bit0 as usize..bit0 as usize + 270)
                .filter(|&b| b < 65_535)
                .fold(0u64, |acc, b| acc | sim.bits[b]);
            eprintln!(
                "[M] {label}: ops={} ccx={} hmr={} max_q={} bad={bad:#x} phase={:#x} dirty_bits={dirty_bits:#x}",
                cs.ops, cs.ccx, cs.hmr, max_q, sim.phase
            );
            assert_eq!((bad, sim.phase), (0, 0), "{label} failed!");
        }
        eprintln!("BIG4_Q640_624_UNIT_64_64_PASS");
    }

}
