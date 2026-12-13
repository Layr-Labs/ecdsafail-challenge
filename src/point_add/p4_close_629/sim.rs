#![allow(dead_code, unused)]
use super::tracker::{Row, NQ, NL, NIL};

#[inline(always)]
fn sim_exec(
    rows: &[Row],
    q: &mut [u64],
    b: &mut [u64],
    hcnt: &mut [u32],
    scope_init: &[u16],
    hs: u64,
) -> (u64, usize) {
    let mut stk: Vec<u64> = Vec::with_capacity(scope_init.len() + 8);
    let mut scope: u64 = !0u64;
    for &sb in scope_init {
        stk.push(scope);
        scope &= b[sb as usize];
    }
    let mut phase: u64 = 0;
    let mut nhmr = 0usize;
    let c_of = |bit: u16, sc: u64, bv: &[u64]| -> u64 {
        if bit == NIL { sc } else { sc & bv[bit as usize] }
    };
    for &r in rows {
        let (k, x, y, z) = (r[0], r[1] as usize, r[2], r[3]);
        match k {
            0 | 1 | 2 | 17 | 18 => {}
            13 => { q[z as usize] ^= q[x] & q[y as usize] & scope; }
            8 => { let c = c_of(z, scope, b); q[y as usize] ^= q[x] & c; }
            6 => { let c = c_of(y, scope, b); q[x] ^= c; }
            7 => { let c = c_of(y, scope, b); phase ^= q[x] & c; }
            9 => { let c = c_of(z, scope, b); phase ^= q[x] & q[y as usize] & c; }
            14 => { phase ^= q[x] & q[y as usize] & q[z as usize] & scope; }
            10 => {
                let yi = y as usize;
                let t = (q[x] ^ q[yi]) & scope;
                q[x] ^= t;
                q[yi] ^= t;
            }
            11 => { q[x] &= !scope; }
            12 => {
                nhmr += 1;
                let cnt = if y != NIL {
                    let c = hcnt[y as usize];
                    hcnt[y as usize] = c.wrapping_add(1);
                    c
                } else {
                    nhmr as u32
                };
                let mut zz = hs ^ ((y as u64) << 32) ^ (cnt as u64);
                zz = (zz ^ (zz >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                zz = (zz ^ (zz >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                let rv = zz ^ (zz >> 31);
                if y != NIL {
                    let yi = y as usize;
                    b[yi] = (b[yi] & !scope) ^ (rv & scope);
                }
                phase ^= q[x] & rv & scope;
                q[x] &= !scope;
            }
            3 => { let c = c_of(y, scope, b); b[x] ^= c; }
            4 => { let c = c_of(y, scope, b); b[x] &= !c; }
            5 => { let c = c_of(y, scope, b); b[x] |= c; }
            15 => { stk.push(scope); scope &= b[x]; }
            16 => { scope = stk.pop().expect("sim_phase scope stack underflow"); }
            _ => panic!("sim_phase unknown {}", k),
        }
    }
    (phase, nhmr)
}

pub fn sim_phase(rows: &[Row], seed: u64, scope_init: &[u16]) -> (Vec<u64>, Vec<u64>, u64, usize) {
    let mut sd = seed | 1;
    let mut next = || -> u64 {
        sd ^= sd << 13;
        sd ^= sd >> 7;
        sd ^= sd << 17;
        sd.wrapping_mul(0x2545F4914F6CDD1D)
    };
    let mut q: Vec<u64> = (0..NQ).map(|i| if i < NL { next() } else { 0 }).collect();
    let mut b: Vec<u64> = (0..65536).map(|_| next()).collect();
    b[768] = !0u64;
    let hs = next();
    let mut hcnt = vec![0u32; 65536];
    let (phase, nhmr) = sim_exec(rows, &mut q, &mut b, &mut hcnt, scope_init, hs);
    (q, b, phase, nhmr)
}

pub fn sim_with_init(rows: &[Row], q_init: &[u64], b_init: &[u64], scope_init: &[u16], hs: u64) -> (Vec<u64>, Vec<u64>, u64) {
    let mut q = q_init.to_vec();
    let mut b = b_init.to_vec();
    let mut hcnt = vec![0u32; 65536];
    let (phase, _) = sim_exec(rows, &mut q, &mut b, &mut hcnt, scope_init, hs);
    (q, b, phase)
}

pub fn sim_with_cbits(
    rows: &[Row],
    q_init: &[u64],
    b_init: &[u64],
    cbits: &[u16],
    b_out: &mut [u64],
    hcnt: &mut [u32],
    scope_init: &[u16],
    hs: u64,
) -> ([u64; NQ], u64) {
    let mut q = [0u64; NQ];
    q.copy_from_slice(&q_init[..NQ]);
    for &bi in cbits {
        let bu = bi as usize;
        b_out[bu] = b_init[bu];
        hcnt[bu] = 0;
    }
    let (phase, _) = sim_exec(rows, &mut q, b_out, hcnt, scope_init, hs);
    (q, phase)
}
