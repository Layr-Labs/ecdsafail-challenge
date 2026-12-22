//! Sampled census of the CCX and CCZ gates of the final stream, and a priced cut of the gates that never fire in it.
//!
//! The census runs the stream on random secp256k1 input pairs, 64 shots in each word, with random measurement
//! results. For each CCX and CCZ it counts the executed shots, the shots where the gate fires, and the shots where
//! each two-qubit downgrade (CX or CZ) gives a different result. A gate whose best option never fires is a candidate.
//!
//! The cut is approximate. Each cut gate adds failures at the rate of its rare event. The candidates go in the
//! sequence of their independence rate (the product of the control rates). The Good-Turing estimate (the gates that
//! fire on exactly one census shot, below the same rate) gives the price, and the cut stops at BUDGET. A check on
//! new shots counts the shots that the cut changes (`HEO_PHASE r1_census`, `check_hit_ok`).
//! The memory note is `memory/post-pass.md`.

use crate::circuit::{analyze_ops, Op, OperationType as K, QubitId, QubitOrBit, NO_BIT, NO_QUBIT};
use alloy_primitives::U256;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Words of 64 shots in one census block.
const WB: usize = 64;
/// Census blocks. The census has 64 * WB * BLOCKS shots.
const BLOCKS: usize = 1024;
/// Blocks of the check on new shots.
const VBLOCKS: usize = 64;
/// Expected failing shots for each 9,024-shot evaluation that the cut can add (Good-Turing estimate).
const BUDGET: f64 = 0.05;
/// Shots in one official evaluation.
const EVAL_SHOTS: f64 = 9024.0;
const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Cop {
    k: u8,
    t: u32,
    c1: u32,
    c2: u32,
    cb: u32,
    tb: u32,
    z1: u32,
    z2: u32,
    g: u32,
}

#[derive(Clone, Copy, Default)]
struct GStat {
    exec: u32,
    fire: u32,
    /// CCZ only: the shots where the pairs (t, c1), (t, c2) and (c1, c2) are 1.
    pair: [u32; 3],
    /// The shots where t, c1 and c2 are 1.
    one: [u32; 3],
}

struct Prep {
    cops: Vec<Cop>,
    gates: Vec<u32>,
    nq: usize,
    nslots: usize,
    regs: Vec<Vec<(bool, u32)>>,
}

fn prep(ops: &[Op]) -> Prep {
    let (nq, nb, _, regs0) = analyze_ops(ops.iter());
    let (nq, nb) = (nq as usize, nb as usize);
    let mut last = vec![0usize; nb];
    for (i, o) in ops.iter().enumerate() {
        for b in [o.c_target, o.c_condition] {
            if b != NO_BIT { last[b.0 as usize] = i; }
        }
    }
    let mut slot = vec![NONE; nb];
    let mut free: Vec<u32> = Vec::new();
    let mut nslots = 0u32;
    let mut regs = Vec::with_capacity(regs0.len());
    for r in &regs0 {
        let mut v = Vec::with_capacity(r.len());
        for x in r {
            match *x {
                QubitOrBit::Qubit(q) => v.push((true, q.0 as u32)),
                QubitOrBit::Bit(b) => {
                    let bi = b.0 as usize;
                    if slot[bi] == NONE { slot[bi] = nslots; nslots += 1; }
                    last[bi] = usize::MAX;
                    v.push((false, slot[bi]));
                }
            }
        }
        regs.push(v);
    }
    let dq = nq as u32;
    let q = |x: QubitId| if x == NO_QUBIT { dq } else { x.0 as u32 };
    let mut cops = Vec::with_capacity(ops.len());
    let mut gates = Vec::new();
    for (i, o) in ops.iter().enumerate() {
        let (mut z, mut s) = ([NONE; 2], [NONE; 2]);
        for (j, b) in [o.c_condition, o.c_target].into_iter().enumerate() {
            if b == NO_BIT { continue; }
            let bi = b.0 as usize;
            if slot[bi] == NONE {
                let sl = match free.pop() { Some(f) => f, None => { nslots += 1; nslots - 1 } };
                slot[bi] = sl;
                z[j] = sl;
            }
            s[j] = slot[bi];
        }
        let k = match o.kind {
            K::X => 1,
            K::CX => 2,
            K::CCX => 3,
            K::Swap => 4,
            K::R => 5,
            K::Hmr => 6,
            K::BitInvert => 7,
            K::BitStore0 => 8,
            K::BitStore1 => 9,
            K::PushCondition => 10,
            K::PopCondition => 11,
            K::CCZ => 12,
            K::Z => 13,
            K::CZ => 14,
            K::Neg => 15,
            _ => 0,
        };
        let g = if k == 3 || k == 12 { gates.push(i as u32); (gates.len() - 1) as u32 } else { NONE };
        cops.push(Cop { k, t: q(o.q_target), c1: q(o.q_control1), c2: q(o.q_control2), cb: s[0], tb: s[1], z1: z[0], z2: z[1], g });
        for b in [o.c_condition, o.c_target] {
            if b == NO_BIT { continue; }
            let bi = b.0 as usize;
            if last[bi] == i && slot[bi] != NONE { free.push(slot[bi]); slot[bi] = NONE; }
        }
    }
    Prep { cops, gates, nq, nslots: nslots as usize, regs }
}

#[inline]
fn sm(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn curve() -> crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve {
    let hx = |h: &str| U256::from_str_radix(h, 16).unwrap();
    crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve {
        modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
        a: U256::from(0u8),
        b: U256::from(7u8),
        gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
        gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
        order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
    }
}

/// Writes 64 * WB random input pairs (target, offset) into the registers and returns the expected sums. The points
/// walk from a random start by a random step, so that each point costs one affine addition.
fn load_inputs(p: &Prep, rng: &mut u64, qs: &mut [[u64; WB]], bs: &mut [[u64; WB]]) -> Vec<(U256, U256)> {
    let c = curve();
    let rnd = |s: &mut u64| U256::from_limbs([sm(s), sm(s), sm(s), sm(s)]);
    let mut t = c.mul(c.gx, c.gy, rnd(&mut *rng));
    let mut o = c.mul(c.gx, c.gy, rnd(&mut *rng));
    let st = c.mul(c.gx, c.gy, rnd(&mut *rng));
    let so = c.mul(c.gx, c.gy, rnd(&mut *rng));
    let mut exp = Vec::with_capacity(64 * WB);
    for shot in 0..64 * WB {
        t = c.add(t.0, t.1, st.0, st.1);
        o = c.add(o.0, o.1, so.0, so.1);
        exp.push(c.add(t.0, t.1, o.0, o.1));
        let (w, lane) = (shot / 64, shot % 64);
        for (r, v) in [t.0, t.1, o.0, o.1].into_iter().enumerate() {
            let limbs = v.as_limbs();
            for (i, &(isq, idx)) in p.regs[r].iter().enumerate().take(256) {
                if (limbs[i / 64] >> (i % 64)) & 1 == 1 {
                    if isq { qs[idx as usize][w] |= 1 << lane; } else { bs[idx as usize][w] |= 1 << lane; }
                }
            }
        }
    }
    exp
}

/// Counts of one census block: classical mismatch shots, phase garbage words, shots where a cut gate changes the
/// state, and the shots of these that have no classical mismatch.
#[derive(Clone, Copy, Default)]
struct Tally {
    mism: u64,
    phase: u64,
    hit: u64,
    hit_ok: u64,
}

/// Runs one block of 64 * WB shots. It adds the gate counts to st. When cut is not empty, it holds the option of
/// each gate (0: kept, 1: deleted, 2 to 4: the CX or CZ of options), and the tally counts the shots that the cut
/// changes.
fn run_block(p: &Prep, block: u64, st: &mut [GStat], cut: &[u8]) -> Tally {
    let mut qs = vec![[0u64; WB]; p.nq + 1];
    let mut bs = vec![[0u64; WB]; p.nslots.max(1)];
    let mut rng = 0x5EED_C0DE_0000_0000u64 ^ block.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    let exp = load_inputs(p, &mut rng, &mut qs, &mut bs);
    let mut base = [!0u64; WB];
    let mut stack: Vec<[u64; WB]> = Vec::new();
    let mut eff = [0u64; WB];
    let mut phase = [0u64; WB];
    let mut hit = [0u64; WB];
    for c in &p.cops {
        if c.z1 != NONE { bs[c.z1 as usize] = [0; WB]; }
        if c.z2 != NONE { bs[c.z2 as usize] = [0; WB]; }
        match c.k {
            0 => continue,
            10 => {
                stack.push(base);
                let b = &bs[c.cb as usize];
                for w in 0..WB { base[w] &= b[w]; }
                continue;
            }
            11 => {
                if let Some(v) = stack.pop() { base = v; }
                continue;
            }
            _ => {}
        }
        if c.cb != NONE {
            let b = &bs[c.cb as usize];
            for w in 0..WB { eff[w] = base[w] & b[w]; }
        } else {
            eff = base;
        }
        let (t, c1, c2) = (c.t as usize, c.c1 as usize, c.c2 as usize);
        match c.k {
            1 => { let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w]; } }
            2 => { let a = qs[c1]; let x = &mut qs[t]; for w in 0..WB { x[w] ^= eff[w] & a[w]; } }
            3 => {
                let (a, b) = (qs[c1], qs[c2]);
                let opt = cut.get(c.g as usize).copied().unwrap_or(0);
                let (mut ex, mut fi, mut o1, mut o2) = (0u32, 0u32, 0u32, 0u32);
                let x = &mut qs[t];
                for w in 0..WB {
                    let e = eff[w];
                    let (u, v) = (e & a[w], e & b[w]);
                    let f = u & v;
                    x[w] ^= f;
                    ex += e.count_ones();
                    fi += f.count_ones();
                    o1 += u.count_ones();
                    o2 += v.count_ones();
                    hit[w] |= match opt { 1 => f, 2 => u & !v, 3 => v & !u, _ => 0 };
                }
                let s = &mut st[c.g as usize];
                s.exec += ex;
                s.fire += fi;
                s.one[1] += o1;
                s.one[2] += o2;
            }
            12 => {
                let (a, b, d) = (qs[t], qs[c1], qs[c2]);
                let opt = cut.get(c.g as usize).copied().unwrap_or(0);
                let mut n = [0u32; 8];
                for w in 0..WB {
                    let e = eff[w];
                    let (ea, eb, ed) = (e & a[w], e & b[w], e & d[w]);
                    let f = ea & eb & d[w];
                    phase[w] ^= f;
                    n[0] += e.count_ones();
                    n[1] += f.count_ones();
                    n[2] += (ea & b[w]).count_ones();
                    n[3] += (ea & d[w]).count_ones();
                    n[4] += (eb & d[w]).count_ones();
                    n[5] += ea.count_ones();
                    n[6] += eb.count_ones();
                    n[7] += ed.count_ones();
                    hit[w] |= match opt { 1 => f, 2 => ea & b[w] & !d[w], 3 => ea & d[w] & !b[w], 4 => eb & d[w] & !a[w], _ => 0 };
                }
                let s = &mut st[c.g as usize];
                s.exec += n[0];
                s.fire += n[1];
                for j in 0..3 { s.pair[j] += n[2 + j]; s.one[j] += n[5 + j]; }
            }
            4 => {
                let (a, b) = (qs[c1], qs[t]);
                let (mut na, mut nb) = (a, b);
                for w in 0..WB { let m = eff[w] & (a[w] ^ b[w]); na[w] ^= m; nb[w] ^= m; }
                qs[c1] = na;
                qs[t] = nb;
            }
            5 | 6 => {
                let x = &mut qs[t];
                for w in 0..WB {
                    let r = sm(&mut rng);
                    phase[w] ^= x[w] & r & eff[w];
                    x[w] &= !eff[w];
                    if c.k == 6 && c.tb != NONE {
                        let b = &mut bs[c.tb as usize][w];
                        *b = (*b & !eff[w]) ^ (r & eff[w]);
                    }
                }
            }
            7 => { let b = &mut bs[c.tb as usize]; for w in 0..WB { b[w] ^= eff[w]; } }
            8 => { let b = &mut bs[c.tb as usize]; for w in 0..WB { b[w] &= !eff[w]; } }
            9 => { let b = &mut bs[c.tb as usize]; for w in 0..WB { b[w] |= eff[w]; } }
            13 => { let a = &qs[t]; for w in 0..WB { phase[w] ^= eff[w] & a[w]; } }
            14 => { let (a, b) = (&qs[t], &qs[c1]); for w in 0..WB { phase[w] ^= eff[w] & a[w] & b[w]; } }
            15 => { for w in 0..WB { phase[w] ^= eff[w]; } }
            _ => {}
        }
    }
    let mut bad = [0u64; WB];
    for (r, reg) in p.regs.iter().take(2).enumerate() {
        for (i, &(isq, idx)) in reg.iter().enumerate().take(256) {
            let got = if isq { &qs[idx as usize] } else { &bs[idx as usize] };
            for w in 0..WB {
                let mut want = 0u64;
                for lane in 0..64 {
                    let v = if r == 0 { exp[64 * w + lane].0 } else { exp[64 * w + lane].1 };
                    want |= (v.as_limbs()[i / 64] >> (i % 64) & 1) << lane;
                }
                bad[w] |= got[w] ^ want;
            }
        }
    }
    let mut tl = Tally::default();
    for w in 0..WB {
        tl.mism += bad[w].count_ones() as u64;
        tl.phase += (phase[w] != 0) as u64;
        tl.hit += hit[w].count_ones() as u64;
        tl.hit_ok += (hit[w] & !bad[w]).count_ones() as u64;
    }
    tl
}

/// The options of one gate: (rare count, independence estimate of the rare count, replacement). The estimate
/// adds one to each control count, so that a control that never is 1 still gives a rank. The replacement
/// is None for a deletion, or the two qubits (target or first, control) of the CX or CZ.
fn options(o: &Op, s: &GStat) -> Vec<(u32, f64, Option<(QubitId, QubitId)>)> {
    let ex = s.exec as f64 + 2.0;
    let [na, nb, nc] = s.one.map(|v| v as f64 + 1.0);
    let [za, zb, zc] = s.one.map(|v| (s.exec - v) as f64 + 1.0);
    if o.kind == K::CCX {
        vec![
            (s.fire, nb * nc / ex, None),
            (s.one[1] - s.fire, nb * zc / ex, Some((o.q_target, o.q_control1))),
            (s.one[2] - s.fire, nc * zb / ex, Some((o.q_target, o.q_control2))),
        ]
    } else {
        let e2 = ex * ex;
        vec![
            (s.fire, na * nb * nc / e2, None),
            (s.pair[0] - s.fire, na * nb * zc / e2, Some((o.q_target, o.q_control1))),
            (s.pair[1] - s.fire, na * nc * zb / e2, Some((o.q_target, o.q_control2))),
            (s.pair[2] - s.fire, nb * nc * za / e2, Some((o.q_control1, o.q_control2))),
        ]
    }
}

fn add(a: &mut GStat, b: &GStat) {
    a.exec += b.exec;
    a.fire += b.fire;
    for j in 0..3 { a.pair[j] += b.pair[j]; a.one[j] += b.one[j]; }
}

/// The option of a gate with the fewest census firings (ties to the lowest independence estimate):
/// (option index, firings, independence rate for each shot).
fn best(o: &Op, s: &GStat, shots: f64) -> (usize, u32, f64) {
    let opts = options(o, s);
    let mut b = 0;
    for (j, x) in opts.iter().enumerate() {
        if (x.0, x.1) < (opts[b].0, opts[b].1) { b = j; }
    }
    (b, opts[b].0, opts[b].1 / shots)
}

/// Runs the blocks first..first + n on all threads. Returns the gate counts of each thread (even and odd blocks)
/// and the sum of the tallies.
fn pass(p: &Prep, first: usize, n: usize, cut: &[u8]) -> (Vec<[Vec<GStat>; 2]>, Tally) {
    let ng = p.gates.len();
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).min(n);
    let next = AtomicUsize::new(0);
    let res: Vec<([Vec<GStat>; 2], Tally)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|_| {
                sc.spawn(|| {
                    let mut st = [vec![GStat::default(); ng], vec![GStat::default(); ng]];
                    let mut tl = Tally::default();
                    loop {
                        let b = next.fetch_add(1, Ordering::Relaxed);
                        if b >= n { break; }
                        let x = run_block(p, (first + b) as u64, &mut st[b % 2], cut);
                        tl.mism += x.mism;
                        tl.phase += x.phase;
                        tl.hit += x.hit;
                        tl.hit_ok += x.hit_ok;
                    }
                    (st, tl)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut tl = Tally::default();
    for (_, x) in &res {
        tl.mism += x.mism;
        tl.phase += x.phase;
        tl.hit += x.hit;
        tl.hit_ok += x.hit_ok;
    }
    (res.into_iter().map(|r| r.0).collect(), tl)
}

/// Runs the census and cuts the candidates within BUDGET.
pub(super) fn cut(ops: Vec<Op>) -> Vec<Op> {
    let t0 = std::time::Instant::now();
    let p = prep(&ops);
    if p.regs.len() < 4 || p.gates.is_empty() { return ops; }
    let ng = p.gates.len();
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).min(BLOCKS);
    // Two halves of the census (even and odd blocks), to price a cut on shots that did not select it.
    let (parts, base) = pass(&p, 0, BLOCKS, &[]);
    let mut half = [vec![GStat::default(); ng], vec![GStat::default(); ng]];
    for part in &parts {
        for h in 0..2 {
            for (a, b) in half[h].iter_mut().zip(&part[h]) { add(a, b); }
        }
    }
    drop(parts);
    let mut full = half[0].clone();
    for (a, b) in full.iter_mut().zip(&half[1]) { add(a, b); }
    let hshots = (64 * WB * BLOCKS / 2) as f64;
    let shots = 2.0 * hshots;
    let secs = t0.elapsed().as_secs_f64();

    // Price on two scales. (1) Held out: a gate that never fires on one half costs its firings on the other half.
    // (2) Good-Turing: the gates that fire on exactly one census shot, at a rate below the threshold, give the
    // rate of the gates that never fire. The held-out price is high, because each half has half the shots.
    let mut held: Vec<(f64, f64)> = Vec::new();
    for x in 0..2 {
        for g in 0..ng {
            let o = &ops[p.gates[g] as usize];
            let sx = &half[x][g];
            if sx.exec == 0 { continue; }
            let (j, k, r) = best(o, sx, hshots);
            if k != 0 { continue; }
            let fy = options(o, &half[1 - x][g])[j].0 as f64;
            held.push((r, fy * EVAL_SHOTS / hshots / 2.0));
        }
    }
    // (rate on the scale of the halves, saved Toffoli, op index, replacement, gate index, option) of each gate that
    // never fires
    let mut cands: Vec<(f64, f64, usize, Option<(QubitId, QubitId)>, usize, usize)> = Vec::new();
    let mut gt: Vec<(f64, f64)> = Vec::new();
    let mut hist = [0usize; 5];
    let (mut texec, mut t0w) = (0f64, 0f64);
    for (g, s) in full.iter().enumerate() {
        let i = p.gates[g] as usize;
        let save = s.exec as f64 / shots;
        texec += save;
        if s.exec == 0 { continue; }
        let (j, k, _) = best(&ops[i], s, shots);
        hist[(k as usize).min(4)] += 1;
        if k > 1 { continue; }
        // The rate on the scale of the price: the larger of the two half rates.
        let r = (0..2).map(|h| options(&ops[i], &half[h][g])[j].1 / hshots).fold(0.0, f64::max);
        if k == 1 {
            gt.push((r, EVAL_SHOTS / shots));
        } else {
            t0w += save;
            cands.push((r, save, i, options(&ops[i], s)[j].2, g, j));
        }
    }
    cands.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.2.cmp(&b.2)));
    // The cost of the candidates with a rate up to r, on each scale.
    let cost_at = |v: &[(f64, f64)], r: f64| v.iter().filter(|x| x.0 <= r).map(|x| x.1).sum::<f64>();
    let mut m = 0;
    let mut steps = String::new();
    let mut mark = 5.0;
    let mut saved = 0.0;
    for (n, c) in cands.iter().enumerate() {
        saved += c.1;
        if cands.get(n + 1).is_some_and(|x| x.0 == c.0) { continue; }
        if cost_at(&gt, c.0) <= BUDGET { m = n + 1; }
        if saved >= mark || n + 1 == cands.len() {
            steps += &format!(" {:.0}:{:.2}/{:.2}", saved, cost_at(&gt, c.0), cost_at(&held, c.0));
            while mark <= saved { mark *= 2.0; }
        }
    }
    cands.truncate(m);
    let thr = cands.last().map_or(0.0, |c| c.0);
    let cut_t: f64 = cands.iter().map(|c| c.1).sum();
    let ndel = cands.iter().filter(|c| c.3.is_none()).count();
    // Check on new shots: the shots where a cut gate changes the state.
    let mut opt = vec![0u8; ng];
    for c in &cands { opt[c.4] = c.5 as u8 + 1; }
    let (_, v) = pass(&p, BLOCKS, VBLOCKS, &opt);
    let vs = (64 * WB * VBLOCKS) as f64 / EVAL_SHOTS;
    let words = shots / 64.0 / (EVAL_SHOTS / 64.0);
    eprintln!(
        "HEO_PHASE r1_census shots={} threads={} secs={:.1} slots={} gates={} texec={:.1} mism={:.2} phase={:.2} k0={} k1={} k2={} k3={} k4p={} k0t={:.1} thr={:.3e} cut={} del={} cut_t={:.1} steps={} check_mism={:.2} check_phase={:.2} check_hit={:.3} check_hit_ok={:.3} secs2={:.1}",
        shots as u64, threads, secs, p.nslots, ng, texec, base.mism as f64 / (shots / EVAL_SHOTS), base.phase as f64 / words, hist[0], hist[1], hist[2], hist[3], hist[4], t0w, thr, cands.len(), ndel, cut_t, steps,
        v.mism as f64 / vs, v.phase as f64 / vs, v.hit as f64 / vs, v.hit_ok as f64 / vs, t0.elapsed().as_secs_f64()
    );
    drop(p);
    let edit: std::collections::HashMap<usize, Option<(QubitId, QubitId)>> = cands.iter().map(|c| (c.2, c.3)).collect();
    let mut out = Vec::with_capacity(ops.len());
    for (i, o) in ops.into_iter().enumerate() {
        match edit.get(&i) {
            None => out.push(o),
            Some(None) => {}
            Some(Some((a, b))) => {
                let mut r = o;
                r.kind = if o.kind == K::CCX { K::CX } else { K::CZ };
                r.q_target = *a;
                r.q_control1 = *b;
                r.q_control2 = NO_QUBIT;
                out.push(r);
            }
        }
    }
    out
}
