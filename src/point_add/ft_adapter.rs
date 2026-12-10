//! s825: run modp_ft (frogtail/Lilypad arithmetic, `super::ftport`) on greedyfrog registers. Each call builds the
//! routine in a fresh ftport builder on stand-in registers, then splices its op stream into the greedyfrog builder:
//! register qubits map onto the caller's registers, every other qubit onto fresh greedyfrog qubits (|0> before and
//! after), scratch bit 0 onto bit 0 and every persistent bit onto fresh greedyfrog bits. modp_ft's measured erases
//! and conditions are carried as emitted.
use super::builder::B as GB;
use super::ftport::builder::B as FB;
use super::ftport::modp_ft::{self, Ms};
use crate::circuit::{BitId, Op, QubitId, NO_BIT, NO_QUBIT};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug)]
pub enum Kind {
    /// z = a y mod p into a zero z
    Product,
    /// z = a y -> 0
    ProductInv,
    /// z += y^2 mod p (a unused)
    SquareAcc,
}

/// Run `kind` with a carry pool of `room` lanes. z, a, y are greedyfrog registers of 256 lanes each; the result is
/// left on z's own qubits in z's lane order (modp_ft's lane relabelings are undone with swaps).
pub fn ft_call(gb: &mut GB, kind: Kind, z: &[QubitId], a: &[QubitId], y: &[QubitId], room: usize) {
    ft_call_inner(gb, kind, z, a, y, room);
}

/// Run `modp_ft::product_stream` at the largest carry pool fitting under `cap` live qubits:
/// computes `z = a * y mod p` into zero `z`, X-measures `a[i]` into `mbits[i]`, and recycles
/// measured `a` lanes into the carry pool (`SHELL-LEVER.md`). Peak-neutral.
pub fn ft_call_stream_capped(
    gb: &mut GB,
    z: &[QubitId],
    a: &[QubitId],
    y: &[QubitId],
    mbits: &[BitId],
    cap: u64,
) -> usize {
    let free = cap.saturating_sub(gb.live) as usize;
    let mut room = free.min(256);
    loop {
        let extra = ft_extra_stream(room);
        if extra <= free || room == 0 {
            assert!(extra <= free, "no stream pool fits: free {free}");
            ft_call_stream_inner(gb, z, a, y, mbits, room);
            return room;
        }
        room -= (extra - free).min(room);
    }
}

/// Run `modp_ft::modadd_classical` (`z <- z +/- bits mod p`) with a 256-lane carry pool (peak = live + 257).
pub fn ft_call_classical(gb: &mut GB, z: &[QubitId], bits: &[BitId], sub: bool) {
    assert_eq!(z.len(), 256);
    assert_eq!(bits.len(), 256);
    let mut fb = FB::new();
    let fz = fb.alloc_n(256);
    let fbits = fb.fresh_bits(256);
    let base = fb.live;
    super::ftport::pointadd_lilypad::CAP.with(|c| c.set(base + 1 + 256));
    let ms = Ms::with(&mut fb, 256);
    modp_ft::modadd_classical(&mut fb, &ms, &fz, &fbits, sub);
    ms.release(&mut fb);
    assert_eq!(fb.live, base, "modadd_classical left scratch live ({} vs {})", fb.live, base);
    splice_fb(gb, &fb, &fz, &[], &[], &fbits, bits, z, &[], &[]);
}

/// Run `modp_ft::ctrl_neg` (`z <- (ctl ? p - z : z)`) at the largest pool fitting under `cap`.
pub fn ft_call_ctrl_neg_capped(gb: &mut GB, z: &[QubitId], ctl: Option<QubitId>, cap: u64) -> usize {
    assert_eq!(z.len(), 256);
    let free = cap.saturating_sub(gb.live) as usize;
    let room = free.saturating_sub(1).min(64);
    let mut fb = FB::new();
    let fz = fb.alloc_n(256);
    let fctl = ctl.map(|_| fb.alloc());
    let base = fb.live;
    super::ftport::pointadd_lilypad::CAP.with(|c| c.set(base + 1 + room as u64));
    let ms = Ms::with(&mut fb, room);
    modp_ft::ctrl_neg(&mut fb, &ms, &fz, fctl);
    ms.release(&mut fb);
    assert_eq!(fb.live, base, "ctrl_neg left scratch live ({} vs {})", fb.live, base);
    let fa_f: Vec<QubitId> = fctl.into_iter().collect();
    let fa_g: Vec<QubitId> = ctl.into_iter().collect();
    splice_fb(gb, &fb, &fz, &fa_f, &[], &[], &[], z, &fa_g, &[]);
    room
}

/// Paired phase-repair block: computes `z = (negate ? -1 : 1) * a * y mod p` into clean `z`,
/// applies `Z^{mbits[i]}` on `z[i]`, and uncomputes `z -> |0>` inside one `FB` builder so
/// `modp_ft`'s `FIX_PAIR_MODE` defers upper carry receipts (>= WM=66) and overflow receipts from
/// `product` to `product_inv` at zero extra peak qubits (`Peak <= cap`).
#[allow(clippy::too_many_arguments)]
pub fn ft_call_repair_capped(
    gb: &mut GB,
    z: &[QubitId],
    a: &[QubitId],
    y: &[QubitId],
    mbits: &[BitId],
    negate: bool,
    cap: u64,
) -> usize {
    let free = cap.saturating_sub(gb.live) as usize;
    let mut room = free.min(256);
    loop {
        let extra = ft_extra_repair(room, negate);
        if extra <= free || room == 0 {
            assert!(extra <= free, "no repair pool fits: free {free}");
            ft_call_repair_inner(gb, z, a, y, mbits, negate, room);
            return room;
        }
        room -= (extra - free).min(room);
    }
}

fn ft_extra_repair(room: usize, negate: bool) -> usize {
    let mut fb = FB::new();
    let fz = fb.alloc_n(256);
    let fa = fb.alloc_n(256);
    let fy = fb.alloc_n(256);
    let fmb = fb.fresh_bits(256);
    let base = fb.live;
    super::ftport::pointadd_lilypad::CAP.with(|c| c.set(base + 1 + room as u64));
    let ms = Ms::with(&mut fb, room);
    let mut zv = fz.clone();
    if room >= 2 {
        modp_ft::fix_pair_begin_save(0);
    }
    modp_ft::product(&mut fb, &ms, &mut zv, &fa, &fy);
    if room >= 2 {
        modp_ft::fix_pair_end_save();
    }
    if negate {
        modp_ft::ctrl_neg(&mut fb, &ms, &zv, None);
    }
    for i in 0..256 {
        fb.z_if(zv[i], fmb[i]);
    }
    if negate {
        modp_ft::ctrl_neg(&mut fb, &ms, &zv, None);
    }
    if room >= 2 {
        modp_ft::fix_pair_begin_repay();
    }
    modp_ft::product_inv(&mut fb, &ms, &mut zv, &fa, &fy);
    if room >= 2 {
        modp_ft::fix_pair_end_repay();
    }
    (fb.peak - base) as usize
}

fn ft_call_repair_inner(
    gb: &mut GB,
    z: &[QubitId],
    a: &[QubitId],
    y: &[QubitId],
    mbits: &[BitId],
    negate: bool,
    room: usize,
) {
    assert_eq!(z.len(), 256);
    assert_eq!(a.len(), 256);
    assert_eq!(y.len(), 256);
    assert_eq!(mbits.len(), 256);
    let mut fb = FB::new();
    let fz = fb.alloc_n(256);
    let fa = fb.alloc_n(256);
    let fy = fb.alloc_n(256);
    let fmb = fb.fresh_bits(256);
    let base = fb.live;
    super::ftport::pointadd_lilypad::CAP.with(|c| c.set(base + 1 + room as u64));
    let ms = Ms::with(&mut fb, room);
    let mut zv = fz.clone();
    let use_pair = room >= 2;
    if use_pair {
        modp_ft::fix_pair_begin_save(0);
    }
    modp_ft::product(&mut fb, &ms, &mut zv, &fa, &fy);
    if use_pair {
        modp_ft::fix_pair_end_save();
    }
    if negate {
        modp_ft::ctrl_neg(&mut fb, &ms, &zv, None);
    }
    for i in 0..256 {
        fb.z_if(zv[i], fmb[i]);
    }
    if negate {
        modp_ft::ctrl_neg(&mut fb, &ms, &zv, None);
    }
    if use_pair {
        modp_ft::fix_pair_begin_repay();
    }
    modp_ft::product_inv(&mut fb, &ms, &mut zv, &fa, &fy);
    if use_pair {
        modp_ft::fix_pair_end_repay();
    }
    assert_eq!(zv, fz, "product + product_inv did not restore z lane order");
    ms.release(&mut fb);
    assert_eq!(fb.live, base, "modp_ft repair left scratch live ({} vs {})", fb.live, base);
    splice_fb(gb, &fb, &fz, &fa, &fy, &fmb, mbits, z, a, y);
}

fn ft_extra_stream(room: usize) -> usize {
    let mut fb = FB::new();
    let fz = fb.alloc_n(256);
    let fa = fb.alloc_n(256);
    let fy = fb.alloc_n(256);
    let fmb = fb.fresh_bits(256);
    let base = fb.live;
    super::ftport::pointadd_lilypad::CAP.with(|c| c.set(base + 1 + room as u64));
    let ms = Ms::with(&mut fb, room);
    let mut zv = fz.clone();
    modp_ft::product_stream(&mut fb, &ms, &mut zv, &fa, &fy, &fmb);
    (fb.peak - base) as usize
}

fn ft_call_stream_inner(
    gb: &mut GB,
    z: &[QubitId],
    a: &[QubitId],
    y: &[QubitId],
    mbits: &[BitId],
    room: usize,
) {
    assert_eq!(z.len(), 256);
    assert_eq!(a.len(), 256);
    assert_eq!(y.len(), 256);
    assert_eq!(mbits.len(), 256);
    let mut fb = FB::new();
    let fz = fb.alloc_n(256);
    let fa = fb.alloc_n(256);
    let fy = fb.alloc_n(256);
    let fmb = fb.fresh_bits(256);
    let base = fb.live;
    super::ftport::pointadd_lilypad::CAP.with(|c| c.set(base + 1 + room as u64));
    let ms = Ms::with(&mut fb, room);
    let mut zv = fz.clone();
    modp_ft::product_stream(&mut fb, &ms, &mut zv, &fa, &fy, &fmb);
    for i in 0..256 {
        if zv[i] != fz[i] {
            let j = zv.iter().position(|&q| q == fz[i]);
            fb.swap(zv[i], fz[i]);
            if let Some(j) = j {
                zv[j] = zv[i];
            }
            zv[i] = fz[i];
        }
    }
    ms.release(&mut fb);
    assert_eq!(fb.live, base, "modp_ft::product_stream left scratch live ({} vs {})", fb.live, base);
    splice_fb(gb, &fb, &fz, &fa, &fy, &fmb, mbits, z, a, y);
}

#[allow(clippy::too_many_arguments)]
fn splice_fb(
    gb: &mut GB,
    fb: &FB,
    fz: &[QubitId],
    fa: &[QubitId],
    fy: &[QubitId],
    fb_ext_bits: &[BitId],
    gb_ext_bits: &[BitId],
    z: &[QubitId],
    a: &[QubitId],
    y: &[QubitId],
) {
    let regs: std::collections::BTreeSet<u64> = fz.iter().chain(fa).chain(fy).map(|q| q.0).collect();
    let mut qmap: BTreeMap<u64, QubitId> = BTreeMap::new();
    for (i, q) in fz.iter().enumerate() { qmap.insert(q.0, z[i]); }
    for (i, q) in fa.iter().enumerate() { qmap.insert(q.0, a[i]); }
    for (i, q) in fy.iter().enumerate() { qmap.insert(q.0, y[i]); }
    let mut bmap: BTreeMap<u64, BitId> = BTreeMap::new();
    for (i, b) in fb_ext_bits.iter().enumerate() { bmap.insert(b.0, gb_ext_bits[i]); }
    let mut others: Vec<u64> = vec![];
    let mut bits: Vec<u64> = vec![];
    let note_q = |q: QubitId, others: &mut Vec<u64>| {
        if q != NO_QUBIT && !regs.contains(&q.0) && !others.contains(&q.0) {
            others.push(q.0);
        }
    };
    for op in &fb.ops {
        for q in [op.q_target, op.q_control1, op.q_control2] {
            note_q(q, &mut others);
        }
        for c in [op.c_target, op.c_condition] {
            if c != NO_BIT && c != BitId(0) && !bmap.contains_key(&c.0) && !bits.contains(&c.0) {
                assert!(c.0 >= 10_000, "unexpected declared bit {} in a modp_ft stream", c.0);
                bits.push(c.0);
            }
        }
    }
    for &q in &others {
        assert!(q < 1 << 40, "sentinel qubit {q:#x} reached the emitted stream");
    }
    let fresh_q = gb.alloc_n(others.len());
    for (k, &q) in others.iter().enumerate() {
        qmap.insert(q, fresh_q[k]);
    }
    let fresh_b = gb.fresh_bits(bits.len());
    for (k, &b) in bits.iter().enumerate() {
        bmap.insert(b, fresh_b[k]);
    }
    let mq = |q: QubitId| if q == NO_QUBIT { q } else { qmap[&q.0] };
    let mb = |c: BitId| if c == NO_BIT || c == BitId(0) { c } else { bmap[&c.0] };
    let ops: Vec<Op> = fb.ops.iter().map(|op| Op {
        kind: op.kind,
        q_target: mq(op.q_target),
        q_control1: mq(op.q_control1),
        q_control2: mq(op.q_control2),
        c_target: mb(op.c_target),
        c_condition: mb(op.c_condition),
        r_target: op.r_target,
    }).collect();
    gb.push_foreign(ops, fb.tof);
    gb.free_n(&fresh_q);
}

/// The largest pool for which the routine's peak fits under `cap` live qubits (gb.live + extra lanes <= cap).
pub fn ft_call_capped(gb: &mut GB, kind: Kind, z: &[QubitId], a: &[QubitId], y: &[QubitId], cap: u64) {
    let free = cap.saturating_sub(gb.live) as usize;
    let mut room = free.min(256);
    loop {
        let extra = ft_extra(kind, room);
        if extra <= free || room == 0 {
            assert!(extra <= free, "no pool fits: free {free}");
            return ft_call_inner(gb, kind, z, a, y, room);
        }
        room -= (extra - free).min(room);
    }
}

/// x -= y^2 mod p with the Leapfrog family's closed flat square block (`super::sqport`, odinfree's 852 tree), sized to
/// `cap`: its local lanes 0..256 are x, 256..512 are y and the rest are |0> scratch (fresh greedyfrog qubits); its
/// classical bits map onto fresh greedyfrog bits.
pub fn native_sub_square(gb: &mut GB, x: &[QubitId], y: &[QubitId], cap: u64) {
    assert_eq!(x.len(), 256);
    assert_eq!(y.len(), 256);
    let ops = super::sqport::native_flat_square_ops_at_cap((cap - (gb.live - 512)) as usize);
    let (nq, nb, _, _) = crate::circuit::analyze_ops(ops.iter());
    assert!(gb.live + nq - 512 <= cap, "native square over the cap: live {} + {}", gb.live, nq - 512);
    let scratch = gb.alloc_n(nq as usize - 512);
    let mut qm = x.to_vec();
    qm.extend_from_slice(y);
    qm.extend_from_slice(&scratch);
    let cm = gb.fresh_bits(nb as usize);
    let mut tof = 0;
    let ops: Vec<Op> = ops.into_iter().map(|mut op| {
        assert_eq!(op.r_target, crate::circuit::NO_REG, "square block must have no register declarations");
        for q in [&mut op.q_target, &mut op.q_control1, &mut op.q_control2] {
            if *q != NO_QUBIT {
                *q = qm[q.0 as usize];
            }
        }
        for c in [&mut op.c_target, &mut op.c_condition] {
            if *c != NO_BIT {
                *c = cm[c.0 as usize];
            }
        }
        if matches!(op.kind, crate::circuit::OperationType::CCX | crate::circuit::OperationType::CCZ) {
            assert_eq!(op.c_condition, NO_BIT);
            tof += 1;
        }
        op
    }).collect();
    gb.push_foreign(ops, tof);
    gb.free_n(&scratch);
}

/// Block 8 exact `x <- y^2 - x mod p` under `cap`:
/// - `cap - (live - 512) >= 785`: `native_sub_square` (Karatsuba flat square ~61k..62.7k T) + `ctrl_neg`
/// - `cap - (live - 512) <= 784`: `ctrl_neg(x)` + `modp_ft::square_acc` (~86.5k T, floor ~515 Q!)
pub fn square_sub_x_capped(gb: &mut GB, x: &[QubitId], y: &[QubitId], cap: u64) {
    assert_eq!(x.len(), 256);
    assert_eq!(y.len(), 256);
    if cap.saturating_sub(gb.live.saturating_sub(512)) >= 785 {
        native_sub_square(gb, x, y, cap);
        ft_call_ctrl_neg_capped(gb, x, None, cap);
    } else {
        ft_call_ctrl_neg_capped(gb, x, None, cap);
        ft_call_capped(gb, Kind::SquareAcc, x, &[], y, cap);
    }
}

/// Lanes the routine needs beyond its 256-lane registers at a given pool (measured on a dry build).
fn ft_extra(kind: Kind, room: usize) -> usize {
    let mut fb = FB::new();
    let fz = fb.alloc_n(256);
    let fa = if matches!(kind, Kind::SquareAcc) { vec![] } else { fb.alloc_n(256) };
    let fy = fb.alloc_n(256);
    let base = fb.live;
    super::ftport::pointadd_lilypad::CAP.with(|c| c.set(base + 1 + room as u64));
    let ms = Ms::with(&mut fb, room);
    let mut zv = fz.clone();
    match kind {
        Kind::Product => modp_ft::product(&mut fb, &ms, &mut zv, &fa, &fy),
        Kind::ProductInv => modp_ft::product_inv(&mut fb, &ms, &mut zv, &fa, &fy),
        Kind::SquareAcc => {
            let tmp = fb.alloc();
            modp_ft::square_acc(&mut fb, &ms, &mut zv, &fy, tmp);
            fb.free(tmp);
        }
    }
    (fb.peak - base) as usize
}

fn ft_call_inner(gb: &mut GB, kind: Kind, z: &[QubitId], a: &[QubitId], y: &[QubitId], room: usize) {
    assert_eq!(z.len(), 256);
    assert_eq!(y.len(), 256);
    let mut fb = FB::new();
    let fz = fb.alloc_n(256);
    let fa = match kind {
        Kind::SquareAcc => vec![],
        _ => {
            assert_eq!(a.len(), 256);
            fb.alloc_n(256)
        }
    };
    let fy = fb.alloc_n(256);
    let base = fb.live;
    super::ftport::pointadd_lilypad::CAP.with(|c| c.set(base + 1 + room as u64));
    let ms = Ms::with(&mut fb, room);
    let mut zv = fz.clone();
    match kind {
        Kind::Product => modp_ft::product(&mut fb, &ms, &mut zv, &fa, &fy),
        Kind::ProductInv => modp_ft::product_inv(&mut fb, &ms, &mut zv, &fa, &fy),
        Kind::SquareAcc => {
            let tmp = fb.alloc();
            modp_ft::square_acc(&mut fb, &ms, &mut zv, &fy, tmp);
            fb.free(tmp);
        }
    }
    // put bit i of z back on fz[i] (Clifford swaps); qubits displaced from z hold |0> afterwards
    for i in 0..256 {
        if zv[i] != fz[i] {
            let j = zv.iter().position(|&q| q == fz[i]);
            fb.swap(zv[i], fz[i]);
            if let Some(j) = j {
                zv[j] = zv[i];
            }
            zv[i] = fz[i];
        }
    }
    // release modp_ft's scratch: the pool lanes and k (free() only needs them |0>, which modp_ft guarantees)
    let mut regs: std::collections::BTreeSet<u64> = fz.iter().chain(&fa).chain(&fy).map(|q| q.0).collect();
    let z_set: std::collections::BTreeSet<u64> = fz.iter().map(|q| q.0).collect();
    let _ = &z_set;
    ms.release(&mut fb);
    assert_eq!(fb.live, base, "modp_ft left scratch live ({} vs {})", fb.live, base);
    // ---- splice
    let mut qmap: BTreeMap<u64, QubitId> = BTreeMap::new();
    for (i, q) in fz.iter().enumerate() {
        qmap.insert(q.0, z[i]);
    }
    for (i, q) in fa.iter().enumerate() {
        qmap.insert(q.0, a[i]);
    }
    for (i, q) in fy.iter().enumerate() {
        qmap.insert(q.0, y[i]);
    }
    let mut others: Vec<u64> = vec![];
    let mut bits: Vec<u64> = vec![];
    let note_q = |q: QubitId, others: &mut Vec<u64>| {
        if q != NO_QUBIT && !regs.contains(&q.0) && !others.contains(&q.0) {
            others.push(q.0);
        }
    };
    for op in &fb.ops {
        for q in [op.q_target, op.q_control1, op.q_control2] {
            note_q(q, &mut others);
        }
        for c in [op.c_target, op.c_condition] {
            if c != NO_BIT && c != BitId(0) && !bits.contains(&c.0) {
                assert!(c.0 >= 10_000, "unexpected declared bit {} in a modp_ft stream", c.0);
                bits.push(c.0);
            }
        }
    }
    regs.clear();
    for &q in &others {
        assert!(q < 1 << 40, "sentinel qubit {q:#x} reached the emitted stream");
    }
    let fresh_q = gb.alloc_n(others.len());
    for (k, &q) in others.iter().enumerate() {
        qmap.insert(q, fresh_q[k]);
    }
    let fresh_b = gb.fresh_bits(bits.len());
    let bmap: BTreeMap<u64, BitId> = bits.iter().enumerate().map(|(k, &b)| (b, fresh_b[k])).collect();
    let mq = |q: QubitId| if q == NO_QUBIT { q } else { qmap[&q.0] };
    let mb = |c: BitId| if c == NO_BIT || c == BitId(0) { c } else { bmap[&c.0] };
    let ops: Vec<Op> = fb.ops.iter().map(|op| Op {
        kind: op.kind,
        q_target: mq(op.q_target),
        q_control1: mq(op.q_control1),
        q_control2: mq(op.q_control2),
        c_target: mb(op.c_target),
        c_condition: mb(op.c_condition),
        r_target: op.r_target,
    }).collect();
    gb.push_foreign(ops, fb.tof);
    gb.free_n(&fresh_q);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::Simulator;
    use sha3::digest::{ExtendableOutput, Update};
    type N = ruint::Uint<512, 8>;

    fn p() -> N {
        (N::from(1u64) << 256) - (N::from(1u64) << 32) - N::from(977u64)
    }

    fn load(qs: &mut Vec<u64>, reg: &[QubitId], vals: &[N]) {
        for (s, v) in vals.iter().enumerate() {
            for (i, &q) in reg.iter().enumerate() {
                if v.bit(i) {
                    qs[q.0 as usize] |= 1u64 << s;
                }
            }
        }
    }

    fn read(qs: &[u64], reg: &[QubitId], s: usize) -> N {
        let mut v = N::ZERO;
        for (i, &q) in reg.iter().enumerate() {
            if (qs[q.0 as usize] >> s) & 1 == 1 {
                v |= N::from(1u64) << i;
            }
        }
        v
    }

    /// Exact gate-level check of the spliced modp_ft product / product_inv / square_acc at several pool sizes:
    /// 64 random shots, z = a y, then z -> 0, then z += y^2 on a random z; a, y restored; every other qubit |0>;
    /// phase 0.
    #[test]
    fn ft_adapter_gate_level() {
        let pp = p();
        let rooms: Vec<usize> = std::env::var("FT_ROOMS").ok()
            .map(|v| v.split(',').map(|t| t.parse().unwrap()).collect()).unwrap_or(vec![44, 48, 55]);
        for room in rooms {
            let mut b = GB::new();
            let z = b.alloc_n(256);
            let a = b.alloc_n(256);
            let y = b.alloc_n(256);
            let w = b.alloc_n(256);
            let t0 = b.tof;
            ft_call(&mut b, Kind::Product, &z, &a, &y, room);
            let m1 = b.ops.len();
            let t1 = b.tof;
            ft_call(&mut b, Kind::ProductInv, &z, &a, &y, room);
            let m2 = b.ops.len();
            let t2 = b.tof;
            ft_call(&mut b, Kind::SquareAcc, &w, &[], &y, room);
            let t3 = b.tof;
            eprintln!("FT room {room}: product {} T, product_inv {} T, square_acc {} T (emitted), peak {} (regs 1024)",
                      t1 - t0, t2 - t1, t3 - t2, b.peak);
            let mut s64 = 0x5ee0_1234_9876_abcdu64 ^ room as u64;
            let mut next = || { s64 ^= s64 << 13; s64 ^= s64 >> 7; s64 ^= s64 << 17; s64 };
            let mut rnd = || {
                let mut v = N::ZERO;
                for i in 0..4 { v |= N::from(next()) << (64 * i); }
                v % pp
            };
            let av: Vec<N> = (0..64).map(|_| rnd()).collect();
            let yv: Vec<N> = (0..64).map(|_| rnd()).collect();
            let wv: Vec<N> = (0..64).map(|_| rnd()).collect();
            let mut h = sha3::Shake256::default();
            h.update(b"ft-adapter");
            h.update(&[room as u8]);
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(b.width() as usize, 200_000, &mut xof);
            load(&mut sim.qubits, &a, &av);
            load(&mut sim.qubits, &y, &yv);
            load(&mut sim.qubits, &w, &wv);
            sim.apply_iter(b.ops[..m1].iter());
            for s in 0..64 {
                assert_eq!(read(&sim.qubits, &z, s), av[s].mul_mod(yv[s], pp), "room {room} shot {s}: product wrong");
            }
            sim.apply_iter(b.ops[m1..m2].iter());
            sim.apply_iter(b.ops[m2..].iter());
            for s in 0..64 {
                assert_eq!(read(&sim.qubits, &z, s), N::ZERO, "room {room} shot {s}: product_inv left z");
                assert_eq!(read(&sim.qubits, &a, s), av[s], "room {room} shot {s}: a changed");
                assert_eq!(read(&sim.qubits, &y, s), yv[s], "room {room} shot {s}: y changed");
                let want = (wv[s] + yv[s].mul_mod(yv[s], pp)) % pp;
                assert_eq!(read(&sim.qubits, &w, s), want, "room {room} shot {s}: square_acc wrong");
            }
            assert_eq!(sim.phase, 0, "room {room}: phase garbage {:016x}", sim.phase);
            let regs: std::collections::BTreeSet<u64> = z.iter().chain(&a).chain(&y).chain(&w).map(|q| q.0).collect();
            for q in 0..b.width() {
                if !regs.contains(&q) {
                    assert_eq!(sim.qubits[q as usize], 0, "room {room}: scratch qubit {q} dirty");
                }
            }
            eprintln!("FT room {room}: exact on 64 shots, scratch clean, phase 0");
        }
    }

    /// The spliced native flat square: x -= y^2 mod p exactly on 64 random shots, y restored, scratch clean, phase 0.
    #[test]
    fn native_sub_square_gate_level() {
        let pp = p();
        let cap: u64 = std::env::var("NSQ_CAP").ok().and_then(|v| v.parse().ok()).unwrap_or(825);
        let mut b = GB::new();
        let x = b.alloc_n(256);
        let y = b.alloc_n(256);
        native_sub_square(&mut b, &x, &y, cap);
        let mut depth = 0i32;
        let mut exp = 0f64;
        for op in &b.ops {
            match op.kind {
                crate::circuit::OperationType::PushCondition => depth += 1,
                crate::circuit::OperationType::PopCondition => depth -= 1,
                crate::circuit::OperationType::CCX | crate::circuit::OperationType::CCZ => exp += 2f64.powi(-depth),
                _ => {}
            }
        }
        eprintln!("NSQ cap {cap}: emitted {} T, expected {exp:.1}, peak {}", b.tof, b.peak);
        assert!(b.peak <= cap);
        let mut s64 = 0x0a5e_77c1_d00d_f00du64;
        let mut next = || { s64 ^= s64 << 13; s64 ^= s64 >> 7; s64 ^= s64 << 17; s64 };
        let mut rnd = || {
            let mut v = N::ZERO;
            for i in 0..4 { v |= N::from(next()) << (64 * i); }
            v % pp
        };
        let xv: Vec<N> = (0..64).map(|_| rnd()).collect();
        let yv: Vec<N> = (0..64).map(|_| rnd()).collect();
        let mut h = sha3::Shake256::default();
        h.update(b"native-sub-square");
        let mut xof = h.finalize_xof();
        let mut sim = Simulator::new(b.width() as usize, 200_000, &mut xof);
        load(&mut sim.qubits, &x, &xv);
        load(&mut sim.qubits, &y, &yv);
        sim.apply_iter(b.ops.iter());
        for s in 0..64 {
            let want = (xv[s] + pp - yv[s].mul_mod(yv[s], pp)) % pp;
            assert_eq!(read(&sim.qubits, &x, s), want, "shot {s}: x -= y^2 wrong");
            assert_eq!(read(&sim.qubits, &y, s), yv[s], "shot {s}: y changed");
        }
        assert_eq!(sim.phase, 0, "phase garbage {:016x}", sim.phase);
        let regs: std::collections::BTreeSet<u64> = x.iter().chain(&y).map(|q| q.0).collect();
        for q in 0..b.width() {
            if !regs.contains(&q) {
                assert_eq!(sim.qubits[q as usize], 0, "scratch qubit {q} dirty");
            }
        }
        eprintln!("NSQ cap {cap}: exact on 64 shots, scratch clean, phase 0");
    }

    fn op_tof_counts(ops: &[Op]) -> (u64, f64) {
        let mut weight = 1.0f64;
        let mut stack = vec![];
        let mut native = 0u64;
        let mut expected = 0.0f64;
        for op in ops {
            match op.kind {
                crate::circuit::OperationType::PushCondition => { stack.push(weight); weight *= 0.5; }
                crate::circuit::OperationType::PopCondition => weight = stack.pop().expect("balanced condition stack"),
                crate::circuit::OperationType::CCX | crate::circuit::OperationType::CCZ => {
                    native += 1;
                    expected += weight * if op.c_condition == NO_BIT { 1.0 } else { 0.5 };
                }
                _ => {}
            }
        }
        assert!(stack.is_empty());
        (native, expected)
    }

    /// Gate-level verification & measurement of narrow-pool modp_ft products (rooms 12, 13, 14, 21),
    /// product_stream, modadd_classical, ctrl_neg, and square_acc at cap 790.
    #[test]
    fn narrow_pool_790_primitives_gate_level() {
        let pp = p();
        // 1. Products & product_inv & product_stream at rooms 12, 13, 14, 21
        for &room in &[12usize, 13, 14, 21] {
            let mut b = GB::new();
            let z = b.alloc_n(256);
            let a = b.alloc_n(256);
            let y = b.alloc_n(256);
            let m0 = b.ops.len();
            ft_call(&mut b, Kind::Product, &z, &a, &y, room);
            let m1 = b.ops.len();
            ft_call(&mut b, Kind::ProductInv, &z, &a, &y, room);
            let m2 = b.ops.len();
            let (ps, pe) = op_tof_counts(&b.ops[m0..m1]);
            let (is, ie) = op_tof_counts(&b.ops[m1..m2]);

            // Stream test on separate builder (measures `a` into mbits)
            let mut bs = GB::new();
            let zs = bs.alloc_n(256);
            let as_ = bs.alloc_n(256);
            let ys = bs.alloc_n(256);
            let mb = bs.fresh_bits(256);
            ft_call_stream_inner(&mut bs, &zs, &as_, &ys, &mb, room);
            let (ss, se) = op_tof_counts(&bs.ops);

            eprintln!(
                "NARROW room={room:2}: product static={ps:6} exp={pe:9.1} | product_inv static={is:6} exp={ie:9.1} | stream static={ss:6} exp={se:9.1} | peak_extra={}/{}",
                b.peak - 768, bs.peak - 768
            );
            assert_eq!(b.peak - 768, room as u64 + 1, "product peak extra mismatch at room {room}");
            assert_eq!(bs.peak - 768, room as u64 + 1, "stream peak extra mismatch at room {room}");

            // Simulate 64 random shots on stock Simulator
            let mut s64 = 0x7900_1234_9876_abcdu64 ^ (room as u64 * 0x9e37);
            let mut next = || { s64 ^= s64 << 13; s64 ^= s64 >> 7; s64 ^= s64 << 17; s64 };
            let mut rnd = || {
                let mut v = N::ZERO;
                for i in 0..4 { v |= N::from(next()) << (64 * i); }
                (v % (pp - N::from(1u64))) + N::from(1u64)
            };
            let av: Vec<N> = (0..64).map(|_| rnd()).collect();
            let yv: Vec<N> = (0..64).map(|_| rnd()).collect();

            let mut h = sha3::Shake256::default();
            h.update(b"narrow-790-prod");
            h.update(&[room as u8]);
            let mut xof = h.finalize_xof();
            let (_, nb1, _, _) = crate::circuit::analyze_ops(b.ops.iter());
            let mut sim = Simulator::new(b.width() as usize, nb1 as usize + 16, &mut xof);
            load(&mut sim.qubits, &a, &av);
            load(&mut sim.qubits, &y, &yv);
            sim.apply_iter(b.ops[m0..m1].iter());
            for s in 0..64 {
                assert_eq!(read(&sim.qubits, &z, s), av[s].mul_mod(yv[s], pp), "room {room} shot {s}: product wrong");
                assert_eq!(read(&sim.qubits, &a, s), av[s], "room {room} shot {s}: a mutated");
                assert_eq!(read(&sim.qubits, &y, s), yv[s], "room {room} shot {s}: y mutated");
            }
            assert_eq!(sim.phase, 0, "room {room}: product phase {:016x}", sim.phase);
            sim.apply_iter(b.ops[m1..m2].iter());
            for s in 0..64 {
                assert_eq!(read(&sim.qubits, &z, s), N::ZERO, "room {room} shot {s}: product_inv left z");
                assert_eq!(read(&sim.qubits, &a, s), av[s], "room {room} shot {s}: inv mutated a");
                assert_eq!(read(&sim.qubits, &y, s), yv[s], "room {room} shot {s}: inv mutated y");
            }
            assert_eq!(sim.phase, 0, "room {room}: product_inv phase {:016x}", sim.phase);
            let regs: std::collections::BTreeSet<u64> = z.iter().chain(&a).chain(&y).map(|q| q.0).collect();
            for q in 0..b.width() {
                if !regs.contains(&q) {
                    assert_eq!(sim.qubits[q as usize], 0, "room {room}: scratch q{q} dirty");
                }
            }

            // Verify stream channel-equivalence: stream(z, a, y, mb) + Z^mb(a_copy) vs expected phase
            // Using fixed zero tape (0x00) AND non-zero tapes (0x55, 0xaa, 0xff)
            struct FixedXof(u8);
            impl sha3::digest::XofReader for FixedXof {
                fn read(&mut self, buf: &mut [u8]) { buf.fill(self.0); }
            }
            let (_, nbs, _, _) = crate::circuit::analyze_ops(bs.ops.iter());
            for byte in [0u8, 0x55, 0xaa, 0xff] {
                let mut tape = FixedXof(byte);
                let mut sims = Simulator::new(bs.width() as usize, nbs as usize + 16, &mut tape);
                load(&mut sims.qubits, &as_, &av);
                load(&mut sims.qubits, &ys, &yv);
                sims.apply_iter(bs.ops.iter());
                for s in 0..64 {
                    assert_eq!(read(&sims.qubits, &zs, s), av[s].mul_mod(yv[s], pp), "stream room {room} tape {byte} shot {s}: z wrong");
                    assert_eq!(read(&sims.qubits, &as_, s), N::ZERO, "stream room {room} tape {byte} shot {s}: a not measured to 0");
                    assert_eq!(read(&sims.qubits, &ys, s), yv[s], "stream room {room} tape {byte} shot {s}: y mutated");
                    // Expected phase is (-1)^{<m, a>}
                    let mut exp_p = 0u64;
                    for i in 0..256 {
                        let mbit = (sims.bits[mb[i].0 as usize] >> s) & 1;
                        let abit = u64::from(av[s].bit(i));
                        exp_p ^= mbit & abit;
                    }
                    let got_p = (sims.phase >> s) & 1;
                    assert_eq!(got_p, exp_p, "stream room {room} tape {byte} shot {s}: phase mismatch");
                }
                let regs_s: std::collections::BTreeSet<u64> = zs.iter().chain(&as_).chain(&ys).map(|q| q.0).collect();
                for q in 0..bs.width() {
                    if !regs_s.contains(&q) {
                        assert_eq!(sims.qubits[q as usize], 0, "stream room {room} tape {byte}: scratch q{q} dirty");
                    }
                }
            }
            eprintln!("NARROW room={room:2}: 64-shot product+inv & 4-tape stream EXACT, scratch clean, phase verified");
        }

        // 2. Square at cap 790 (modp_ft::square_acc at room=256 and room=276)
        for &room in &[256usize, 276] {
            let mut b = GB::new();
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            ft_call(&mut b, Kind::SquareAcc, &x, &[], &y, room);
            let (st, ex) = op_tof_counts(&b.ops);
            eprintln!("SQUARE_ACC room={room}: static={st} exp={ex:.1} peak={} (cap 790)", b.peak);
            assert!(b.peak <= 790);
        }

        // 3. Classical modadd/modsub at live=512 (peak=769 <= 790)
        {
            let mut b = GB::new();
            let x = b.alloc_n(256);
            let _y = b.alloc_n(256);
            let ox = b.declare_bits(2, 256);
            let m0 = b.ops.len();
            ft_call_classical(&mut b, &x, &ox, true);
            let m1 = b.ops.len();
            ft_call_classical(&mut b, &x, &ox, false);
            let m2 = b.ops.len();
            let (ss, se) = op_tof_counts(&b.ops[m0..m1]);
            let (as_, ae) = op_tof_counts(&b.ops[m1..m2]);
            eprintln!("CLASSICAL sub static={ss} exp={se:.1} | add static={as_} exp={ae:.1} | peak={} (cap 790)", b.peak);
            assert!(b.peak <= 790);
            let mut s64 = 0xc1a5_51ca_1234_5678u64;
            let mut next = || { s64 ^= s64 << 13; s64 ^= s64 >> 7; s64 ^= s64 << 17; s64 };
            let mut rnd = || {
                let mut v = N::ZERO;
                for i in 0..4 { v |= N::from(next()) << (64 * i); }
                v % pp
            };
            let xv: Vec<N> = (0..64).map(|_| rnd()).collect();
            let ov: Vec<N> = (0..64).map(|_| rnd()).collect();
            let (_, nb, _, _) = crate::circuit::analyze_ops(b.ops.iter());
            let mut h = sha3::Shake256::default();
            h.update(b"classical-790");
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(b.width() as usize, nb as usize + 16, &mut xof);
            load(&mut sim.qubits, &x, &xv);
            for (s, v) in ov.iter().enumerate() {
                for (i, &bit) in ox.iter().enumerate() {
                    if v.bit(i) { sim.bits[bit.0 as usize] |= 1u64 << s; }
                }
            }
            sim.apply_iter(b.ops[m0..m1].iter());
            for s in 0..64 {
                let want = (xv[s] + pp - ov[s]) % pp;
                assert_eq!(read(&sim.qubits, &x, s), want, "classical sub shot {s}");
            }
            assert_eq!(sim.phase, 0, "classical sub phase");
            sim.apply_iter(b.ops[m1..m2].iter());
            for s in 0..64 {
                assert_eq!(read(&sim.qubits, &x, s), xv[s], "classical add roundtrip shot {s}");
            }
            assert_eq!(sim.phase, 0, "classical add phase");
            eprintln!("CLASSICAL 64-shot sub+add EXACT, peak={}, phase=0", b.peak);
        }
    }

    /// Gate-level 64-shot exact verification of ultra-narrow `modp_ft` (`room = 2..=10`, i.e., `cap = 778..=786`)
    /// covering `product_stream`, paired `repair` (`FIX_PAIR_MODE` down to `room = 2`), recursive pure-Gidney
    /// `const_add_chunked_rec` (`room = 7..=10`), `2`-clean vented-dirty `const_add_vented_dirty` (`room = 2..=6`),
    /// and `square_sub_x_capped` at `cap = 778..=786`.
    #[test]
    fn modp_ft_low_pool_2_to_10_exact() {
        let pp = p();
        let mut s = 0x7780_2026_1210_beefu64;
        let mut next = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
        let mut rnd = || {
            let mut v = N::ZERO;
            for i in 0..4 { v |= N::from(next()) << (64 * i); }
            (v % (pp - N::from(1u64))) + N::from(1u64)
        };
        let av: Vec<N> = (0..64).map(|_| rnd()).collect();
        let yv: Vec<N> = (0..64).map(|_| rnd()).collect();
        let mv: Vec<N> = (0..64).map(|_| rnd()).collect();

        for cap in [778u64, 779, 780, 781, 782, 783, 784, 785, 786] {
            let room = (cap - 776) as usize; // 2..=10
            // 1. Paired repair (z=0 -> a*y -> Z^m -> z=0) at exact `cap` (`775 + 1 + room = cap`)
            {
                let mut b = GB::new();
                let z = b.alloc_n(256);
                let a = b.alloc_n(256);
                let y = b.alloc_n(256);
                let rem = b.alloc_n(7); // 775 Q live
                let mb = b.declare_bits(2, 256);
                let used_room = ft_call_repair_capped(&mut b, &z, &a, &y, &mb, false, cap);
                assert_eq!(used_room, room, "cap={cap}: expected room={room}, got {used_room}");
                assert_eq!(b.peak, cap, "cap={cap}: repair peak {} != {cap}", b.peak);
                let (st, ex) = op_tof_counts(&b.ops);
                let (_, nb, _, _) = crate::circuit::analyze_ops(b.ops.iter());
                let mut h = sha3::Shake256::default();
                h.update(format!("lowpool-repair-{cap}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.width() as usize, nb as usize + 64, &mut xof);
                load(&mut sim.qubits, &a, &av);
                load(&mut sim.qubits, &y, &yv);
                for (shot, v) in mv.iter().enumerate() {
                    for (i, &bit) in mb.iter().enumerate() {
                        if v.bit(i) { sim.bits[bit.0 as usize] |= 1u64 << shot; }
                    }
                }
                sim.apply_iter(b.ops.iter());
                for shot in 0..64 {
                    assert_eq!(read(&sim.qubits, &z, shot), N::ZERO, "repair cap={cap} shot={shot}: z != 0");
                    assert_eq!(read(&sim.qubits, &a, shot), av[shot], "repair cap={cap} shot={shot}: a corrupted");
                    assert_eq!(read(&sim.qubits, &y, shot), yv[shot], "repair cap={cap} shot={shot}: y corrupted");
                    let prod = (av[shot] * yv[shot]) % pp;
                    let mut exp_p = 0u64;
                    for i in 0..256 {
                        if mv[shot].bit(i) && prod.bit(i) { exp_p ^= 1; }
                    }
                    assert_eq!((sim.phase >> shot) & 1, exp_p, "repair cap={cap} shot={shot}: phase mismatch");
                }
                let live_set: std::collections::BTreeSet<u64> = a.iter().chain(&y).chain(&rem).map(|q| q.0).collect();
                for q in 0..b.width() {
                    if !live_set.contains(&q) {
                        assert_eq!(sim.qubits[q as usize], 0, "repair cap={cap}: dirty scratch q{q}");
                    }
                }
                b.free_n(&rem);
                eprintln!("LOW_POOL_REPAIR cap={cap} (room={room:2}): stat={st} exp={ex:.1} peak={} | 64/64 EXACT!", b.peak);
            }
            // 2. product_stream at exact `cap` (`775 + 1 + room = cap`)
            {
                let mut b = GB::new();
                let z = b.alloc_n(256);
                let a = b.alloc_n(256);
                let y = b.alloc_n(256);
                let rem = b.alloc_n(7);
                let mb = b.fresh_bits(256);
                let used_room = ft_call_stream_capped(&mut b, &z, &a, &y, &mb, cap);
                assert_eq!(used_room, room);
                assert_eq!(b.peak, cap);
                let (st, ex) = op_tof_counts(&b.ops);
                let (_, nb, _, _) = crate::circuit::analyze_ops(b.ops.iter());
                let mut h = sha3::Shake256::default();
                h.update(format!("lowpool-stream-{cap}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.width() as usize, nb as usize + 64, &mut xof);
                load(&mut sim.qubits, &a, &av);
                load(&mut sim.qubits, &y, &yv);
                sim.apply_iter(b.ops.iter());
                for shot in 0..64 {
                    let want = (av[shot] * yv[shot]) % pp;
                    assert_eq!(read(&sim.qubits, &z, shot), want, "stream cap={cap} shot={shot}: z mismatch");
                    assert_eq!(read(&sim.qubits, &a, shot), N::ZERO, "stream cap={cap} shot={shot}: a != 0");
                    assert_eq!(read(&sim.qubits, &y, shot), yv[shot], "stream cap={cap} shot={shot}: y corrupted");
                    let mut exp_p = 0u64;
                    for i in 0..256 {
                        let mbit = (sim.bits[mb[i].0 as usize] >> shot) & 1;
                        if mbit == 1 && av[shot].bit(i) { exp_p ^= 1; }
                    }
                    assert_eq!((sim.phase >> shot) & 1, exp_p, "stream cap={cap} shot={shot}: phase mismatch");
                }
                b.free_n(&rem);
                eprintln!("LOW_POOL_STREAM cap={cap} (room={room:2}): stat={st} exp={ex:.1} peak={} | 64/64 EXACT!", b.peak);
            }
            // 3. Block-8 `square_sub_x_capped` (`x <- y^2 - x mod p`)
            {
                let mut b = GB::new();
                let x = b.alloc_n(256);
                let y = b.alloc_n(256);
                square_sub_x_capped(&mut b, &x, &y, cap);
                assert!(b.peak <= cap, "sq cap={cap}: peak {} > {cap}", b.peak);
                let (st, ex) = op_tof_counts(&b.ops);
                let (_, nb, _, _) = crate::circuit::analyze_ops(b.ops.iter());
                let mut h = sha3::Shake256::default();
                h.update(format!("lowpool-sq-{cap}").as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(b.width() as usize, nb as usize + 64, &mut xof);
                load(&mut sim.qubits, &x, &av);
                load(&mut sim.qubits, &y, &yv);
                sim.apply_iter(b.ops.iter());
                for shot in 0..64 {
                    let y2 = (yv[shot] * yv[shot]) % pp;
                    let want = (y2 + pp - av[shot]) % pp;
                    assert_eq!(read(&sim.qubits, &x, shot), want, "sq cap={cap} shot={shot}: x mismatch");
                    assert_eq!(read(&sim.qubits, &y, shot), yv[shot], "sq cap={cap} shot={shot}: y corrupted");
                }
                assert_eq!(sim.phase, 0, "sq cap={cap}: phase {:016x}", sim.phase);
                eprintln!("LOW_POOL_SQSUB  cap={cap}: stat={st} exp={ex:.1} peak={} | 64/64 EXACT!", b.peak);
            }
        }
    }

    /// End-to-end 790 Q shell emission & stock-simulator verification on 64 real secp256k1 point additions
    /// (with modular inverse oracles standing in for the two Euclid walks), testing rem in {7, 8, 9}
    /// with and without product_stream, and measuring exact pre-pass and post-pass static & expected T.
    #[test]
    fn shell_790_end_to_end_measure() {
        use alloy_primitives::U256;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        let pp = p();
        let curve = WeierstrassEllipticCurve {
            a: U256::ZERO,
            b: U256::from(7u64),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        // Generate 64 real secp256k1 point-addition test cases (P_s + Q_s)
        let mut pts_p = vec![];
        let mut pts_q = vec![];
        let mut pts_r = vec![];
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        for _ in 0..64 {
            let (rx, ry) = curve.add(px, py, qx, qy);
            pts_p.push((px, py));
            pts_q.push((qx, qy));
            pts_r.push((rx, ry));
            (px, py) = curve.add(px, py, curve.gx, curve.gy);
            (qx, qy) = curve.add(qx, qy, rx, ry);
        }
        let u256_to_n = |u: U256| -> N {
            let limbs = u.as_limbs();
            let mut v = N::ZERO;
            for i in 0..4 { v |= N::from(limbs[i]) << (64 * i); }
            v
        };
        let inv_mod_p = |a: N| -> N {
            let exp = pp - N::from(2u64);
            a.pow_mod(exp, pp)
        };

        let cap = 790u64;
        for &(rem, use_stream) in &[(7usize, true), (8, true), (9, true), (7, false)] {
            let mut b = GB::new();
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            b.declare_qubits(0, &x);
            b.declare_qubits(1, &y);
            let ox = b.declare_bits(2, 256);
            let oy = b.declare_bits(3, 256);

            let mut segs: Vec<(&'static str, usize, usize, u64)> = vec![];
            let mut mark = |b: &GB, name: &'static str, s0: usize| {
                segs.push((name, s0, b.ops.len(), b.peak));
            };

            // Block 0: dx = x - ox, dy = y - oy (classical)
            let s0 = b.ops.len();
            ft_call_classical(&mut b, &x, &ox, true);
            ft_call_classical(&mut b, &y, &oy, true);
            mark(&b, "B0_dx_dy", s0);

            // Div 1 pre-reflection
            let s1 = b.ops.len();
            let refl = b.alloc();
            b.cx(x[255], refl);
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl), cap);
            mark(&b, "D1_pre_refl", s1);
            let div1_fwd_pos = b.ops.len();

            // Simulate div1_forward leaving inv (256) in x's slots + `rem - 1` DONE remnants + `refl` (= par) live
            let done_rem = b.alloc_n(rem - 1);
            // Post-div1 sign fix + Block 4: lambda = inv * dy
            let s2 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl), cap);
            let m1 = b.fresh_bits(256);
            {
                let z = b.alloc_n(256);
                if use_stream {
                    ft_call_stream_capped(&mut b, &z, &y, &x, &m1, cap);
                } else {
                    ft_call_capped(&mut b, Kind::Product, &z, &x, &y, cap);
                    for i in 0..256 { b.hmr_to(y[i], m1[i]); }
                }
                for i in 0..256 { b.swap(z[i], y[i]); }
                b.free_n(&z);
            }
            // Pre-div1-inv sign undo
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl), cap);
            mark(&b, "B4_lambda_prod", s2);
            let div1_inv_pos = b.ops.len();
            b.free_n(&done_rem);

            // Post-div1-inv reflection undo
            let s3 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl), cap);
            b.cx(x[255], refl);
            b.free(refl);
            mark(&b, "D1_post_refl", s3);

            // Block 7: dy = lambda * dx phase repair
            let s4 = b.ops.len();
            {
                let z = b.alloc_n(256);
                ft_call_capped(&mut b, Kind::Product, &z, &y, &x, cap);
                for i in 0..256 { b.z_if(z[i], m1[i]); }
                ft_call_capped(&mut b, Kind::ProductInv, &z, &y, &x, cap);
                b.free_n(&z);
            }
            mark(&b, "B7_dy_repair", s4);

            // Block 8: dx' = lambda^2 - dx - 3*ox (via modp_ft::square_acc at cap 790)
            let s5 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, None, cap); // x = -dx
            ft_call_capped(&mut b, Kind::SquareAcc, &x, &[], &y, cap); // x = lambda^2 - dx
            for _ in 0..3 {
                ft_call_classical(&mut b, &x, &ox, true);
            }
            mark(&b, "B8_sq_3ox", s5);

            // Block 9: ndy = -lambda * dx'
            let s6 = b.ops.len();
            let m2 = b.fresh_bits(256);
            {
                let z = b.alloc_n(256);
                if use_stream {
                    ft_call_stream_capped(&mut b, &z, &y, &x, &m2, cap);
                } else {
                    ft_call_capped(&mut b, Kind::Product, &z, &y, &x, cap);
                    for i in 0..256 { b.hmr_to(y[i], m2[i]); }
                }
                for i in 0..256 { b.swap(z[i], y[i]); }
                b.free_n(&z);
            }
            ft_call_ctrl_neg_capped(&mut b, &y, None, cap);
            mark(&b, "B9_ndy_prod", s6);

            // Div 2 pre-reflection
            let s7 = b.ops.len();
            let refl2 = b.alloc();
            b.cx(x[255], refl2);
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl2), cap);
            mark(&b, "D2_pre_refl", s7);
            let div2_fwd_pos = b.ops.len();

            let done_rem2 = b.alloc_n(rem - 1);
            // Block 10: lambda = -inv' * ndy phase repair
            let s8 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl2), cap);
            {
                let z = b.alloc_n(256);
                ft_call_capped(&mut b, Kind::Product, &z, &x, &y, cap);
                ft_call_ctrl_neg_capped(&mut b, &z, None, cap);
                for i in 0..256 { b.z_if(z[i], m2[i]); }
                ft_call_ctrl_neg_capped(&mut b, &z, None, cap);
                ft_call_capped(&mut b, Kind::ProductInv, &z, &x, &y, cap);
                b.free_n(&z);
            }
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl2), cap);
            mark(&b, "B10_lam_repair", s8);
            let div2_inv_pos = b.ops.len();
            b.free_n(&done_rem2);

            // Div 2 post-reflection + Block 11: x3 = dx' + ox, y3 = ndy - oy
            let s9 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl2), cap);
            b.cx(x[255], refl2);
            b.free(refl2);
            ft_call_classical(&mut b, &x, &ox, false);
            ft_call_classical(&mut b, &y, &oy, true);
            mark(&b, "B11_x3_y3", s9);

            assert!(b.peak <= cap, "shell peak {} > cap {cap}", b.peak);
            assert_eq!(b.live, 512, "shell leaked qubits: live={}", b.live);

            let (tot_s, tot_e) = op_tof_counts(&b.ops);
            eprintln!("=== SHELL Q=790 rem={rem} (pool10={}, pool7=21) stream={use_stream} | peak={} width={} | TOTAL static={tot_s} exp={tot_e:.1} ===",
                790 - 768 - rem - 1, b.peak, b.width());
            for (name, a0, a1, pk) in &segs {
                let (st, ex) = op_tof_counts(&b.ops[*a0..*a1]);
                eprintln!("  {name:16} static={st:7} exp={ex:9.1} cum_peak={pk}");
            }

            // Simulate end-to-end on 64 real secp256k1 point additions!
            let (nq, nb, _, _) = crate::circuit::analyze_ops(b.ops.iter());
            assert!(nq <= cap, "analyzed ops qubits {nq} > cap {cap}");
            let mut h = sha3::Shake256::default();
            h.update(b"shell-790-e2e");
            h.update(&[rem as u8, u8::from(use_stream)]);
            let mut xof = h.finalize_xof();
            let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);

            for s in 0..64 {
                let px = u256_to_n(pts_p[s].0);
                let py = u256_to_n(pts_p[s].1);
                let qx = u256_to_n(pts_q[s].0);
                let qy = u256_to_n(pts_q[s].1);
                for i in 0..256 {
                    if px.bit(i) { sim.qubits[x[i].0 as usize] |= 1u64 << s; }
                    if py.bit(i) { sim.qubits[y[i].0 as usize] |= 1u64 << s; }
                    if qx.bit(i) { sim.bits[ox[i].0 as usize] |= 1u64 << s; }
                    if qy.bit(i) { sim.bits[oy[i].0 as usize] |= 1u64 << s; }
                }
            }
            // Seg 0..div1_fwd
            sim.apply_iter(b.ops[..div1_fwd_pos].iter());
            let mut saved_x1 = vec![N::ZERO; 64];
            for s in 0..64 {
                let x_in = read(&sim.qubits, &x, s);
                saved_x1[s] = x_in;
                let x_inv = inv_mod_p(x_in);
                for (i, &q) in x.iter().enumerate() {
                    sim.qubits[q.0 as usize] &= !(1u64 << s);
                    if x_inv.bit(i) { sim.qubits[q.0 as usize] |= 1u64 << s; }
                }
                // Populate synthetic 6-bit DONE remnants (random in 0..57)
                for (j, &q) in done_rem.iter().enumerate() {
                    if ((s + j) & 1) == 1 { sim.qubits[q.0 as usize] |= 1u64 << s; }
                }
            }
            // Div1 fwd..div1_inv (Block 4)
            sim.apply_iter(b.ops[div1_fwd_pos..div1_inv_pos].iter());
            for s in 0..64 {
                // Oracle div1_inverse restores x_in and clears done_rem
                for (i, &q) in x.iter().enumerate() {
                    sim.qubits[q.0 as usize] &= !(1u64 << s);
                    if saved_x1[s].bit(i) { sim.qubits[q.0 as usize] |= 1u64 << s; }
                }
                for &q in &done_rem {
                    sim.qubits[q.0 as usize] &= !(1u64 << s);
                }
            }
            // Div1 inv..div2_fwd (Block 7, 8, 9)
            sim.apply_iter(b.ops[div1_inv_pos..div2_fwd_pos].iter());
            let mut saved_x2 = vec![N::ZERO; 64];
            for s in 0..64 {
                let x_in = read(&sim.qubits, &x, s);
                saved_x2[s] = x_in;
                let x_inv = inv_mod_p(x_in);
                for (i, &q) in x.iter().enumerate() {
                    sim.qubits[q.0 as usize] &= !(1u64 << s);
                    if x_inv.bit(i) { sim.qubits[q.0 as usize] |= 1u64 << s; }
                }
                for (j, &q) in done_rem2.iter().enumerate() {
                    if ((s * 3 + j) & 1) == 1 { sim.qubits[q.0 as usize] |= 1u64 << s; }
                }
            }
            // Div2 fwd..div2_inv (Block 10)
            sim.apply_iter(b.ops[div2_fwd_pos..div2_inv_pos].iter());
            for s in 0..64 {
                for (i, &q) in x.iter().enumerate() {
                    sim.qubits[q.0 as usize] &= !(1u64 << s);
                    if saved_x2[s].bit(i) { sim.qubits[q.0 as usize] |= 1u64 << s; }
                }
                for &q in &done_rem2 {
                    sim.qubits[q.0 as usize] &= !(1u64 << s);
                }
            }
            // Div2 inv..end (Block 11)
            sim.apply_iter(b.ops[div2_inv_pos..].iter());

            for s in 0..64 {
                let got_x = read(&sim.qubits, &x, s);
                let got_y = read(&sim.qubits, &y, s);
                let want_x = u256_to_n(pts_r[s].0);
                let want_y = u256_to_n(pts_r[s].1);
                assert_eq!(got_x, want_x, "E2E shell rem={rem} stream={use_stream} shot {s}: x3 wrong");
                assert_eq!(got_y, want_y, "E2E shell rem={rem} stream={use_stream} shot {s}: y3 wrong");
            }
            assert_eq!(sim.phase, 0, "E2E shell rem={rem} stream={use_stream}: phase garbage {:016x}", sim.phase);
            let regs_xy: std::collections::BTreeSet<u64> = x.iter().chain(&y).map(|q| q.0).collect();
            for q in 0..nq {
                if !regs_xy.contains(&q) {
                    assert_eq!(sim.qubits[q as usize], 0, "E2E shell rem={rem} stream={use_stream}: scratch q{q} dirty");
                }
            }
            eprintln!("  E2E 64 real secp256k1 point adds: 64/64 PASS, phase=0, all scratch=0, peak={nq} <= 790!");
        }
    }

    fn run_stock_postpasses(ops_in: Vec<Op>, live_qs: &[QubitId], live_bs: &[BitId], has_decls: bool) -> Vec<Op> {
        use crate::circuit::{OperationType, RegisterId};
        let mut ops = Vec::new();
        let mut prefix_len = 0usize;
        if !has_decls {
            ops.push(Op { kind: OperationType::Register, r_target: RegisterId(90), ..Op::empty() });
            for &q in live_qs {
                ops.push(Op { kind: OperationType::AppendToRegister, q_target: q, r_target: RegisterId(90), ..Op::empty() });
            }
            ops.push(Op { kind: OperationType::Register, r_target: RegisterId(91), ..Op::empty() });
            for &bit in live_bs {
                ops.push(Op { kind: OperationType::AppendToRegister, c_target: bit, r_target: RegisterId(91), ..Op::empty() });
            }
            prefix_len = ops.len();
        }
        ops.extend(ops_in);
        super::super::cancel_adjacent_ccx(&mut ops);
        for _ in 0..32 {
            let before = op_tof_counts(&ops);
            ops = super::super::truth_simplify::simplify_products(ops);
            if op_tof_counts(&ops) == before { break; }
        }
        ops = super::super::classical_wide::simplify_products(ops);
        ops = super::super::cond_pass::run_with(ops, "mfsur");
        ops = super::super::frontier_rewrite::apply(ops);
        ops = super::super::lease_pass::run(ops);
        if prefix_len > 0 {
            ops.retain(|op| !(matches!(op.kind, OperationType::Register | OperationType::AppendToRegister)
                && matches!(op.r_target, RegisterId(90) | RegisterId(91))));
        }
        ops
    }

    /// Gate-level verification & measurement of fused 1-dbl (`add_table_narrow`), paired
    /// `FIX_PAIR_MODE` (`ft_call_repair_capped`), and exact stock post-passes on the full 790 Q shell
    /// (64/64 real secp256k1 point adds, 4 fixed measurement tapes, exact peak <= 790 Q).
    #[test]
    fn shell_790_fused_paired_and_postpass() {
        use alloy_primitives::U256;
        use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
        let pp = p();

        // Part 1: Standalone repair block (fused + paired) at rooms 12, 13, 14, 21 on 4 fixed tapes!
        struct FixedXof(u8);
        impl sha3::digest::XofReader for FixedXof {
            fn read(&mut self, buf: &mut [u8]) { buf.fill(self.0); }
        }
        modp_ft::test_narrow_fused(true);
        for &room in &[12usize, 13, 14, 21] {
            for &negate in &[false, true] {
                let mut b = GB::new();
                let z = b.alloc_n(256);
                let a = b.alloc_n(256);
                let y = b.alloc_n(256);
                let mb = b.declare_bits(2, 256);
                ft_call_repair_inner(&mut b, &z, &a, &y, &mb, negate, room);
                let (st, ex) = op_tof_counts(&b.ops);
                assert_eq!(b.peak - 768, room as u64 + 1, "repair peak extra mismatch at room {room}");
                if !negate {
                    eprintln!("REPAIR_PAIRED room={room:2} neg={negate}: static={st:6} exp={ex:9.1} peak_extra={}", b.peak - 768);
                } else {
                    eprintln!("REPAIR_PAIRED room={room:2} neg={negate}: static={st:6} exp={ex:9.1} peak_extra={}", b.peak - 768);
                }
                let mut s64 = 0x9911_2233_4455_6677u64 ^ (room as u64 * 0x517c) ^ u64::from(negate);
                let mut next = || { s64 ^= s64 << 13; s64 ^= s64 >> 7; s64 ^= s64 << 17; s64 };
                let mut rnd = || {
                    let mut v = N::ZERO;
                    for i in 0..4 { v |= N::from(next()) << (64 * i); }
                    (v % (pp - N::from(1u64))) + N::from(1u64)
                };
                let av: Vec<N> = (0..64).map(|_| rnd()).collect();
                let yv: Vec<N> = (0..64).map(|_| rnd()).collect();
                let mv: Vec<N> = (0..64).map(|_| rnd()).collect();
                let (nq, nb, _, _) = crate::circuit::analyze_ops(b.ops.iter());
                for byte in [0u8, 0x55, 0xaa, 0xff] {
                    let mut tape = FixedXof(byte);
                    let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut tape);
                    load(&mut sim.qubits, &a, &av);
                    load(&mut sim.qubits, &y, &yv);
                    for s in 0..64 {
                        for i in 0..256 {
                            if mv[s].bit(i) { sim.bits[mb[i].0 as usize] |= 1u64 << s; }
                        }
                    }
                    sim.apply_iter(b.ops.iter());
                    for s in 0..64 {
                        assert_eq!(read(&sim.qubits, &z, s), N::ZERO, "repair room {room} neg={negate} tape {byte} shot {s}: z dirty");
                        assert_eq!(read(&sim.qubits, &a, s), av[s], "repair room {room} neg={negate} tape {byte} shot {s}: a mutated");
                        assert_eq!(read(&sim.qubits, &y, s), yv[s], "repair room {room} neg={negate} tape {byte} shot {s}: y mutated");
                        let prod = av[s].mul_mod(yv[s], pp);
                        let want_val = if negate { (pp - prod) % pp } else { prod };
                        let mut exp_p = 0u64;
                        for i in 0..256 {
                            exp_p ^= u64::from(mv[s].bit(i)) & u64::from(want_val.bit(i));
                        }
                        assert_eq!((sim.phase >> s) & 1, exp_p, "repair room {room} neg={negate} tape {byte} shot {s}: phase mismatch");
                    }
                    let regs: std::collections::BTreeSet<u64> = z.iter().chain(&a).chain(&y).map(|q| q.0).collect();
                    for q in 0..nq {
                        if !regs.contains(&q) {
                            assert_eq!(sim.qubits[q as usize], 0, "repair room {room} neg={negate} tape {byte}: scratch q{q} dirty");
                        }
                    }
                }
            }
            eprintln!("REPAIR_PAIRED room={room:2}: 64-shot x 4-tape x neg={{false,true}} EXACT!");
        }

        // Part 2: Full E2E 790 Q shell matrix (unfused vs fused vs fused+paired, rem=7/8/9, pre & post-pass)
        let curve = WeierstrassEllipticCurve {
            a: U256::ZERO,
            b: U256::from(7u64),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            modulus: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        };
        let mut pts_p = vec![];
        let mut pts_q = vec![];
        let mut pts_r = vec![];
        let (mut px, mut py) = (curve.gx, curve.gy);
        let (mut qx, mut qy) = curve.add(curve.gx, curve.gy, curve.gx, curve.gy);
        for _ in 0..64 {
            let (rx, ry) = curve.add(px, py, qx, qy);
            pts_p.push((px, py));
            pts_q.push((qx, qy));
            pts_r.push((rx, ry));
            (px, py) = curve.add(px, py, curve.gx, curve.gy);
            (qx, qy) = curve.add(qx, qy, rx, ry);
        }
        let u256_to_n = |u: U256| -> N {
            let limbs = u.as_limbs();
            let mut v = N::ZERO;
            for i in 0..4 { v |= N::from(limbs[i]) << (64 * i); }
            v
        };
        let inv_mod_p = |a: N| -> N { a.pow_mod(pp - N::from(2u64), pp) };

        let cap = 790u64;
        let configs = [
            ("unfused_unpaired_rem7", 7usize, false, false, true,  false),
            ("fused_unpaired_rem7",   7usize, true,  false, true,  false),
            ("fused_paired_rem7",     7usize, true,  true,  true,  true),
            ("fused_paired_rem8",     8usize, true,  true,  true,  false),
            ("fused_paired_rem9",     9usize, true,  true,  true,  false),
            ("fused_paired_nostream", 7usize, true,  true,  false, false),
        ];

        for &(label, rem, fused, paired, use_stream, do_postpass) in &configs {
            modp_ft::test_narrow_fused(fused);
            let mut b = GB::new();
            let x = b.alloc_n(256);
            let y = b.alloc_n(256);
            b.declare_qubits(0, &x);
            b.declare_qubits(1, &y);
            let ox = b.declare_bits(2, 256);
            let oy = b.declare_bits(3, 256);

            let mut segs: Vec<(&'static str, usize, usize, u64)> = vec![];
            let mut mark = |b: &GB, name: &'static str, s0: usize| {
                segs.push((name, s0, b.ops.len(), b.peak));
            };

            // Segment A: Block 0 + Div 1 pre-reflection
            let s0 = b.ops.len();
            ft_call_classical(&mut b, &x, &ox, true);
            ft_call_classical(&mut b, &y, &oy, true);
            mark(&b, "B0_dx_dy", s0);

            let s1 = b.ops.len();
            let refl = b.alloc();
            b.cx(x[255], refl);
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl), cap);
            mark(&b, "D1_pre_refl", s1);
            let div1_fwd_pos = b.ops.len();

            // Segment B: Div 1 mid (Block 4 lambda product)
            let done_rem = b.alloc_n(rem - 1);
            let s2 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl), cap);
            let m1 = b.fresh_bits(256);
            {
                let z = b.alloc_n(256);
                if use_stream {
                    ft_call_stream_capped(&mut b, &z, &y, &x, &m1, cap);
                } else {
                    ft_call_capped(&mut b, Kind::Product, &z, &x, &y, cap);
                    for i in 0..256 { b.hmr_to(y[i], m1[i]); }
                }
                for i in 0..256 { b.swap(z[i], y[i]); }
                b.free_n(&z);
            }
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl), cap);
            mark(&b, "B4_lambda_prod", s2);
            let div1_inv_pos = b.ops.len();
            b.free_n(&done_rem);

            // Segment C: Div 1 post-refl + Block 7 (dy repair) + Block 8 (sq) + Block 9 (ndy) + Div 2 pre-refl
            let s3 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl), cap);
            b.cx(x[255], refl);
            b.free(refl);
            mark(&b, "D1_post_refl", s3);

            let s4 = b.ops.len();
            {
                let z = b.alloc_n(256);
                if paired {
                    ft_call_repair_capped(&mut b, &z, &y, &x, &m1, false, cap);
                } else {
                    ft_call_capped(&mut b, Kind::Product, &z, &y, &x, cap);
                    for i in 0..256 { b.z_if(z[i], m1[i]); }
                    ft_call_capped(&mut b, Kind::ProductInv, &z, &y, &x, cap);
                }
                b.free_n(&z);
            }
            mark(&b, "B7_dy_repair", s4);

            let s5 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, None, cap);
            ft_call_capped(&mut b, Kind::SquareAcc, &x, &[], &y, cap);
            for _ in 0..3 {
                ft_call_classical(&mut b, &x, &ox, true);
            }
            mark(&b, "B8_sq_3ox", s5);

            let s6 = b.ops.len();
            let m2 = b.fresh_bits(256);
            {
                let z = b.alloc_n(256);
                if use_stream {
                    ft_call_stream_capped(&mut b, &z, &y, &x, &m2, cap);
                } else {
                    ft_call_capped(&mut b, Kind::Product, &z, &y, &x, cap);
                    for i in 0..256 { b.hmr_to(y[i], m2[i]); }
                }
                for i in 0..256 { b.swap(z[i], y[i]); }
                b.free_n(&z);
            }
            ft_call_ctrl_neg_capped(&mut b, &y, None, cap);
            mark(&b, "B9_ndy_prod", s6);

            let s7 = b.ops.len();
            let refl2 = b.alloc();
            b.cx(x[255], refl2);
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl2), cap);
            mark(&b, "D2_pre_refl", s7);
            let div2_fwd_pos = b.ops.len();

            // Segment D: Div 2 mid (Block 10 lambda repair)
            let done_rem2 = b.alloc_n(rem - 1);
            let s8 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl2), cap);
            {
                let z = b.alloc_n(256);
                if paired {
                    ft_call_repair_capped(&mut b, &z, &x, &y, &m2, true, cap);
                } else {
                    ft_call_capped(&mut b, Kind::Product, &z, &x, &y, cap);
                    ft_call_ctrl_neg_capped(&mut b, &z, None, cap);
                    for i in 0..256 { b.z_if(z[i], m2[i]); }
                    ft_call_ctrl_neg_capped(&mut b, &z, None, cap);
                    ft_call_capped(&mut b, Kind::ProductInv, &z, &x, &y, cap);
                }
                b.free_n(&z);
            }
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl2), cap);
            mark(&b, "B10_lam_repair", s8);
            let div2_inv_pos = b.ops.len();
            b.free_n(&done_rem2);

            // Segment E: Div 2 post-refl + Block 11
            let s9 = b.ops.len();
            ft_call_ctrl_neg_capped(&mut b, &x, Some(refl2), cap);
            b.cx(x[255], refl2);
            b.free(refl2);
            ft_call_classical(&mut b, &x, &ox, false);
            ft_call_classical(&mut b, &y, &oy, true);
            mark(&b, "B11_x3_y3", s9);

            assert!(b.peak <= cap, "{label}: shell peak {} > cap {cap}", b.peak);
            assert_eq!(b.live, 512, "{label}: shell leaked qubits");

            let (tot_s, tot_e) = op_tof_counts(&b.ops);
            eprintln!("=== {label} (rem={rem} pool10={} pool7=21 fused={fused} paired={paired} stream={use_stream}) | peak={} | RAW static={tot_s} exp={tot_e:.1} ===",
                790 - 768 - rem - 1, b.peak);
            for (name, a0, a1, pk) in &segs {
                let (st, ex) = op_tof_counts(&b.ops[*a0..*a1]);
                eprintln!("  {name:16} static={st:7} exp={ex:9.1} cum_peak={pk}");
            }

            let raw_segs = [
                b.ops[..div1_fwd_pos].to_vec(),
                b.ops[div1_fwd_pos..div1_inv_pos].to_vec(),
                b.ops[div1_inv_pos..div2_fwd_pos].to_vec(),
                b.ops[div2_fwd_pos..div2_inv_pos].to_vec(),
                b.ops[div2_inv_pos..].to_vec(),
            ];
            let verify_segs = |tag: &str, seg_ops: &[Vec<Op>; 5]| {
                let (nq, nb, _, _) = crate::circuit::analyze_ops(seg_ops.iter().flat_map(|v| v.iter()));
                assert!(nq <= cap, "{label} [{tag}]: analyzed qubits {nq} > cap {cap}");
                let mut h = sha3::Shake256::default();
                h.update(label.as_bytes());
                h.update(tag.as_bytes());
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(nq as usize, nb as usize + 16, &mut xof);
                for s in 0..64 {
                    let px = u256_to_n(pts_p[s].0);
                    let py = u256_to_n(pts_p[s].1);
                    let qx = u256_to_n(pts_q[s].0);
                    let qy = u256_to_n(pts_q[s].1);
                    for i in 0..256 {
                        if px.bit(i) { sim.qubits[x[i].0 as usize] |= 1u64 << s; }
                        if py.bit(i) { sim.qubits[y[i].0 as usize] |= 1u64 << s; }
                        if qx.bit(i) { sim.bits[ox[i].0 as usize] |= 1u64 << s; }
                        if qy.bit(i) { sim.bits[oy[i].0 as usize] |= 1u64 << s; }
                    }
                }
                sim.apply_iter(seg_ops[0].iter());
                let mut saved_x1 = vec![N::ZERO; 64];
                for s in 0..64 {
                    let x_in = read(&sim.qubits, &x, s);
                    saved_x1[s] = x_in;
                    let x_inv = inv_mod_p(x_in);
                    for (i, &q) in x.iter().enumerate() {
                        sim.qubits[q.0 as usize] &= !(1u64 << s);
                        if x_inv.bit(i) { sim.qubits[q.0 as usize] |= 1u64 << s; }
                    }
                    for (j, &q) in done_rem.iter().enumerate() {
                        if ((s + j) & 1) == 1 { sim.qubits[q.0 as usize] |= 1u64 << s; }
                    }
                }
                sim.apply_iter(seg_ops[1].iter());
                for s in 0..64 {
                    for (i, &q) in x.iter().enumerate() {
                        sim.qubits[q.0 as usize] &= !(1u64 << s);
                        if saved_x1[s].bit(i) { sim.qubits[q.0 as usize] |= 1u64 << s; }
                    }
                    for &q in &done_rem { sim.qubits[q.0 as usize] &= !(1u64 << s); }
                }
                sim.apply_iter(seg_ops[2].iter());
                let mut saved_x2 = vec![N::ZERO; 64];
                for s in 0..64 {
                    let x_in = read(&sim.qubits, &x, s);
                    saved_x2[s] = x_in;
                    let x_inv = inv_mod_p(x_in);
                    for (i, &q) in x.iter().enumerate() {
                        sim.qubits[q.0 as usize] &= !(1u64 << s);
                        if x_inv.bit(i) { sim.qubits[q.0 as usize] |= 1u64 << s; }
                    }
                    for (j, &q) in done_rem2.iter().enumerate() {
                        if ((s * 3 + j) & 1) == 1 { sim.qubits[q.0 as usize] |= 1u64 << s; }
                    }
                }
                sim.apply_iter(seg_ops[3].iter());
                for s in 0..64 {
                    for (i, &q) in x.iter().enumerate() {
                        sim.qubits[q.0 as usize] &= !(1u64 << s);
                        if saved_x2[s].bit(i) { sim.qubits[q.0 as usize] |= 1u64 << s; }
                    }
                    for &q in &done_rem2 { sim.qubits[q.0 as usize] &= !(1u64 << s); }
                }
                sim.apply_iter(seg_ops[4].iter());
                for s in 0..64 {
                    assert_eq!(read(&sim.qubits, &x, s), u256_to_n(pts_r[s].0), "{label} [{tag}] shot {s}: x3 wrong");
                    assert_eq!(read(&sim.qubits, &y, s), u256_to_n(pts_r[s].1), "{label} [{tag}] shot {s}: y3 wrong");
                }
                assert_eq!(sim.phase, 0, "{label} [{tag}]: phase garbage {:016x}", sim.phase);
                let regs_xy: std::collections::BTreeSet<u64> = x.iter().chain(&y).map(|q| q.0).collect();
                for q in 0..nq {
                    if !regs_xy.contains(&q) {
                        assert_eq!(sim.qubits[q as usize], 0, "{label} [{tag}]: scratch q{q} dirty");
                    }
                }
                eprintln!("  [{tag}] 64/64 real secp256k1 point adds PASS, phase=0, scratch=0, peak={nq} <= 790!");
            };

            verify_segs("RAW", &raw_segs);

            if do_postpass {
                let mut live_b_qs: Vec<QubitId> = x.iter().chain(&y).copied().collect();
                live_b_qs.push(refl);
                live_b_qs.extend_from_slice(&done_rem);
                let mut live_c_qs: Vec<QubitId> = x.iter().chain(&y).copied().collect();
                live_c_qs.push(refl);
                let mut live_c_bs: Vec<BitId> = ox.iter().chain(&oy).chain(&m1).copied().collect();
                let mut live_d_qs: Vec<QubitId> = x.iter().chain(&y).copied().collect();
                live_d_qs.push(refl2);
                live_d_qs.extend_from_slice(&done_rem2);
                let live_d_bs: Vec<BitId> = m2.clone();
                let mut live_e_qs: Vec<QubitId> = x.iter().chain(&y).copied().collect();
                live_e_qs.push(refl2);
                let live_e_bs: Vec<BitId> = ox.iter().chain(&oy).copied().collect();
                live_c_bs.sort_by_key(|b| b.0);
                live_c_bs.dedup();
                let pp_segs = [
                    run_stock_postpasses(raw_segs[0].clone(), &[], &[], true),
                    run_stock_postpasses(raw_segs[1].clone(), &live_b_qs, &[], false),
                    run_stock_postpasses(raw_segs[2].clone(), &live_c_qs, &live_c_bs, false),
                    run_stock_postpasses(raw_segs[3].clone(), &live_d_qs, &live_d_bs, false),
                    run_stock_postpasses(raw_segs[4].clone(), &live_e_qs, &live_e_bs, false),
                ];
                let mut pp_s = 0u64;
                let mut pp_e = 0.0f64;
                let seg_names = ["SegA_B0_D1pre", "SegB_B4_lam", "SegC_B7_B8_B9", "SegD_B10_rep", "SegE_B11_out"];
                for (i, v) in pp_segs.iter().enumerate() {
                    let (st, ex) = op_tof_counts(v);
                    let (rs, re) = op_tof_counts(&raw_segs[i]);
                    eprintln!("  POSTPASS {:14} raw=({rs:7}, {re:9.1}) -> post=({st:7}, {ex:9.1}) delta={:.1}",
                        seg_names[i], ex - re);
                    pp_s += st;
                    pp_e += ex;
                }
                eprintln!("=== {label} STOCK POSTPASS TOTAL: static={pp_s} exp={pp_e:.1} (delta vs raw: {:.1}) ===", pp_e - tot_e);
                verify_segs("POSTPASS", &pp_segs);
            }
        }
        modp_ft::test_narrow_fused(true);
    }
}
