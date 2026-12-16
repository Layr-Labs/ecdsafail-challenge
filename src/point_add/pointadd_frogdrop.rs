//! frogdrop point addition: (x, y) += (ox, oy) on secp256k1, affine, in place, with the 3-of-4 Euclid traversal
//! (frogdrop_col) as the inversion core. Same outer structure as froghop-double's point addition (two divisions,
//! measurement-based erasure of dy and lambda after Luo et al. / gnuchev):
//!
//!   dx = x - ox, dy = y - oy
//!   division 1:  forward traversal on dx (passenger dy) -> inv = 1/dx;  lambda = inv * dy;  measure dy away;
//!                inverse traversal -> dx;  recompute dy = lambda * dx, fix its phase, uncompute
//!   x:  dx' = lambda^2 - dx - 3 ox;   y:  ndy = -lambda * dx';  measure lambda away
//!   division 2:  forward traversal on dx' -> inv';  recompute lambda = -ndy * inv', fix its phase, uncompute;
//!                inverse traversal -> dx'
//!   x3 = dx' + ox,  y3 = ndy - oy

use super::builder::{B, G};
use super::frogdrop_col::{column_pl, pool_size, traversal_end_pl, ColPar, ColScr, Fd};
use super::payload::PlCol;
use super::frogdrop_sched::{from_text, Sched, L0};
use super::modp_frogdrop::{ctrl_neg, ctrl_neg_nm, load_bits, mac, modadd, modsub, product, product_nf, Ms};
use super::field_consume_fifth::product_consume_five_high_clean;
use crate::circuit::{BitId, QubitId};

pub const SCHED_FROGDROP: &str = include_str!("sched_frogdrop.txt");
/// floor-form NICF schedule (FD_FUSEHR on, prefix CF 33; FIT.md)
pub const SCHED_FROGDROP_FZ: &str = include_str!("sched_frogdrop_fz.txt");
/// the schedule text: FD_SCHED=path overrides the built-in schedule (development)
pub fn sched_text() -> String {
    match std::env::var("FD_SCHED") { Ok(p) => std::fs::read_to_string(&p).expect("FD_SCHED"), Err(_) => if super::frogdrop_sched::fuse_hr() { SCHED_FROGDROP_FZ.to_string() } else { SCHED_FROGDROP.to_string() } }
}

/// Machine constants.
pub const N: usize = 281;
pub const NQ: usize = 128;
pub const K: usize = 23;
pub const KP: usize = 23;
pub const QB: usize = 23;
/// tier: ordinary columns carry OB quotient bits and OB-1 digit steps, every CAD-th column is full
pub const OB: usize = 13;
pub const CAD: usize = 3; // lane B round 105: big every 3, 2-bit tape entries (8 wait lanes)
/// ordinary columns: every stepping shot has s >= 257 - (OB - 1), so e = 256 + K + KP - s <= OTOT
pub const OTOT: usize = 256 + K + KP - (257 - (OB - 1));
pub const TOT: usize = 83;
pub const TAIL0: usize = 40;
/// walk-bundle: carry-tail override (WB_TAIL), default 40
pub fn tail_k() -> usize { 24 }
pub const EMAX: usize = 28;
/// idle counter bits (max idle columns C - min(N - 1) ~ 103 < 2^7)
pub const CNTB: usize = 7;
/// size registers sy, sx (pair values have <= NQ < 2^8 bits)
pub const SW: usize = 8;

pub(crate) fn ck(b: &B, name: &str) {
    if std::env::var("FROGDROP_CK").is_ok() {
        eprintln!("ck {:24} live {} peak {} peak_op {} ops {} tof {}", name, b.live, b.peak, b.peak_op, b.ops.len(),
                  b.tof);
    }
}

fn base_par() -> ColPar {
    ColPar { wait: false, cadi: 0, qb_ord: OB, n: N, nq: NQ, h: N - 257, k: K, kp: KP, qb: QB, tot: TOT, sz: (0, 0), sy: (0, 0), smax: (0, 0), m: 0,
             tail: tail_k(), emax: EMAX, hr: false, ht: false, sw: false, l0: L0, swl: (0, 0), dn: false, fin: false,
             nomap: false, tt: false, pht: false, psy: (0, 0), xw: 0, psw: false, cntw: CNTB, fz: false, fz0: false }
}

/// Per-column parameters from the schedule (envelopes clamped to the machine).
pub fn col_pars(sc: &Sched) -> (Vec<ColPar>, Option<ColPar>, ColPar) {
    let cl = |r: (usize, usize), hi: usize| (r.0.min(hi), r.1.min(hi));
    // a shot finishes only in a fin column (else an envelope failure): at column i's start its counter
    // (1 + idle columns) is at most i - (the first fin column)
    let first_fin = sc.cols.iter().position(|e| e.fin).unwrap_or(sc.cols.len());
    let cols: Vec<ColPar> = sc.cols.iter().enumerate().map(|(i, e)| {
        let mut c = base_par();
        // column 1 is big too: S_2 would hold r_1 of 256 bits, over the sz register, so no shot waits before column 2
        c.qb = if i % CAD == 0 || i == 1 { QB } else { OB };
        c.qb_ord = OB;
        c.wait = true;
        c.cadi = if i == 1 { 0 } else { i % CAD };
        if c.qb < QB { c.tot = OTOT; }
        c.cntw = if i > first_fin { (usize::BITS - (i - first_fin).leading_zeros()) as usize } else { 0 }.min(CNTB);
        if i > 0 {
            let pe = &sc.cols[i - 1];
            c.pht = pe.ht;
            c.psy = (pe.sy.0.min(255), pe.sy.1.min(255));
            // s16 P1-R6 (tighter psy): a shot that stepped HT in column i - 1 holds Q = r_j with bl(r_j) = bl(X_new max Y) in
            // [pe.smax.0, pe.smax.1] (BREAK 1: lower bound one lane too high)
            if super::devsw_b::on("P1R6C") {
                c.psy = (pe.sy.0.max(pe.smax.0 + if super::devsw_b::brk("P1R6C") == 1 { 1 } else { 0 }).min(255), pe.sy.1.min(pe.smax.1).min(255));
            }
            c.psw = pe.sw;
        }
        c.xw = e.xw;
        c.tt = i == 1; // j = 2: T = t = 1 when q_1 = 1 (dx > p/2, unreflected)
        c.hr = e.hr;
        c.ht = e.ht;
        c.sw = e.sw;
        c.dn = e.dn;
        c.fin = e.fin;
        // bl(Z) <= 255 after column 0 (r_2 < p / 2, |t_j| <= p / 2)
        c.sz = cl(e.sz, if i == 0 { 256 } else { 255 });
        c.sy = cl(e.sy, 255);
        c.smax = cl(e.smax, NQ);
        c.fz = super::frogdrop_sched::fuse_hr() && i < super::frogdrop_sched::fuse_cf() && e.hr;
        c.fz0 = c.fz && i == 0;
        c.m = c.smax.1;
        if super::devsw_b::on("P1R5A") && !c.fz { // s25: P1R5A envelopes come from the unfused walk
            // s16 P1-R5: column 0 starts from the exact initial state (Y = 1, X < 2^QB), column 1 from one step of it:
            // tighter envelopes (never widened: intersected with the schedule's)
            let brk = super::devsw_b::brk("P1R5A");
            if i == 0 {
                c.sy = (1, 1);
                c.smax = (c.smax.0.max(1), c.smax.1.min(QB - if brk == 1 { 1 } else { 0 }));
                c.m = c.smax.1;
                c.xw = c.xw.min(QB);
                c.emax = c.emax.min(c.m);
            } else if i == 1 {
                c.sy = (c.sy.0.max(1), c.sy.1.min(QB - if brk == 2 { 1 } else { 0 }));
            }
        }
        c.swl = (e.swl.0.min(NQ), e.swl.1.min(NQ));
        c
    }).collect();
    let mut b0 = base_par();
    b0.dn = true; // done shots: the map parks their counter
    b0.smax = cl(sc.b0, NQ);
    b0.m = b0.smax.1;
    let mut last = base_par();
    if let Some(pe) = sc.cols.last() {
        last.pht = pe.ht;
        last.psy = (pe.sy.0.min(255), pe.sy.1.min(255));
    }
    last.ht = true;
    last.nomap = true;
    last.sz = cl(sc.lsz, 255);
    last.sy = (1, 1);
    (cols, Some(b0), last)
}

/// A traversal's state between its forward and inverse runs.
pub(crate) struct Trav {
    pub(crate) fd: Fd,
    pub(crate) pool: Vec<QubitId>,
    /// qubits released after the forward run (|0> for every shot), re-acquired before the inverse
    parked: Vec<QubitId>,
}

/// Every Fd/pool qubit that is |0> after the forward run's cleanup: all but ring[0..256] (t_{N-1} in [0, 255),
/// the counter's top bit parked in lane 255) and cnt[0..6].
fn parked_of(t: &Trav) -> Vec<QubitId> {
    let mut v: Vec<QubitId> = t.fd.ring[256..].to_vec();
    // Q keeps R (< 2^26, low lanes) and the idle counter (top lanes)
    v.extend(&t.fd.q[super::payload::KD..NQ - CNTB]);
    v.extend(&t.fd.sy);
    v.extend(&t.fd.sx);
    v.push(t.fd.ph);
    v.extend(&t.pool);
    v
}

/// Final constants of every shot: ring top lane 1, sy = 1, ph = 1. Then the counter's top bit moves into ring lane
/// 255 (t_{N-1} <= p / 2 < 2^255 leaves it 0).
fn final_consts(b: &mut B, fd: &Fd) {
    b.x(fd.ring[N - 1]);
    b.x(fd.sy[0]);
    b.x(fd.ph);
}

/// One column (or the end) recorded, so the inverse traversal can replay it backwards.
fn rec_col(b: &mut B, fd: &mut Fd, cp: &ColPar, pool: &[QubitId], dirty: &[QubitId], pl: Option<&PlCol>) -> Vec<G> {
    let sc = ColScr::carve_col(pool, &fd.sx, dirty, KP, cp.qb, tail_k(), cp.sz.1 > 255);
    b.begin();
    b.tag_clear();
    column_pl(b, fd, cp, &sc, pl);
    b.end()
}

/// Payload context on the traversal pool: digit / narrowing scratch pool[10..64] (+ sx at stage 2.5), transition
/// lanes pool[10..15] (HR, after P) and pool[11..15] (HT, unused), ring top lanes as borrowed helpers.
pub(crate) fn pl_col(p: &[QubitId], fd: &Fd, pool: &[QubitId]) -> PlCol {
    let o = super::frogdrop_col::SZB;
    PlCol { p: p.to_vec(), free: pool[o + 1..].to_vec(), mid_hr: pool[o + 1..o + 6].to_vec(),
            mid_ht: pool[o + 2..o + 6].to_vec(),
            dirty: fd.ring[N - 28..].to_vec(), obs: vec![] }
}

/// Forward traversal on x' (reflected below 2^255, in `xq`): returns the traversal state and the 256 lanes holding
/// +-t_{N-1} (sign fixed by the caller).
pub(crate) fn trav_forward(b: &mut B, xq: &[QubitId], dirty: &[QubitId]) -> Trav {
    trav_forward_pl(b, xq, dirty, None)
}

/// trav_forward with the payload register `pl` (NP lanes: d = dy, W = 0 on entry; after the end column W_{last+1}
/// in offset form, offset bit at lane 1).
pub(crate) fn trav_forward_pl(b: &mut B, xq: &[QubitId], dirty: &[QubitId], pl: Option<&[QubitId]>) -> Trav {
    let mut ring: Vec<QubitId> = xq.to_vec();
    ring.extend(b.alloc_n(N - 256));
    let q = b.alloc_n(NQ);
    let cnt = q[NQ - CNTB..].to_vec();
    let fd = Fd { ring, q, sy: b.alloc_n(SW), sx: b.alloc_n(SW), ph: b.alloc(), cnt };
    let pool = b.alloc_n(pool_size(KP, QB, SW));
    let mut t = Trav { fd, pool, parked: vec![] };
    let wl = b.alloc_n(super::frogdrop_col::wt_lanes());
    super::frogdrop_col::WT.with(|w| *w.borrow_mut() = wl);
    if super::frogdrop_sched::fuse_hr() {
        let f = b.alloc_n(super::nicf_hr::FZ_LANES);
        super::nicf_hr::FZ.with(|x| *x.borrow_mut() = f);
        let fp = b.alloc();
        super::nicf_hr::FZP.with(|c| c.set(Some(fp)));
    }
    // HR(1): Z = x', Q = t_0 = 0, top = t_1 = 1, sy = 1
    b.x(t.fd.ring[N - 1]);
    b.x(t.fd.sy[0]);
    ck(b, "trav pre");
    let (cols, b0, last) = col_pars(&from_text(&sched_text()));
    let plc = pl.map(|p| pl_col(p, &t.fd, &t.pool));
    for cp in &cols {
        let sc = ColScr::carve_col(&t.pool, &t.fd.sx, dirty, KP, cp.qb, tail_k(), cp.sz.1 > 255);
        column_pl(b, &mut t.fd, cp, &sc, plc.as_ref());
    }
    let pool = t.pool.clone();
    let carve = |sx: &[QubitId]| ColScr::carve(&pool, sx, dirty, KP, QB, tail_k());
    traversal_end_pl(b, &mut t.fd, b0.as_ref(), &last, &carve, plc.as_ref());
    ck(b, "trav post");
    final_consts(b, &t.fd);
    t.parked = parked_of(&t);
    b.free_n(&t.parked);
    // fused-step parity folded into the sign control (unfolded again at the start of the inverse)
    if let Some(fp) = super::nicf_hr::fzp() { b.cx(t.fd.cnt[0], fp); }
    t
}

/// the sign control lane of a parked traversal: cnt[0] (each column one RCF step) or cnt[0] ^ fused parity
pub(crate) fn sign_lane(t: &Trav) -> QubitId {
    super::nicf_hr::fzp().unwrap_or(t.fd.cnt[0])
}

/// Exact inverse of trav_forward (re-acquires the parked qubits, replays every column backwards, frees all).
fn trav_inverse(b: &mut B, t: Trav, dirty: &[QubitId]) {
    trav_inverse_pl(b, t, dirty, None)
}

/// Exact inverse of trav_forward_pl (with `pl`: replays the payload too).
pub(crate) fn trav_inverse_pl(b: &mut B, mut t: Trav, dirty: &[QubitId], pl: Option<&[QubitId]>) {
    for &q in &t.parked {
        b.acquire(q);
    }
    if let Some(fp) = super::nicf_hr::fzp() { b.cx(t.fd.cnt[0], fp); }
    final_consts(b, &t.fd);
    let (cols, b0, last) = col_pars(&from_text(&sched_text()));
    // the end: forward names at its start; traversal_end swaps sy/sx once when b0 is present
    {
        let mut fd = Fd { ring: t.fd.ring.clone(), q: t.fd.q.clone(), sy: t.fd.sy.clone(), sx: t.fd.sx.clone(),
                          ph: t.fd.ph, cnt: t.fd.cnt.clone() };
        if b0.is_some() {
            std::mem::swap(&mut fd.sy, &mut fd.sx);
        }
        let start = (fd.sy.clone(), fd.sx.clone());
        let pool = t.pool.clone();
        let carve = |sx: &[QubitId]| ColScr::carve(&pool, sx, dirty, KP, QB, tail_k());
        let plc = pl.map(|p| pl_col(p, &fd, &t.pool));
        b.begin();
        traversal_end_pl(b, &mut fd, b0.as_ref(), &last, &carve, plc.as_ref());
        let r = b.end();
        b.play(&r, true);
        t.fd.sy = start.0;
        t.fd.sx = start.1;
    }
    for cp in cols.iter().rev() {
        // names at the column's start: every mapped column swapped them once
        if !cp.nomap {
            std::mem::swap(&mut t.fd.sy, &mut t.fd.sx);
        }
        let start = (t.fd.sy.clone(), t.fd.sx.clone());
        let plc = pl.map(|p| pl_col(p, &t.fd, &t.pool));
        let r = rec_col(b, &mut t.fd, cp, &t.pool, dirty, plc.as_ref());
        b.play_tagged(&r);
        t.fd.sy = start.0;
        t.fd.sx = start.1;
    }
    b.x(t.fd.ring[N - 1]);
    b.x(t.fd.sy[0]);
    b.free_n(&t.fd.ring[256..]);
    b.free_n(&t.fd.q);
    b.free_n(&t.fd.sy);
    b.free_n(&t.fd.sx);
    b.free(t.fd.ph);
    b.free_n(&t.pool);
    b.free_n(&super::frogdrop_col::wt());
    if super::frogdrop_sched::fuse_hr() {
        b.free_n(&super::nicf_hr::fz());
        if let Some(fp) = super::nicf_hr::fzp() { b.free(fp); }
        super::nicf_hr::FZP.with(|c| c.set(None));
    }
}

/// Everything a division needs between its forward and inverse traversal.
struct Div {
    t: Trav,
}

/// 1/dx = (-1)^N t_{N-1} with N = C + 2 - cnt (cnt = 1 + idle columns): negate iff cnt[0] ^ (C & 1). Returns the
/// control (qubit, flip) meaning "negate iff qubit ^ flip".
fn sign_ctl(t: &Trav) -> (QubitId, bool) {
    let c = from_text(&sched_text()).cols.len();
    (sign_lane(t), c % 2 == 1)
}

/// Forward traversal on dx (in `xq`): the inverse's magnitude t_{N-1} sits in xq[0..255].
fn div_forward(b: &mut B, xq: &[QubitId], dirty: &[QubitId]) -> (Div, Vec<QubitId>) {
    let t = trav_forward(b, xq, dirty);
    let inv: Vec<QubitId> = t.fd.ring[0..255].to_vec();
    ck(b, "div_forward end");
    (Div { t }, inv)
}

fn div_inverse(b: &mut B, dv: Div, dirty: &[QubitId]) {
    trav_inverse(b, dv.t, dirty);
}

/// z = a * y (mod p), negated iff neg.0 ^ neg.1 (when given), recorded.
fn rec_product_s(b: &mut B, ms: &Ms, z: &[QubitId], a: &[QubitId], y: &[QubitId], neg: Option<(QubitId, bool)>)
                 -> Vec<G> {
    b.begin();
    let mut zz = z.to_vec();
    product(b, ms, &mut zz, a, y);
    let mut pos: Vec<QubitId> = zz.clone();
    for i in 0..256 {
        if pos[i] != z[i] {
            let j = pos.iter().position(|&q| q == z[i]).unwrap();
            b.swap(pos[i], pos[j]);
            pos.swap(i, j);
        }
    }
    if let Some((c, flip)) = neg {
        if flip { b.x(c); }
        ctrl_neg(b, ms, z, Some(c), y);
        if flip { b.x(c); }
    }
    b.end()
}

/// rec_product_s with no clean scratch (flag-free modular adds): for the products made while a traversal is parked.
fn rec_product_nf(b: &mut B, z: &[QubitId], a: &[QubitId], y: &[QubitId], neg: Option<(QubitId, bool)>) -> Vec<G> {
    b.begin();
    let mut zz = z.to_vec();
    product_nf(b, &mut zz, a, y);
    let mut pos: Vec<QubitId> = zz.clone();
    for i in 0..256 {
        if pos[i] != z[i] {
            let j = pos.iter().position(|&q| q == z[i]).unwrap();
            b.swap(pos[i], pos[j]);
            pos.swap(i, j);
        }
    }
    if let Some((c, flip)) = neg {
        if flip { b.x(c); }
        ctrl_neg_nm(b, z, Some(c), y);
        if flip { b.x(c); }
    }
    b.end()
}

/// Parked-traversal product consuming y's top five bits in z[251..256].
/// On entry z[..251] is clean and ylow is the original y[..251]. On exit z
/// is the signed full product while ylow is preserved. Inverse replay restores
/// all five consumed top bits. The explicit clean flag is zero at both ends.
/// Sign borrows only ylow; scaling may temporarily borrow and restore source lanes.
/// The consumed top wires are outputs and are never borrowed.
fn rec_product_consume(b: &mut B, z: &[QubitId], a: &[QubitId], ylow: &[QubitId],
                       neg: Option<(QubitId, bool)>, clean: QubitId) -> Vec<G> {
    assert_eq!(z.len(), 256);
    assert_eq!(a.len(), 255);
    assert_eq!(ylow.len(), 251);
    assert!(ylow.iter().all(|q| !z.contains(q)));
    assert!(!z.contains(&clean) && !a.contains(&clean) && !ylow.contains(&clean));
    b.begin();
    let mut zz = z.to_vec();
    product_consume_five_high_clean(b, &mut zz, a, ylow, clean);
    // Modular doubling may relabel the product lanes. Restore the declared physical
    // output order before conditional sign, measurement phase, or partial transfer.
    let mut pos = zz;
    for i in 0..256 {
        if pos[i] != z[i] {
            let j = pos.iter().position(|&q| q == z[i]).unwrap();
            b.swap(pos[i], pos[j]);
            pos.swap(i, j);
        }
    }
    if let Some((c, flip)) = neg {
        if flip { b.x(c); }
        ctrl_neg_nm(b, z, Some(c), ylow);
        if flip { b.x(c); }
    }
    b.end()
}

/// z = a * y (mod p) recorded, so the caller can uncompute it.
fn rec_product(b: &mut B, ms: &Ms, z: &[QubitId], a: &[QubitId], y: &[QubitId], negate: bool) -> Vec<G> {
    b.begin();
    let mut zz = z.to_vec();
    product(b, ms, &mut zz, a, y);
    let mut pos: Vec<QubitId> = zz.clone();
    for i in 0..256 {
        if pos[i] != z[i] {
            let j = pos.iter().position(|&q| q == z[i]).unwrap();
            b.swap(pos[i], pos[j]);
            pos.swap(i, j);
        }
    }
    if negate {
        ctrl_neg(b, ms, z, None, y);
    }
    b.end()
}

pub fn point_add(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    let x = b.alloc_n(256);
    let y = b.alloc_n(256);
    b.declare_qubits(0, &x);
    b.declare_qubits(1, &y);
    let ox: Vec<BitId> = b.declare_bits(2, 256);
    let oy: Vec<BitId> = b.declare_bits(3, 256);

    // dx, dy
    {
        let ms = Ms::alloc(b);
        let t = b.alloc_n(256);
        load_bits(b, &t, &ox);
        modsub(b, &ms, &x, &t, y[0]);
        load_bits(b, &t, &ox);
        load_bits(b, &t, &oy);
        modsub(b, &ms, &y, &t, x[0]);
        load_bits(b, &t, &oy);
        b.free_n(&t);
        ms.release(b);
    }

    // ---------------- division 1
    ck(b, "-- division 1");
    let (dv, inv) = div_forward(b, &x, &y);
    let sq = sign_ctl(&dv.t);
    // The top five dy bits are reversibly consumed into the product's top wires.
    // Only the preserved low 251 dy bits need measurement erasure and phase repair.
    let m1 = b.fresh_bits(251);
    {
        let zlow = b.alloc_n(251);
        let clean = b.alloc();
        let mut z = zlow.clone();
        z.extend_from_slice(&y[251..256]);
        let r = rec_product_consume(b, &z, &inv, &y[..251], Some(sq), clean);
        b.play(&r, false);
        ck(b, "lambda = inv * dy");
        for i in 0..251 {
            b.hmr_to(y[i], m1[i]);
        }
        for i in 0..251 {
            b.swap(zlow[i], y[i]);
        }
        b.free_n(&zlow);
        b.free(clean);
    }
    div_inverse(b, dv, &y);
    // dy = lambda * dx: recompute, fix the phase of the dy measurement, uncompute
    {
        let ms = Ms::alloc(b);
        let z = b.alloc_n(256);
        let r = rec_product(b, &ms, &z, &y, &x, false);
        b.play(&r, false);
        for i in 0..251 {
            b.z_if(z[i], m1[i]);
        }
        b.play(&r, true);
        b.free_n(&z);
        ms.release(b);
    }

    // ---------------- x: dx' = lambda^2 - dx - 3 ox
    ck(b, "-- x: dx' = lambda^2 - ");
    {
        let ms = Ms::alloc(b);
        ctrl_neg(b, &ms, &x, None, &y);
        let t = b.alloc_n(256);
        for i in 0..256 {
            b.cx(y[i], t[i]);
        }
        let mut yy = y.clone();
        mac(b, &ms, &x, &t, &mut yy);
        assert_eq!(yy, y);
        for i in 0..256 {
            b.cx(y[i], t[i]);
        }
        load_bits(b, &t, &ox);
        for _ in 0..3 {
            modsub(b, &ms, &x, &t, y[0]);
        }
        load_bits(b, &t, &ox);
        b.free_n(&t);
        ms.release(b);
    }
    // ---------------- ndy = -lambda * dx', measure lambda away
    ck(b, "-- ndy = -lambda * dx',");
    let m2 = b.fresh_bits(256);
    {
        let ms = Ms::alloc(b);
        let z = b.alloc_n(256);
        let r = rec_product(b, &ms, &z, &y, &x, true);
        b.play(&r, false);
        ms.release(b);
        for i in 0..256 {
            b.hmr_to(y[i], m2[i]);
        }
        for i in 0..256 {
            b.swap(z[i], y[i]);
        }
        b.free_n(&z);
    }

    // ---------------- division 2: recompute lambda = -ndy / dx' to fix its phase
    ck(b, "-- division 2: recomput");
    let (dv, inv) = div_forward(b, &x, &y);
    let (sqq, sqf) = sign_ctl(&dv.t);
    {
        let zlow = b.alloc_n(251);
        let clean = b.alloc();
        let mut z = zlow.clone();
        z.extend_from_slice(&y[251..256]);
        let r = rec_product_consume(b, &z, &inv, &y[..251], Some((sqq, !sqf)), clean);
        b.play(&r, false);
        // All 256 lambda bits were measured; the consumed-input product exposes
        // all 256 recomputed bits. Its inverse then restores all five original ndy top bits.
        for i in 0..256 {
            b.z_if(z[i], m2[i]);
        }
        b.play(&r, true);
        b.free_n(&zlow);
        b.free(clean);
    }
    div_inverse(b, dv, &y);

    // ---------------- x3 = dx' + ox, y3 = ndy - oy
    ck(b, "-- x3 = dx' + ox, y3 = ");
    {
        let ms = Ms::alloc(b);
        let t = b.alloc_n(256);
        load_bits(b, &t, &ox);
        modadd(b, &ms, &x, &t, y[0]);
        load_bits(b, &t, &ox);
        load_bits(b, &t, &oy);
        modsub(b, &ms, &y, &t, x[0]);
        load_bits(b, &t, &oy);
        b.free_n(&t);
        ms.release(b);
    }
    // Fiat-Shamir nonce: one X X pair (identity) on qubit NONCE; fixed op count, so a nonce scan re-hashes only
    // the tail
    b.x_barrier(QubitId(super::NONCE as u64));
    b.x_barrier(QubitId(super::NONCE as u64));
    ck(b, "end");
    (x, y)
}

// ---------------------------------------------------------------------------------------------------------------
// Payload-division shell (no product register): four traversals.
//   T1: forward traversal on dx carrying the payload (y = dy -> W), conversion W -> lambda
//   T2: inverse traversal without payload (x back to dx)
//   x: dx' = lambda^2 - dx - 3 ox by an in-place squaring Horner (x <- -x / 2^256, then x = 2x + lambda_i lambda)
//   T3: forward traversal on dx' without payload; conversion lambda -> W (inverse)
//   T4: inverse traversal carrying the payload: y = lambda dx' (mod p) (the reversed division multiplies)
//   y3 = -lambda dx' - oy, x3 = dx' + ox

/// lambda from the final payload: W (bit i at p[NP-1-i], in [0, p)), inv = |t_last| (255 lanes), N odd iff
/// cnt0 ^ flip: lambda = N odd ? W + inv + 1 : -(W + inv) (mod p), in place on W. Recorded by the caller.
fn pl_convert(b: &mut B, p: &[QubitId], inv: &[QubitId], cnt0: QubitId, flip: bool, aux: &[QubitId]) {
    use super::payload::NP;
    use super::modp_frogdrop::add_const_exact;
    let w: Vec<QubitId> = (0..256).map(|i| p[NP - 1 - i]).collect();
    let (msk, invtop, dq, one) = (aux[0], aux[1], aux[2], aux[3]);
    let ms = Ms { k: msk };
    let mut inv2: Vec<QubitId> = inv.to_vec();
    inv2.push(invtop);
    // dq = [N odd]
    b.cx(cnt0, dq);
    if flip { b.x(dq); }
    // inv += [N odd] (inv < 2^255: no overflow); borrowed lanes: W and the zero d lane p[0]
    let mut dirt = w.clone();
    dirt.push(p[0]);
    b.begin();
    add_const_exact(b, &inv2, Some(dq), 1, &dirt);
    let incr = b.end();
    b.play(&incr, false);
    b.x(one);
    super::modp_frogdrop::ctrl_modadd(b, &ms, &w, &inv2, one, p[1]);
    b.x(one);
    b.play(&incr, true);
    // N even: negate
    b.x(dq);
    ctrl_neg(b, &ms, &w, Some(dq), &inv2);
    b.x(dq);
    if flip { b.x(dq); }
    b.cx(cnt0, dq);
}

/// Reuse released traversal wires for Horner's reduction. Every old NAF
/// digit acted modulo 2^(32+HEAD), so adding their sum in that same window
/// preserves even a wraparound. The digit at bit zero is absent when
/// adding C-1, which leaves the low control outside the target.
fn sq_horner_reuse(b: &mut B, x: &[QubitId], lam: &[QubitId], d: QubitId, n: usize) {
    use super::lehmer_inv::{add_signed_tail, cadd_fast};
    use super::modp_frogdrop::{C, CMPT, HEAD};
    let cmp = if super::lehmer_pl::low_pareto() { 48 } else { CMPT };
    let end = 32 + HEAD;
    let work = b.alloc_n(n);
    let (k, c, c0, h) = (work[0], work[1], work[2], work[3]);
    let pool = &work[4..];

    let fold = |b: &mut B, z: &[QubitId], ctrl: QubitId, lo: usize, sub: bool| {
        let (constant, carries) = pool.split_at(end - lo);
        let value = if lo == 0 { C } else { C - 1 };
        b.begin();
        for (i, &q) in constant.iter().enumerate() {
            if (value >> (i + lo)) & 1 != 0 { b.cx(ctrl, q); }
        }
        let load = b.end();
        b.play(&load, false);
        b.begin();
        // h is a constant zero sign here. With no tail it is never written.
        add_signed_tail(b, h, c0, &z[lo..end], constant, &[], h, &[], &[], carries);
        let add = b.end();
        b.play(&add, sub);
        b.play(&load, true);
    };

    let mut xv = x.to_vec();
    for &q in x { b.x(q); }
    b.x(c);
    fold(b, &xv, c, 4, true);
    b.x(c);
    // The last halve and first double cancel before the first addition.
    for _ in 1..256 {
        fold(b, &xv, xv[0], 4, true);
        xv.rotate_left(1);
    }
    for i in (0..256).rev() {
        if i != 255 {
            xv.rotate_right(1);
            fold(b, &xv, xv[0], 4, false);
        }
        b.cx(lam[i], c);
        // k is the 257th sum bit, so this XORs in the controlled carry
        // even if a previous truncated comparison left k nonzero.
        xv.push(k);
        cadd_fast(b, c, &xv, lam, 1, c0, h, pool, &[]);
        xv.pop();
        fold(b, &xv, k, 0, false);
        let high = &xv[256 - cmp..];
        for &q in high { b.x(q); }
        super::arith::ttk_carry(b, &lam[256 - cmp..], high, c, k, d);
        for &q in high { b.x(q); }
        b.cx(lam[i], c);
    }
    assert_eq!(xv, x);
    b.free_n(&work);
}

#[cfg(test)]
#[test]
fn lehmer_horner_reuse_matches_original() {
    use super::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(0x601d);
    let mut init = vec![0u64; 720];
    for word in &mut init[..513] { *word = (rng.next() & !3) | 2; }
    let evaluate = |reuse: bool| {
        let mut b = B::new();
        let x = b.alloc_n(256);
        let lam = b.alloc_n(256);
        let d = b.alloc();
        if reuse {
            let old = b.alloc_n(207);
            b.free_n(&old);
        }
        sq_horner(&mut b, &x, &lam, d);
        b.flush_dependency();
        assert!(b.peak <= 720);
        let sim = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
        assert_eq!(sim.phase, 0);
        (sim.q, b.tof)
    };
    let (old, before) = evaluate(false);
    let (new, after) = evaluate(true);
    assert_eq!(old, new);
    assert!(after < before);
    eprintln!("Horner differential: {before} -> {after} T, 64 shots");
}

/// Clean-pool carry-out probe: `out ^= (gate ? 1 : 1) & ((a + d) >= 2^m)` at `1.0 * m` Toffolis (or `ge_probe` fallback).
pub(in crate::point_add) fn add_ovf_probe(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    out: QubitId,
    gate: Option<QubitId>,
    pool: &[QubitId],
    dirty: &[QubitId],
) {
    let m = a.len();
    assert_eq!(d.len(), m);
    if m == 0 { return; }
    if pool.len() < m {
        for &q in a { b.x(q); }
        match gate {
            Some(g) => b.cx(g, out),
            None => b.x(out),
        }
        super::lehmer_inv::ge_probe(b, a, d, out, gate, dirty[0], &dirty[1..]);
        for &q in a { b.x(q); }
        return;
    }
    let anc = &pool[..m];
    b.and_c(a[0], d[0], anc[0]);
    for i in 1..m {
        b.cx(anc[i - 1], a[i]);
        b.cx(anc[i - 1], d[i]);
        b.and_c(a[i], d[i], anc[i]);
        b.cx(anc[i - 1], anc[i]);
    }
    match gate {
        Some(g) => b.ccx(g, anc[m - 1], out),
        None => b.cx(anc[m - 1], out),
    }
    for i in (1..m).rev() {
        b.cx(anc[i - 1], anc[i]);
        b.and_u(a[i], d[i], anc[i]);
        b.cx(anc[i - 1], d[i]);
        b.cx(anc[i - 1], a[i]);
    }
    b.and_u(a[0], d[0], anc[0]);
}

/// Measurement-based uncomputation of `out = [a + d >= 2^m]` (`m >= 2`, `pool.len() >= m - 1`).
/// Uses `Hmr(out)` + conditional `m - 1`-AND carry phase (`0.5 * (m - 1)` expected T vs `m` T!).
fn uncompute_add_ovf_mbu(
    b: &mut B,
    a: &[QubitId],
    d: &[QubitId],
    out: QubitId,
    pool: &[QubitId],
) {
    let m = a.len();
    assert!(m >= 2 && d.len() == m && pool.len() >= m - 1);
    b.row_measure(out);
    b.row_condition(true);
    let start = b.tof;
    let anc = &pool[..m - 1];
    b.and_c(a[0], d[0], anc[0]);
    for i in 1..(m - 1) {
        b.cx(anc[i - 1], a[i]);
        b.cx(anc[i - 1], d[i]);
        b.and_c(a[i], d[i], anc[i]);
        b.cx(anc[i - 1], anc[i]);
    }
    let c = anc[m - 2];
    b.cz(a[m - 1], d[m - 1]);
    b.cz(a[m - 1], c);
    b.cz(d[m - 1], c);
    for i in (1..(m - 1)).rev() {
        b.cx(anc[i - 1], anc[i]);
        b.and_u(a[i], d[i], anc[i]);
        b.cx(anc[i - 1], d[i]);
        b.cx(anc[i - 1], a[i]);
    }
    b.and_u(a[0], d[0], anc[0]);
    b.map_conditional_tof += b.tof - start;
    b.row_condition(false);
}

/// Measurement-based uncomputation of `out = [a_lo + d_full >= 2^m]` (`1 <= k_lo <= m`, `m >= 2`).
fn uncompute_add_ovf_short_mbu(
    b: &mut B,
    a_lo: &[QubitId],
    d_full: &[QubitId],
    out: QubitId,
    pool: &[QubitId],
) {
    let m = d_full.len();
    let k_lo = a_lo.len();
    assert!(m >= 2 && k_lo >= 1 && k_lo <= m && pool.len() >= m - 1);
    if k_lo == m {
        uncompute_add_ovf_mbu(b, a_lo, d_full, out, pool);
        return;
    }
    b.row_measure(out);
    b.row_condition(true);
    let start = b.tof;
    let anc = &pool[..m - 1];
    b.and_c(a_lo[0], d_full[0], anc[0]);
    for i in 1..k_lo {
        b.cx(anc[i - 1], a_lo[i]);
        b.cx(anc[i - 1], d_full[i]);
        b.and_c(a_lo[i], d_full[i], anc[i]);
        b.cx(anc[i - 1], anc[i]);
    }
    for i in k_lo..(m - 1) {
        b.and_c(anc[i - 1], d_full[i], anc[i]);
    }
    b.cz(anc[m - 2], d_full[m - 1]);
    for i in (k_lo..(m - 1)).rev() {
        b.and_u(anc[i - 1], d_full[i], anc[i]);
    }
    for i in (1..k_lo).rev() {
        b.cx(anc[i - 1], anc[i]);
        b.and_u(a_lo[i], d_full[i], anc[i]);
        b.cx(anc[i - 1], d_full[i]);
        b.cx(anc[i - 1], a_lo[i]);
    }
    b.and_u(a_lo[0], d_full[0], anc[0]);
    b.map_conditional_tof += b.tof - start;
    b.row_condition(false);
}

/// Clean-pool carry-out probe when `a_lo` is shorter than `d_full` (implicit zero high bits on `a_lo`):
/// `out ^= (a_lo + d_full >= 2^m)` where `m = d_full.len()`, `1 <= a_lo.len() <= m`.
fn add_ovf_probe_short(
    b: &mut B,
    a_lo: &[QubitId],
    d_full: &[QubitId],
    out: QubitId,
    pool: &[QubitId],
) {
    let m = d_full.len();
    let k_lo = a_lo.len();
    assert!(k_lo >= 1 && k_lo <= m && pool.len() >= m);
    let anc = &pool[..m];
    b.and_c(a_lo[0], d_full[0], anc[0]);
    for i in 1..k_lo {
        b.cx(anc[i - 1], a_lo[i]);
        b.cx(anc[i - 1], d_full[i]);
        b.and_c(a_lo[i], d_full[i], anc[i]);
        b.cx(anc[i - 1], anc[i]);
    }
    for i in k_lo..m {
        b.and_c(anc[i - 1], d_full[i], anc[i]);
    }
    b.cx(anc[m - 1], out);
    for i in (k_lo..m).rev() {
        b.and_u(anc[i - 1], d_full[i], anc[i]);
    }
    for i in (1..k_lo).rev() {
        b.cx(anc[i - 1], anc[i]);
        b.and_u(a_lo[i], d_full[i], anc[i]);
        b.cx(anc[i - 1], d_full[i]);
        b.cx(anc[i - 1], a_lo[i]);
    }
    b.and_u(a_lo[0], d_full[0], anc[0]);
}

/// Exact in-place addition of a compile-time constant (`kbit(j)`) into `dst[0..m]` with optional
/// carry-in `cin_opt` and carry-out XORed into `cout` (`m >= 2`, `anc.len() >= m - 1`).
fn add_const_chunk<F: Fn(usize) -> bool>(
    b: &mut B,
    dst: &[QubitId],
    kbit: F,
    cin_opt: Option<QubitId>,
    cout: QubitId,
    anc: &[QubitId],
) {
    let m = dst.len();
    assert!(m >= 2 && anc.len() >= m - 1);
    let k0 = kbit(0);
    match cin_opt {
        None => {
            if k0 { b.cx(dst[0], anc[0]); }
        }
        Some(cin) => {
            if k0 {
                b.x(dst[0]); b.x(cin);
                b.and_c(dst[0], cin, anc[0]);
                b.x(anc[0]); b.x(cin); b.x(dst[0]);
            } else {
                b.and_c(dst[0], cin, anc[0]);
            }
        }
    }
    for j in 1..(m - 1) {
        if kbit(j) {
            b.x(dst[j]); b.x(anc[j - 1]);
            b.and_c(dst[j], anc[j - 1], anc[j]);
            b.x(anc[j]); b.x(anc[j - 1]); b.x(dst[j]);
        } else {
            b.and_c(dst[j], anc[j - 1], anc[j]);
        }
    }
    let km = kbit(m - 1);
    if km {
        b.x(dst[m - 1]); b.x(anc[m - 2]); b.x(cout);
        b.ccx(dst[m - 1], anc[m - 2], cout);
        b.x(anc[m - 2]); b.x(dst[m - 1]);
    } else {
        b.ccx(dst[m - 1], anc[m - 2], cout);
    }
    b.cx(anc[m - 2], dst[m - 1]);
    if km { b.x(dst[m - 1]); }
    for j in (1..(m - 1)).rev() {
        if kbit(j) {
            b.x(dst[j]); b.x(anc[j - 1]); b.x(anc[j]);
            b.and_u(dst[j], anc[j - 1], anc[j]);
            b.x(anc[j - 1]); b.x(dst[j]);
        } else {
            b.and_u(dst[j], anc[j - 1], anc[j]);
        }
        b.cx(anc[j - 1], dst[j]);
        if kbit(j) { b.x(dst[j]); }
    }
    match cin_opt {
        None => {
            if k0 { b.cx(dst[0], anc[0]); }
        }
        Some(cin) => {
            if k0 {
                b.x(dst[0]); b.x(cin); b.x(anc[0]);
                b.and_u(dst[0], cin, anc[0]);
                b.x(cin); b.x(dst[0]);
            } else {
                b.and_u(dst[0], cin, anc[0]);
            }
            b.cx(cin, dst[0]);
        }
    }
    if k0 { b.x(dst[0]); }
}

/// Read-only carry-out probe against a compile-time constant:
/// With invert_dst this tests dst < K. With no target apply the predicate as a phase.
fn const_ovf_probe<F: Fn(usize) -> bool>(
    b: &mut B,
    dst: &[QubitId],
    kbit: F,
    invert_dst: bool,
    out: Option<QubitId>,
    anc: &[QubitId],
) {
    let m = dst.len();
    assert!(m >= 2 && anc.len() >= m);
    if invert_dst { for &q in dst { b.x(q); } }
    if kbit(0) { b.cx(dst[0], anc[0]); }
    for j in 1..m {
        if kbit(j) {
            b.x(dst[j]); b.x(anc[j - 1]);
            b.and_c(dst[j], anc[j - 1], anc[j]);
            b.x(anc[j]); b.x(anc[j - 1]); b.x(dst[j]);
        } else {
            b.and_c(dst[j], anc[j - 1], anc[j]);
        }
    }
    if let Some(out) = out { b.cx(anc[m - 1], out); } else { b.z(anc[m - 1]); }
    for j in (1..m).rev() {
        if kbit(j) {
            b.x(dst[j]); b.x(anc[j - 1]); b.x(anc[j]);
            b.and_u(dst[j], anc[j - 1], anc[j]);
            b.x(anc[j - 1]); b.x(dst[j]);
        } else {
            b.and_u(dst[j], anc[j - 1], anc[j]);
        }
    }
    if kbit(0) { b.cx(dst[0], anc[0]); }
    if invert_dst { for &q in dst { b.x(q); } }
}

/// Accumulate a 60-bit fold constant in blocks. Each source bit is the XOR
/// of the selected controls. The controls must be disjoint from dst.
/// Store one boundary carry per unfinished block, reloading the same source
/// for its close. The last block needs no outgoing carry.
fn add_fold_blocks(
    b: &mut B, dst: &[QubitId], terms: &[(QubitId, u64)],
    zero: QubitId, pool: &[QubitId],
) {
    add_loaded_blocks(b, dst, zero, pool, |b, offset, src| {
        for (i, &q) in src.iter().enumerate() {
            for &(ctrl, bits) in terms {
                if offset + i < 64 && bits >> (offset + i) & 1 != 0 { b.cx(ctrl, q); }
            }
        }
    });
}

fn add_loaded_blocks(
    b: &mut B, dst: &[QubitId], mut cin: QubitId, mut bank: &[QubitId],
    load: impl Fn(&mut B, usize, &[QubitId]),
) {
    let mut pos = 0;
    let mut blocks = Vec::new();
    while pos < dst.len() {
        let len = (bank.len() / 2).min(dst.len() - pos);
        assert!(len > 0, "insufficient fold bank");
        let (carry, src) = bank.split_at(bank.len() - len);
        let target = &dst[pos..pos + len];
        load(b, pos, src);
        if pos + len == dst.len() {
            super::row_add::signed_block(b, target, src, cin, None, carry);
        } else {
            let id = b.open_map_carry(target, src, cin, None, carry);
            blocks.push((id, pos, src));
            cin = carry[0];
            bank = &bank[1..];
        }
        load(b, pos, src);
        pos += len;
    }
    for (id, offset, src) in blocks.into_iter().rev() {
        load(b, offset, src);
        b.close_map_carry(id);
        load(b, offset, src);
    }
}

// The addend is a string of linear functions of the fold controls.
// A repeated source needs no fanout wire, even when it is an XOR.
#[derive(Clone, Copy)]
pub(in crate::point_add) struct FoldBit(pub(in crate::point_add) Option<QubitId>, pub(in crate::point_add) Option<QubitId>);

impl FoldBit {
    pub(in crate::point_add) fn xor_into(self, b: &mut B, q: QubitId) {
        if let Some(s) = self.0 { b.cx(s, q); }
        if let Some(s) = self.1 { b.cx(s, q); }
    }
}

// Majority = d XOR ((x XOR d) AND (incoming XOR d)). Restore both
// controls before the next bit, including when the source repeats.
pub(in crate::point_add) fn narrow_maj(b: &mut B, x: QubitId, d: FoldBit, cin: Option<QubitId>, out: QubitId, fresh: bool) {
    let and = |b: &mut B, y| if fresh { b.and_c(x, y, out); } else { b.ccx(x, y, out); };
    if let Some(c) = cin {
        d.xor_into(b, x);
        d.xor_into(b, c);
        and(b, c);
        d.xor_into(b, c);
        d.xor_into(b, x);
        d.xor_into(b, out);
    } else if let Some(s) = d.0 {
        if let Some(t) = d.1 { b.cx(t, s); }
        and(b, s);
        if let Some(t) = d.1 { b.cx(t, s); }
    }
}

/// The carry into bit i is x[i] XOR d[i] XOR sum[i]. After writing
/// the sum, turn the spent carry into the old x[i] using only CNOTs.
/// Its X mask can then be corrected *after* any exact inverse adder.
/// This lets the outward Horner fold use just two alternating wires.
#[derive(Clone)]
pub(in crate::point_add) struct PhaseFold {
    pub(in crate::point_add) target: Vec<QubitId>,
    pub(in crate::point_add) source: Vec<FoldBit>,
    // At work=4 the fold can lend its duplicate magnitude control.
    pub(in crate::point_add) duplicate: Option<(QubitId, QubitId, QubitId)>,
    pub(in crate::point_add) bank: Vec<QubitId>,
    pub(in crate::point_add) masks: Vec<BitId>,
    pub(in crate::point_add) undo: Option<Vec<super::builder::G>>,
    pub(in crate::point_add) dirty_high: Vec<QubitId>,
    pub(in crate::point_add) carry_out: bool,
}

// Add the magnitude to the complemented sum to recover the input.
// Keep one carry per block, using a repeated linear source directly.
// The measured boundary is [block sum < source + incoming]. Compute
// just its phase on the complemented output, then reuse its work bank.
pub(in crate::point_add) fn fold_return(b: &mut B, x: &[QubitId], src: &[FoldBit], cin: Option<QubitId>, bank: &[QubitId]) {
    let last = x.len() <= bank.len() + 2;
    let n = if last { x.len() - 1 } else { bank.len() };
    assert!(n != 0);
    let incoming = |i: usize| if i == 0 { cin } else { Some(bank[i-1]) };
    b.begin();
    for i in 0..n-1 { narrow_maj(b, x[i], src[i], incoming(i), bank[i], true); }
    let tape = b.end();
    b.play(&tape, false);
    let out = if last { x[n] } else { bank[n-1] };
    narrow_maj(b, x[n-1], src[n-1], incoming(n-1), out, !last);
    if last { src[n].xor_into(b, x[n]); }
    for i in (0..n).rev() {
        if i+1 < n {
            b.begin();
            narrow_maj(b, x[i], src[i], incoming(i), bank[i], true);
            let maj = b.end();
            b.play(&maj, true);
        }
        if let Some(c) = incoming(i) { b.cx(c, x[i]); }
        src[i].xor_into(b, x[i]);
    }
    if last { return; }
    fold_return(b, &x[n..], &src[n..], Some(out), &bank[..n-1]);
    b.row_measure(out);
    b.row_condition(true);
    for &q in &x[..n] { b.x(q); }
    b.play(&tape, false);
    let i = n-1;
    // The final majority phase is the XOR of its three pair products.
    if let Some(c) = incoming(i) { b.cz(c, x[i]); }
    for d in [src[i].0, src[i].1].into_iter().flatten() {
        b.cz(d, x[i]);
        if let Some(c) = incoming(i) { b.cz(c, d); }
    }
    b.play(&tape, true);
    for &q in &x[..n] { b.x(q); }
    b.row_condition(false);
}

// Price a sum with an explicit outgoing bit in half-Toffolis. A split
// holds one clean carry while both halves use the rest of the bank.
// After the upper sum, measuring that carry frees the entire bank for
// its conditional phase. A phase split only computes the low prefix,
// then replays it backwards after changing the phase of the suffix.
struct FoldPlan {
    sum: Vec<Vec<usize>>,
    phase: Vec<Vec<usize>>,
}

fn fold_plan() -> &'static FoldPlan {
    static PLAN: std::sync::OnceLock<FoldPlan> = std::sync::OnceLock::new();
    PLAN.get_or_init(|| {
        const INF: usize = 100000;
        let mut sum = vec![vec![0; 81]; 14];
        let mut phase = sum.clone();
        let mut s = vec![vec![INF; 81]; 14];
        let mut p = s.clone();
        for a in 0..14 {
            for n in 1..=80 {
                if n <= a + 1 {
                    p[a][n] = n - 1;
                    s[a][n] = 2 * n;
                } else if a > 0 {
                    for k in 1..=a {
                        let cost = 2 * k - 1 + p[a - 1][n - k];
                        if cost < p[a][n] {
                            p[a][n] = cost;
                            phase[a][n] = k;
                        }
                    }
                    for k in 1..n {
                        let cost = s[a - 1][k] + s[a - 1][n - k] + p[a][k];
                        if cost < s[a][n] {
                            s[a][n] = cost;
                            sum[a][n] = k;
                        }
                    }
                }
            }
        }
        assert!(s[7][79] < INF);
        FoldPlan { sum, phase }
    })
}

// Apply (-1)^carry without materializing the last majority. All wires
// in bank are scratch, including the freshly measured boundary bit.
fn fold_carry_phase(b: &mut B, x: &[QubitId], d: &[FoldBit], cin: Option<QubitId>, bank: &[QubitId]) {
    let split = fold_plan().phase[bank.len()][x.len()];
    let n = if split == 0 { x.len() - 1 } else { split };
    let carry = |i: usize| if i == 0 { cin } else { Some(bank[i-1]) };
    b.begin();
    for i in 0..n { narrow_maj(b, x[i], d[i], carry(i), bank[i], true); }
    let open = b.end();
    b.play(&open, false);
    if split == 0 {
        if let Some(c) = carry(n) { b.cz(c, x[n]); }
        for bit in [d[n].0, d[n].1].into_iter().flatten() {
            b.cz(bit, x[n]);
            if let Some(c) = carry(n) { b.cz(c, bit); }
        }
    } else {
        // Retain the boundary and give the interior back to the suffix.
        b.begin();
        for i in 0..n-1 { narrow_maj(b, x[i], d[i], carry(i), bank[i], true); }
        let inner = b.end();
        b.play(&inner, true);
        let spare = [&bank[..n-1], &bank[n..]].concat();
        fold_carry_phase(b, &x[n..], &d[n..], carry(n), &spare);
        b.play(&inner, false);
    }
    b.play(&open, true);
}

pub(in crate::point_add) fn fold_segment(
    b: &mut B, x: &[QubitId], d: &[FoldBit], cin: Option<QubitId>, out: QubitId, bank: &[QubitId],
) {
    let n = x.len();
    let k = fold_plan().sum[bank.len()][n];
    if k > 0 {
        let (&mid, work) = bank.split_first().unwrap();
        fold_segment(b, &x[..k], &d[..k], cin, mid, work);
        fold_segment(b, &x[k..], &d[k..], Some(mid), out, work);
        b.row_measure(mid);
        b.row_condition(true);
        for &q in &x[..k] { b.x(q); }
        fold_carry_phase(b, &x[..k], &d[..k], cin, bank);
        for &q in &x[..k] { b.x(q); }
        b.row_condition(false);
        return;
    }
    assert!(n <= bank.len() + 1);
    let carry = |i: usize| if i == 0 { cin } else { Some(bank[i-1]) };
    for i in 0..n-1 { narrow_maj(b, x[i], d[i], carry(i), bank[i], true); }
    // out can be the top result bit. Only internal carries admit MBU.
    narrow_maj(b, x[n-1], d[n-1], carry(n-1), out, false);
    for i in (0..n).rev() {
        if i+1 < n {
            b.begin();
            narrow_maj(b, x[i], d[i], carry(i), bank[i], true);
            let maj = b.end();
            b.play(&maj, true);
        }
        if let Some(c) = carry(i) { b.cx(c, x[i]); }
        d[i].xor_into(b, x[i]);
    }
}

// For an addition with a recorded matching subtraction, measure
// each incoming carry XOR the partial sum. The masks belong to the original
// target, which is restored exactly before the phase corrections.
// If the subtraction comes first, conjugate by bitwise complement.
pub(super) fn paired_sum(
    b: &mut B, dst: &[QubitId], src: &[QubitId], bank: [QubitId; 2],
    inverse: bool, undo: Vec<super::builder::G>,
) {
    let masks = b.fresh_bits(dst.len() - 1);
    if inverse { for &q in dst { b.x(q); } }
    b.begin();
    b.phase_fold(PhaseFold {
        target: dst.to_vec(), bank: bank.to_vec(), masks,
        duplicate: None, dirty_high: Vec::new(), undo: Some(undo), carry_out: false,
        source: (0..dst.len()).map(|i| FoldBit(src.get(i).copied(), None)).collect(),
    });
    let sum = b.end();
    b.play(&sum, inverse);
    if inverse { for &q in dst { b.x(q); } }
}

impl PhaseFold {
    // Two low segments leave two boundary carries. The sparse suffix
    // has just the two magnitude bits at 32 and 33. For each bank size
    // choose the cheapest prefix lengths ending in 11..=32, charging
    // four Toffolis per remaining bit in the two dirty additions.
    fn split_return(&self, b: &mut B) {
        let bank = &self.bank;
        let x = &self.target;
        let d = &self.source;
        let (mid, stop) = match bank.len() {
            4 => (8, 12),
            5 => (15, 23),
            6 => (19, 32),
            _ => unreachable!(),
        };
        fold_segment(b, &x[..mid], &d[..mid], None, bank[0], &bank[1..]);
        fold_segment(b, &x[mid..stop], &d[mid..stop], Some(bank[0]), bank[1], &bank[2..]);
        fold_high(b, x, stop, bank[1], d[32].0.unwrap(), d[33].0.unwrap(),
                  &bank[2..], &self.dirty_high, |_| {});
        for (i, range, cin) in [(1, mid..stop, Some(bank[0])), (0, 0..mid, None)] {
            b.row_measure(bank[i]);
            b.row_condition(true);
            for &q in &x[range.clone()] { b.x(q); }
            fold_carry_phase(b, &x[range.clone()], &d[range.clone()], cin, &bank[i..]);
            for &q in &x[range] { b.x(q); }
            b.row_condition(false);
        }
    }

    pub(super) fn emit(&self, b: &mut B, inverse: bool) {
        let x = &self.target;
        let d = &self.source;
        if inverse {
            if let Some(undo) = &self.undo {
                b.play(undo, true);
            } else {
                for &q in x { b.x(q); }
                if !self.dirty_high.is_empty() {
                    self.split_return(b);
                } else if (super::lehmer_pl::tail_band() && x.len() == 80 && (7..=13).contains(&self.bank.len()))
                    || ((60..=80).contains(&x.len()) && (7..=13).contains(&self.bank.len()))
                {
                    let last = x.len() - 1;
                    fold_segment(b, &x[..last], &d[..last], None, x[last], &self.bank);
                    d[last].xor_into(b, x[last]);
                } else {
                    fold_return(b, x, d, None, &self.bank);
                }
                for &q in x { b.x(q); }
            }
            for (&q, &mask) in x[1..].iter().zip(&self.masks) { b.z_if(q, mask); }
            return;
        }
        let mut cin = self.bank[0];
        narrow_maj(b, x[0], d[0], None, cin, true);
        d[0].xor_into(b, x[0]);
        // At minimum width, corrected bit zero XOR addend[0] XOR
        // (k & sig) is exactly 'one'. Lend the duplicate to the ladder.
        let mut cout = if let Some((one, sig, low)) = self.duplicate {
            b.ccx(d[0].0.unwrap(), sig, x[0]);
            b.cx(low, x[0]);
            b.cx(x[0], one);
            one
        } else { self.bank[1] };
        for i in 1..x.len() {
            let mut bit = d[i];
            if let Some((one, _, _)) = self.duplicate {
                if bit.0 == Some(one) { bit.0 = Some(x[0]); }
            }
            if i+1 < x.len() || self.carry_out { narrow_maj(b, x[i], bit, Some(cin), cout, true); }
            b.cx(cin, x[i]);
            b.cx(x[i], cin);
            b.hmr_to(cin, self.masks[i-1]);
            bit.xor_into(b, x[i]);
            std::mem::swap(&mut cin, &mut cout);
        }
        if let Some((one, sig, low)) = self.duplicate {
            b.cx(x[0], one);
            b.cx(low, x[0]);
            b.ccx(d[0].0.unwrap(), sig, x[0]);
        }
    }
}

// Each short prefix leaves just its last carry live for the suffix.
// Uncompute the interior immediately to reuse those clean wires.
fn clean_carry(b: &mut B, x: &[QubitId], d: &[FoldBit], cin: Option<QubitId>,
               out: QubitId, bank: &[QubitId]) {
    let last = if x.len() <= bank.len() + 1 { x.len() - 1 } else { bank.len() - 1 };
    let mut c = cin;
    b.begin();
    for i in 0..last {
        narrow_maj(b, x[i], d[i], c, bank[i], true);
        c = Some(bank[i]);
    }
    let prefix = b.end();
    b.play(&prefix, false);
    let done = last + 1 == x.len();
    let target = if done { out } else { bank[last] };
    narrow_maj(b, x[last], d[last], c, target, true);
    b.play(&prefix, true);
    if !done {
        clean_carry(b, &x[last+1..], &d[last+1..], Some(target), out, &bank[..last]);
        b.play(&prefix, false);
        b.begin();
        narrow_maj(b, x[last], d[last], c, target, true);
        let finish = b.end();
        b.play(&finish, true);
        b.play(&prefix, true);
    }
}

fn narrow_carry(b: &mut B, x: &[QubitId], d: &[FoldBit], out: QubitId,
                bank: &[QubitId], dirty: &[QubitId]) {
    if x.len() <= 1 + bank.len() * (bank.len() + 1) / 2 {
        return clean_carry(b, x, d, None, out, bank);
    }
    // Dirty ladder. A downward sweep cancels the dirty part of
    // each incoming carry against the next upward sweep.
    let last = x.len() - 1;
    let wire = |i| if i == last { out } else { dirty[i] };
    let propagate = |b: &mut B, i: usize| {
        d[i].xor_into(b, x[i]);
        b.ccx(x[i], wire(i - 1), wire(i));
        d[i].xor_into(b, x[i]);
    };
    if last > 0 { propagate(b, last); }
    b.begin();
    for i in (1..last).rev() { propagate(b, i); }
    for i in 0..last {
        narrow_maj(b, x[i], d[i], i.checked_sub(1).map(wire), wire(i), false);
    }
    let prefix = b.end();
    b.play(&prefix, false);
    narrow_maj(b, x[last], d[last], last.checked_sub(1).map(wire), out, false);
    b.play(&prefix, true);
}

// Split an addition at a carry boundary. The two independent smaller
// sums run after the carry is erased, and both reuse the entire bank.
pub(in crate::point_add) fn narrow_sum(b: &mut B, x: &[QubitId], d: &[FoldBit], bank: &[QubitId], dirty: &[QubitId]) {
    let Some(first) = d.iter().position(|s| s.0.is_some()) else { return };
    let (x, d) = (&x[first..], &d[first..]);
    let n = x.len();
    if n <= bank.len() + 2 {
        let mut carries = Vec::new();
        for i in 0..n.saturating_sub(1) {
            let prev = i.checked_sub(1).map(|j| bank[j]);
            if i + 2 == n {
                narrow_maj(b, x[i], d[i], prev, x[i+1], false);
            } else {
                b.begin();
                narrow_maj(b, x[i], d[i], prev, bank[i], true);
                let carry = b.end();
                b.play(&carry, false);
                carries.push(carry);
            }
        }
        for i in (0..n).rev() {
            if i < carries.len() { b.play(&carries[i], true); }
            d[i].xor_into(b, x[i]);
            if i > 0 && i + 1 < n { b.cx(bank[i-1], x[i]); }
        }
        return;
    }
    let used = d.iter().rposition(|s| s.0.is_some()).unwrap() + 1;
    if used == 1 || bank.is_empty() {
        for (i, bit) in d.iter().enumerate() {
            if let Some(s) = bit.0 {
                if let Some(t) = bit.1 { b.cx(t, s); }
                super::frogdrop::inc_mixed(b, s, &x[i..], bank, dirty);
                if let Some(t) = bit.1 { b.cx(t, s); }
            }
        }
        return;
    }
    // Finish a short prefix before the next isolated power of two.
    // One carry crosses the zero run, independent of the popcount.
    let split = (n / 2).min(used);
    let (lo, hi) = x.split_at(split);
    let (ld, hd) = d.split_at(split);
    b.begin();
    narrow_carry(b, lo, ld, bank[0], &bank[1..], dirty);
    let carry = b.end();
    b.play(&carry, false);
    super::frogdrop::inc_mixed(b, bank[0], hi, &bank[1..], dirty);
    b.play(&carry, true);
    narrow_sum(b, hi, hd, bank, dirty);
    narrow_sum(b, lo, ld, bank, dirty);
}

/// Add the incoming carry at start and the two magnitude bits at
/// 32 and 33 in one pass over the high limb. Subtracting a dirty word
/// and its complement increments [carry, high] by one. At the two
/// magnitude positions substitute (!bit, 0) for (d, !d), increasing
/// the result by bit times its weight. Both additions restore their
/// sources, including all the borrowed wires.
pub(in crate::point_add) fn fold_high(b: &mut B, z: &[QubitId], start: usize, carry: QubitId, one: QubitId, two: QubitId,
             zero: &[QubitId], dirty: &[QubitId], release: impl FnOnce(&mut B)) {
    use super::arith::ttk_add;
    let pos = 33 - start;
    let dst = [&[carry][..], &z[start..]].concat();
    let mut src = dirty[..dst.len()].to_vec();
    src[pos] = one;
    src[pos + 1] = two;
    for &q in &dst { b.x(q); }
    b.x(one);
    b.x(two);
    ttk_add(b, &src, &dst, None, None);
    b.x(two);
    b.x(one);
    release(b);
    src[pos] = zero[0];
    src[pos + 1] = zero[1];
    for (i, &q) in src.iter().enumerate() {
        if i != pos && i != pos + 1 { b.x(q); }
    }
    ttk_add(b, &src, &dst, None, None);
    for (i, &q) in src.iter().enumerate() {
        if i != pos && i != pos + 1 { b.x(q); }
    }
    for &q in &dst[1..] { b.x(q); }
}

/// Add a sparse classical constant with a small clean bank. Each signed
/// digit borrows the same restored dirty suffix. No carry is dropped inside
/// the requested destination, even if the clean bank is empty.
pub(in crate::point_add) fn narrow_constant(
    b: &mut B, dst: &[QubitId], mut value: super::frogdrop_sched::N,
    gate: Option<QubitId>, bank: &[QubitId], dirty: &[QubitId],
) {
    use super::frogdrop_sched::N;
    if gate.is_none() && bank.len() >= 2 {
        b.x(bank[0]);
        let src: Vec<_> = (0..dst.len()).map(|i| FoldBit(value.bit(i).then_some(bank[0]), None)).collect();
        narrow_sum(b, dst, &src, &bank[1..], dirty);
        b.x(bank[0]);
        return;
    }
    for i in 0..dst.len() {
        if value.bit(0) {
            let neg = value.bit(1);
            if neg { value += N::from(1); } else { value -= N::from(1); }
            let (ctrl, work) = if let Some(q) = gate { (q, bank) } else { (bank[0], &bank[1..]) };
            b.begin();
            if gate.is_none() { b.x(ctrl); }
            super::frogdrop::inc_mixed(b, ctrl, &dst[i..], work, dirty);
            if gate.is_none() { b.x(ctrl); }
            let tape = b.end();
            b.play(&tape, neg);
        }
        value >>= 1;
        if value == N::ZERO { break; }
    }
}

/// A fixed translation keeps runs of leading zeros and near-p addends
/// away from the same top comparison boundary for hundreds of rounds.
/// These are the first eight SHA-256 initial words, used only as a
/// reproducible dense field element, independent of the input.
fn horner_shift() -> super::frogdrop_sched::N {
    super::frogdrop_sched::N::from_limbs([
        0x1f83d9ab5be0cd19, 0x510e527f9b05688c,
        0x3c6ef372a54ff53a, 0x6a09e667bb67ae85, 0, 0,
    ])
}

/// Full-width field subtraction by a nonzero constant, or reflection
/// about that constant. With radix D, load K+1 into ~z for K-z and
/// D-K into z for z-K. Subtract C on borrow. The corrected answer is
/// >= K+1 (reflection) or >= p-K (subtraction) exactly on that branch.
/// Measure the flag and pay for the full comparison only on mask one.
pub(in crate::point_add) fn field_difference(
    b: &mut B, z: &[QubitId], k: super::frogdrop_sched::N, reflect: bool,
    work: &[QubitId], dirty: &[QubitId],
) {
    use super::frogdrop_sched::{p, N};
    use super::modp_frogdrop::C;
    assert!(!b.is_recording() && work.len() >= 132, "field_difference needs >= 132 work wires (got {})", work.len());
    assert!(k > N::ZERO && k < p());
    let (flag, c0, h, pool) = (work[0], work[1], work[2], &work[3..]);
    let radix: N = N::from(1) << 256;
    let (load, threshold) = if reflect {
        for &q in z { b.x(q); }
        (k + N::from(1), k + N::from(1))
    } else {
        (radix - k, p() - k)
    };
    let split = if pool.len() >= 225 { 32usize } else { 128usize };
    // With fewer than 256 carry wires, split off a low limb. After
    // addition its carry is exactly [new_low < load_low].
    if pool.len() >= 256 {
        add_const_chunk(b, z, |i| load.bit(i), None, flag, pool);
    } else {
        add_const_chunk(b, &z[..split], |i| load.bit(i), None, c0, pool);
        add_const_chunk(b, &z[split..], |i| load.bit(split + i), Some(c0), flag, pool);
        const_ovf_probe(b, &z[..split], |i| load.bit(i), true, Some(c0), pool);
    }
    b.x(flag);
    let (constant, carries) = pool.split_at(33);
    let load_c = |b: &mut B| {
        for (i, &q) in constant.iter().enumerate() {
            if C >> i & 1 != 0 { b.cx(flag, q); }
        }
    };
    load_c(b);
    super::lehmer_inv::add_unsigned(b, z, constant, true, c0, h, carries, dirty);
    load_c(b);
    let test = radix - threshold;
    b.row_measure(flag);
    b.row_condition(true);
    let start = b.tof;
    if pool.len() >= 256 {
        const_ovf_probe(b, z, |i| test.bit(i), false, None, pool);
    } else {
        // Prepend the low carry as a bit of weight one. Adding one
        // there propagates it into the upper limb iff the bit is set.
        let high = [&[c0][..], &z[split..]].concat();
        const_ovf_probe(b, &z[..split], |i| test.bit(i), false, Some(c0), pool);
        const_ovf_probe(b, &high, |i| i == 0 || test.bit(split - 1 + i), false, None, pool);
        const_ovf_probe(b, &z[..split], |i| test.bit(i), false, Some(c0), pool);
    }
    b.map_conditional_tof += b.tof - start;
    b.row_condition(false);
}

/// Subtract S = 2^255 R mod p exactly. No carry window at this boundary:
/// the answer may be 0, 1, a power of two or arbitrarily close to p.
fn remove_horner_shift(b: &mut B, z: &[QubitId], work: &[QubitId], dirty: &[QubitId], keep_borrow: bool) {
    use super::frogdrop_sched::p;
    let mut shift = horner_shift();
    for _ in 0..255 { shift = (shift + shift) % p(); }
    if work.len() >= 259 && !b.is_recording() && super::lehmer_pl::staged_v4() {
        return field_difference(b, z, shift, false, work, dirty);
    }
    subtract_translation(b, z, work, dirty, shift, keep_borrow);
}

fn subtract_translation(b: &mut B, z: &[QubitId], work: &[QubitId], dirty: &[QubitId], shift: super::frogdrop_sched::N, keep_borrow: bool) {
    use super::frogdrop_sched::N;
    use super::modp_frogdrop::C;
    let (flag, zero, bank) = (work[0], work[1], &work[2..]);
    let radix = N::from(1u64) << 256;
    if work.len() < 7 && super::lehmer_pl::lehmer_q_cap() < 775 && (!keep_borrow || bank.len() < 2) {
        // Use all wires for the dense sum before making the borrow
        // live. Its value is the carry when adding S back to the low
        // result. After correction it is the carry of adding S+C.
        narrow_constant(b, z, radix - shift, None, work, dirty);
        let probe = |b: &mut B, value: N| {
            b.x(zero);
            let src: Vec<_> = (0..256).map(|i| FoldBit(value.bit(i).then_some(zero), None)).collect();
            narrow_carry(b, z, &src, flag, bank, dirty);
            b.x(zero);
        };
        probe(b, shift);
        b.begin();
        narrow_constant(b, z, N::from(C), Some(flag), &work[1..], dirty);
        let correction = b.end();
        b.play(&correction, true);
        if !keep_borrow { probe(b, shift + N::from(C)); }
        return;
    }
    let add = |b: &mut B, dst: &[QubitId], k: N, gate: Option<QubitId>| {
        if work.len() < 24 {
            return narrow_constant(b, dst, k, gate, &work[1..], dirty);
        }
        let load = |b: &mut B, offset: usize, src: &[QubitId]| {
            for (i, &q) in src.iter().enumerate() {
                if k.bit(offset + i) {
                    if let Some(g) = gate { b.cx(g, q); } else { b.x(q); }
                }
            }
        };
        // Split long constants only when the triangular bank cannot
        // carry through all the bits. Keep a flag between 64-bit chunks
        // and undo its computation before replaying the low sum alone.
        let chunk = if bank.len() >= 33 { dst.len() } else { 64 };
        let mut pending = Vec::new();
        let mut cin = zero;
        for (j, part) in dst.chunks(chunk).enumerate() {
            let at = j * chunk;
            let more = at + part.len() < dst.len();
            let pool = &bank[j + usize::from(more)..];
            let mut out = part.to_vec();
            if more { out.push(bank[j]); }
            let fill = |b: &mut B, pos, src: &[QubitId]| {
                let take = src.len().min(part.len().saturating_sub(pos));
                load(b, at + pos, &src[..take]);
            };
            b.begin();
            add_loaded_blocks(b, &out, cin, pool, fill);
            let tape = b.end();
            b.play(&tape, false);
            if more {
                pending.push((at, part, cin, pool, tape));
                cin = bank[j];
            }
        }
        for (at, part, cin, pool, tape) in pending.into_iter().rev() {
            b.play(&tape, true);
            add_loaded_blocks(b, part, cin, pool, |b, pos, src| load(b, at + pos, src));
        }
    };
    // The dense subtraction and the conditional C correction each
    // have two clean carry wires. Stream both on the outward path.
    let paired_add = |b: &mut B, dst: &[QubitId], k: N, gate: Option<QubitId>| {
        if !keep_borrow { return add(b, dst, k, gate); }
        b.begin();
        if gate.is_none() { b.x(zero); }
        add(b, dst, k, gate);
        if gate.is_none() { b.x(zero); }
        let undo = b.end();
        if gate.is_none() { b.x(zero); }
        let source = (0..dst.len()).map(|i| {
            FoldBit(k.bit(i).then_some(gate.unwrap_or(zero)), None)
        }).collect();
        let masks = b.fresh_bits(dst.len() - 1);
        b.phase_fold(PhaseFold { carry_out: false,
            target: dst.to_vec(), source, duplicate: None, bank: bank.to_vec(), masks,
            undo: Some(undo), dirty_high: Vec::new(),
        });
        if gate.is_none() { b.x(zero); }
    };
    let mut extended = z.to_vec();
    extended.push(flag);
    paired_add(b, &extended, radix - shift, None);
    // Low word = z - S mod 2^256. Subtract C on borrow.
    b.x(flag);
    for &q in z { b.x(q); }
    paired_add(b, z, N::from(C), Some(flag));
    for &q in z { b.x(q); }
    // A phase-only product can keep the borrow through the diagonal.
    // The recorded adjoint consumes it along with the translated sum.
    if keep_borrow { return; }
    // Borrow iff corrected result >= p - S. XOR the carry of
    // z + S + C into flag, then restore the low word alone.
    let test = shift + N::from(C);
    add(b, &extended, test, None);
    b.begin();
    add(b, z, test, None);
    let low = b.end();
    b.play(&low, true);
}

#[path = "tight_product.rs"]
pub(in crate::point_add) mod tight_product;
pub(super) use tight_product::{inverse_reflection, prefix_product, product as tight_product, product_phase_bits, ratio_product};

pub(super) fn staged_product(
    b: &mut B, z: &[QubitId], a: &[QubitId], addend: &[QubitId],
    work: usize, invert: bool, paired: bool,
) {
    mul_mod_p_signed_ex(b, z, a, addend, true, false, invert, work, &[], &[], true, paired, None, None);
}

/// Staged only. Each bit of a is consumed once as a signed digit.
/// Return the same mask layout as measuring the whole register at the end.
pub(super) fn staged_product_consume(
    b: &mut B, z: &[QubitId], a: &[QubitId], addend: &[QubitId],
    work: usize, masks: &[BitId],
) {
    assert!(!b.is_recording() && a.len() == masks.len());
    mul_mod_p_signed_ex(b, z, a, addend, true, false, false, work, &[], &[], true, false, Some(masks), None);
}

/// Signed-binary Horner modular multiply-accumulate:
///   - `z_is_zero == true`: `z` starts at `|0>`, exits with `z = (a * b) mod p` (`~90k T`!).
///     Call with `invert = true` when `z == a * b (mod p)` to erase `z -> |0>` in `~90k T`!
///   - `z_is_zero == false` (`negate_z == true`): `z <- (a * b - z) mod p` (exact replacement for `sq_horner` when `a == b`!).
/// Uses signed digits `(2*a_i - 1) in {-1, +1}` with `add_signed_tail` (`1.0 * 256` T/round vs `2.0 * 256` T/round!).
pub(crate) fn mul_mod_p_signed(
    b: &mut B,
    z: &[QubitId],
    a: &[QubitId],
    addend: &[QubitId],
    z_is_zero: bool,
    negate_z: bool,
    invert: bool,
    scratch_n: usize,
    dirty: &[QubitId],
) {
    mul_mod_p_signed_ex(b, z, a, addend, z_is_zero, negate_z, invert, scratch_n, &[], dirty, false, false, None, None);
}

pub(crate) fn mul_mod_p_signed_ex(
    b: &mut B,
    z: &[QubitId],
    a: &[QubitId],
    addend: &[QubitId],
    z_is_zero: bool,
    negate_z: bool,
    invert: bool,
    scratch_n: usize,
    extra_clean: &[QubitId],
    dirty: &[QubitId],
    shifted: bool,
    paired: bool,
    consume: Option<&[BitId]>,
    initialized: Option<Vec<QubitId>>,
) {
    use super::lehmer_inv::{add_signed_tail, add_unsigned};
    use super::modp_frogdrop::C;
    let end = tight_product::fold_width();
    // Shot 8195 crosses a carry boundary in 3*x. With 28 through 30
    // leading bits, 3*top(x) is one short in the acc[258] phase test.
    // Keep twenty more bits in both directions of the staged product.
    let cap = super::lehmer_pl::lehmer_q_cap();
    let guard = if super::lehmer_pl::low_pareto()
        || (shifted && super::lehmer_pl::staged_v4() && (750..=780).contains(&cap))
    {
        48usize
    } else if consume.is_some()
        && matches!(cap, 880 | 890 | 900 | 960 | 1000 | 1040 | 1080 | 1480)
    {
        32usize
    } else {
        28usize
    };
    let offset = 256 - guard;
    let total_scratch = scratch_n + extra_clean.len();
    // 4 controls + 4 fold flags + 16 block wires. For a bank of 15
    // the available block lengths sum to 56, so use 16 (capacity 64).
    // Only the shifted zero-target product can borrow the addend for
    // narrow folds and translation. Its four controls stay disjoint.
    // The nonzero-target halving path still needs its full 120-wire pool.
    let min_work = 4 + if shifted && z_is_zero { 0 } else if z_is_zero { 4 + 16 } else { 2 * end };
    assert!(total_scratch >= min_work, "mul_mod_p_signed needs >= {min_work} scratch qubits");
    let allocated = b.alloc_n(scratch_n);
    // A paired translation keeps its borrow live on work[0] until
    // replay. Put the loan first only then, so the owned bank is
    // clean at free_n. In a resumed consumer all four controls are lent.
    let work = if paired && shifted {
        [extra_clean, &allocated].concat()
    } else {
        [&allocated[..], extra_clean].concat()
    };
    let (k, sub, c0, h) = (work[0], work[1], work[2], work[3]);
    let pool = &work[4..];
    // A bank of k scratch wires covers floor(k^2 / 4) bits.
    let min_bank = if end > 64 { 18 } else { 16 };

    // Unsigned fold: z[lo..end] +=/-= ctrl * (lo==0 ? C : C-1)
    let fold_u = |b: &mut B, zv: &[QubitId], ctrl: QubitId, lo: usize, do_sub: bool, pool: &[QubitId]| {
        let value = if lo == 0 { C } else { C - 1 };
        if pool.len() < min_bank {
            b.begin();
            narrow_constant(b, &zv[lo..end], super::frogdrop_sched::N::from(value >> lo), Some(ctrl), pool, addend);
            let tape = b.end();
            b.play(&tape, do_sub);
            return;
        }
        if pool.len() < end - lo {
            b.begin();
            add_fold_blocks(b, &zv[lo..end], &[(ctrl, value >> lo)], c0, pool);
            let add = b.end();
            b.play(&add, do_sub);
            return;
        }
        let (constant, carries) = pool.split_at(end - lo);
        b.begin();
        for (i, &q) in constant.iter().enumerate() {
            if i + lo < 64 && (value >> (i + lo)) & 1 != 0 { b.cx(ctrl, q); }
        }
        let load = b.end();
        b.play(&load, false);
        b.begin();
        add_signed_tail(b, h, c0, &zv[lo..end], constant, &[], h, &[], dirty, carries);
        let add = b.end();
        b.play(&add, do_sub);
        b.play(&load, true);
    };

    // Fused double-and-signed-mod-addsub:
    //   zv_rot = rotate_right(zv, 1) has zv_rot[0] = v = zv_old[255].
    //   First compute zv_mid = zv_rot + (1 - 2*sig)*addend (mod 2^256) with overflow/borrow k.
    //   Since zv_mid[0] == v ^ addend[0], recover v = zv_mid[0] ^ addend[0] in 2 CNOTs, then add the
    //   single combined fold D = v*(C - 1) + (1 - 2*sig)*k*C (|D| < 2^34, |D|[0] == k) in ONE 60-bit add!
    //   After folding, zv_new[0] == v ^ addend[0] ^ k, uncomputing v in 3 CNOTs (0 T).
    let phase_fold = paired && super::lehmer_pl::staged_v4()
        && (750..=795).contains(&super::lehmer_pl::lehmer_q_cap());
    let fold_fused = |b: &mut B, zv: &[QubitId], sig: QubitId, pool: &[QubitId]| {
        if pool.len() < min_bank + 4 || phase_fold {
            // v + signed k has magnitude 0, 1 or 2. After taking
            // the sign of k into account, |D| = k + (C-1)*(one+2*two).
            // The digit itself supplies sig, freeing sub for the sum.
            let one = c0;
            let two = h;
            b.cx(zv[0], one);
            b.cx(addend[0], one);
            b.and_c(k, sig, sub);
            for &q in &zv[..end] { b.cx(sub, q); }
            b.cx(sub, k);
            b.and_c(one, k, two);
            b.cx(sub, k);
            b.and_u(k, sig, sub);
            b.cx(k, one);
            let bank = [pool, &[sub]].concat();
            // The two magnitudes are mutually exclusive. Where both
            // binary strings have a one, use their XOR as a source.
            let mut src = vec![FoldBit(Some(k), None)];
            src.extend((1..end).map(|i| FoldBit(
                (i < 64 && ((C-1) >> i) & 1 != 0).then_some(one),
                (i <= 64 && ((C-1) >> (i-1)) & 1 != 0).then_some(two),
            )));
            for bit in &mut src {
                if bit.0.is_none() { bit.0 = bit.1.take(); }
            }
            let split_high = phase_fold && super::lehmer_pl::tail_band()
                && (4..=6).contains(&bank.len());
            let blocked = split_high || phase_fold && (bank.len() * (bank.len() + 1) / 2 + 2 >= end
                || super::lehmer_pl::tail_band() && bank.len() >= 7);
            if phase_fold && !blocked { b.begin(); }
            if !blocked {
                // Propagate the low carry just once. For the high term,
                // two and one & z[32] are mutually exclusive, so a single
                // increment suffices at bit 33.
                let carry = bank[0];
                b.begin();
                narrow_carry(b, &zv[..11], &src[..11], carry, &bank[1..], addend);
                let probe = b.end();
                b.play(&probe, false);
                let combined = phase_fold && (3..=7).contains(&bank.len())
                    && super::lehmer_pl::lehmer_q_cap() <= 780;
                if combined {
                    fold_high(b, &zv[..end], 11, carry, one, two, &bank[1..], addend, |_| {});
                } else {
                    super::frogdrop::inc_mixed(b, carry, &zv[11..end], &bank[1..], addend);
                }
                b.play(&probe, true);
                narrow_sum(b, &zv[..11], &src[..11], &bank, addend);
                if !combined {
                    b.ccx(one, zv[32], two);
                    super::frogdrop::inc_mixed(b, two, &zv[33..end], &bank, addend);
                    b.ccx(one, zv[32], two);
                    b.cx(one, zv[32]);
                }
            }
            if phase_fold {
                let undo = (!blocked).then(|| b.end());
                let masks = b.fresh_bits(end - 1);
                b.phase_fold(PhaseFold { carry_out: false,
                    target: zv[..end].to_vec(), source: src, bank: bank.clone(), masks, undo,
                    dirty_high: if split_high { addend[..70].to_vec() } else { Vec::new() },
                    duplicate: (bank.len() == 1).then_some((one, sig, addend[0])),
                });
            }
            b.cx(k, one);
            b.and_c(k, sig, sub);
            b.cx(sub, k);
            b.and_u(one, k, two);
            b.cx(sub, k);
            for &q in &zv[..end] { b.cx(sub, q); }
            b.and_u(k, sig, sub);
            b.cx(k, one);
            b.cx(addend[0], one);
            b.cx(zv[0], one);
            return;
        }
        const F_BODY: usize = 34;
        let (aux4, rest) = pool.split_at(4);
        let (v_bit, s_d, vk, c3) = (aux4[0], aux4[1], aux4[2], aux4[3]);
        b.cx(zv[0], v_bit);
        b.cx(addend[0], v_bit);
        b.and_c(k, sig, s_d);
        b.and_c(v_bit, k, vk);
        b.and_c(v_bit, s_d, c3);

        let c_m1 = C - 1;
        let c2_m1 = 2 * C - 1;
        // For -C + (C-1) the magnitude is 1. Otherwise the four
        // controls select 0, C-1, C, or 2C-1 as in the full-width fold.
        let terms = [(v_bit, c_m1), (k, C), (vk, c_m1 ^ C ^ c2_m1), (c3, c2_m1 ^ 1)];
        if rest.len() < end - 1 {
            // ~(~z + D) = z - D. No carry-in for either sign.
            for &q in &zv[..end] { b.cx(s_d, q); }
            add_fold_blocks(b, &zv[..end], &terms, c0, rest);
            for &q in &zv[..end] { b.cx(s_d, q); }
        } else {
            let (constant, rest) = rest.split_at(F_BODY);
            let (anc, carries) = rest.split_at(end - F_BODY - 1);
            let carries = &carries[..F_BODY.min(carries.len())];
            b.begin();
            for (j, &q) in constant.iter().enumerate() {
                for &(ctrl, bits) in &terms {
                    if bits >> j & 1 != 0 { b.cx(ctrl, q); }
                }
            }
            let load = b.end();

            b.play(&load, false);
            b.cx(s_d, c0);
            add_signed_tail(b, s_d, c0, &zv[0..F_BODY], constant, &zv[F_BODY..end], h, anc, dirty, carries);
            b.cx(s_d, c0);
            b.play(&load, true);
        }
        b.and_u(v_bit, s_d, c3);
        b.and_u(v_bit, k, vk);
        b.and_u(k, sig, s_d);
        b.cx(zv[0], v_bit);
        b.cx(addend[0], v_bit);
        b.cx(k, v_bit);
    };

    // Radix-2^r halving for r in 1..=4 (since C - 1 = 16 * (2^28 + 61)):
    //   zv[4..end_h] -= zv[0..r] * (2^28 + 61) * 2^{4 - r}, wait: for exact r=4,
    //   zv[4..end_h] -= d * (2^28 + 61), then rotate_left(4) moves d into zv[252..256]!
    //   For r=3, zv[3..end_h] -= d * (2^29 + 122), i.e., zv[4..end_h] -= d * (2^28 + 61), then rotate_left(3)!
    let fold_halve_r = |b: &mut B, zv: &mut Vec<QubitId>, r: usize| {
        debug_assert!(r == 3 || r == 4);
        let end_h = 66usize;
        let body_len = 28 + r; // d * (2^28 + 61) fits strictly in 28 + r bits
        let tail_len = (end_h - 4) - body_len;
        let n_masks = (1usize << r) - 1 - r; // 4 for r=3, 11 for r=4
        let (prods, rest) = pool.split_at(n_masks);
        let (constant, rest) = rest.split_at(body_len);
        let (anc, carries) = rest.split_at(tail_len - 1);
        let carries = &carries[..body_len];

        // Build all multi-bit AND products of d = zv[0..r] in order of popcount
        let mut mask_wire: [Option<QubitId>; 16] = [None; 16];
        for i in 0..r { mask_wire[1 << i] = Some(zv[i]); }
        let mut prod_ops: Vec<(QubitId, QubitId, QubitId)> = Vec::with_capacity(n_masks);
        let mut pi = 0usize;
        for pc in 2..=r {
            for m in 1usize..(1 << r) {
                if m.count_ones() as usize != pc { continue; }
                let lsb = m & m.wrapping_neg();
                let a_w = mask_wire[m ^ lsb].unwrap();
                let b_w = mask_wire[lsb].unwrap();
                let dst = prods[pi];
                pi += 1;
                b.and_c(a_w, b_w, dst);
                mask_wire[m] = Some(dst);
                prod_ops.push((a_w, b_w, dst));
            }
        }

        // Load constant = d * (2^28 + 61) via exact GF(2) ANF (pure CNOTs, 0 T!)
        b.begin();
        for i in 0..r { b.cx(zv[i], constant[28 + i]); }
        for m in 1usize..(1 << r) {
            let mut coeff = 0u64;
            for sub in 0usize..(1 << r) {
                if (sub & !m) == 0 { coeff ^= (sub as u64) * 61; }
            }
            if coeff == 0 { continue; }
            let src = mask_wire[m].unwrap();
            for j in 0..10 {
                if (coeff >> j) & 1 != 0 { b.cx(src, constant[j]); }
            }
        }
        let load = b.end();

        b.play(&load, false);
        b.begin();
        add_signed_tail(b, h, c0, &zv[4..4 + body_len], constant, &zv[4 + body_len..end_h], h, anc, dirty, carries);
        let add = b.end();
        b.play(&add, true);
        b.play(&load, true);

        for &(a_w, b_w, dst) in prod_ops.iter().rev() {
            b.and_u(a_w, b_w, dst);
        }
        zv.rotate_left(r);
    };

    // 8-bit modular halving: zv <- zv * 2^{-8} (mod p) in ~112 T (vs 2 x 73 = 146 T for 2x radix-16!).
    // Uses C = 2^32 + 977 == 209 (mod 256), C^{-1} == 49 = 1 + 16 + 32 (mod 256):
    //   m = (49 * r) mod 256 in place on zv[0..8], q_m = floor(977 * m / 256) (10 bits),
    //   then zv[8..68] -= (m * 2^24 + q_m), rotate_left(8).
    let halve8 = |b: &mut B, zv: &mut [QubitId]| {
        let (tmp, rest) = pool.split_at(18);
        let (zeros14, rest) = rest.split_at(14);
        let (zeros28, carries) = rest.split_at(28);
        add_unsigned(b, &zv[4..8], &zv[0..4], false, c0, h, pool, dirty);
        add_unsigned(b, &zv[5..8], &zv[0..3], false, c0, h, pool, dirty);
        let m = &zv[0..8];
        b.begin();
        for j in 0..8 {
            b.cx(m[j], tmp[j]);
            b.cx(m[j], tmp[10 + j]);
        }
        add_unsigned(b, &tmp[6..18], m, true, c0, h, rest, dirty);
        add_unsigned(b, &tmp[4..18], m, false, c0, h, rest, dirty);
        let prep_qm = b.end_carry_pair();
        b.play(&prep_qm, false);
        let mut sub_reg = Vec::with_capacity(60);
        sub_reg.extend_from_slice(&tmp[8..18]);
        sub_reg.extend_from_slice(zeros14);
        sub_reg.extend_from_slice(m);
        sub_reg.extend_from_slice(zeros28);
        b.x(sub);
        b.x(c0);
        add_signed_tail(b, sub, c0, &zv[8..68], &sub_reg, &[], h, &[], dirty, carries);
        b.x(c0);
        b.x(sub);
        b.play(&prep_qm, true);
        zv.rotate_left(8);
    };

    // 10-bit modular halving: zv <- zv * 2^{-10} (mod p) in ~125 T (12.5 T/bit, uses 120 pool wires).
    let halve10 = |b: &mut B, zv: &mut [QubitId]| {
        let (tmp, rest) = pool.split_at(20);
        let (zeros12, rest) = rest.split_at(12);
        let (zeros28, carries) = rest.split_at(28);
        let carries = &carries[..60];
        add_unsigned(b, &zv[8..10], &zv[4..6], false, c0, h, pool, dirty);
        add_unsigned(b, &zv[4..10], &zv[0..4], false, c0, h, pool, dirty);
        add_unsigned(b, &zv[5..10], &zv[0..5], false, c0, h, pool, dirty);
        add_unsigned(b, &zv[8..10], &zv[0..2], false, c0, h, pool, dirty);
        b.cx(zv[0], zv[9]);
        let m = &zv[0..10];
        b.begin();
        for j in 0..10 {
            b.cx(m[j], tmp[j]);
            b.cx(m[j], tmp[10 + j]);
        }
        add_unsigned(b, &tmp[6..20], m, true, c0, h, rest, dirty);
        add_unsigned(b, &tmp[4..20], m, false, c0, h, rest, dirty);
        let prep_qm = b.end_carry_pair();
        b.play(&prep_qm, false);
        let mut sub_reg = Vec::with_capacity(60);
        sub_reg.extend_from_slice(&tmp[10..20]);
        sub_reg.extend_from_slice(zeros12);
        sub_reg.extend_from_slice(m);
        sub_reg.extend_from_slice(zeros28);
        b.x(sub);
        b.x(c0);
        add_signed_tail(b, sub, c0, &zv[10..70], &sub_reg, &[], h, &[], dirty, carries);
        b.x(c0);
        b.x(sub);
        b.play(&prep_qm, true);
        zv.rotate_left(10);
    };

    // Signed fold: z[0..end] += (1 - 2*sub) * k * C
    let fold_signed = |b: &mut B, zv: &[QubitId], sig: QubitId, pool: &[QubitId]| {
        if pool.len() < end {
            for &q in &zv[..end] { b.cx(sig, q); }
            add_fold_blocks(b, &zv[..end], &[(k, C)], c0, pool);
            for &q in &zv[..end] { b.cx(sig, q); }
            return;
        }
        let (constant, carries) = pool.split_at(end);
        b.begin();
        for (i, &q) in constant.iter().enumerate() {
            if i < 64 && (C >> i) & 1 != 0 { b.cx(k, q); }
        }
        let load = b.end();
        b.play(&load, false);
        b.cx(sig, c0);
        add_signed_tail(b, sig, c0, &zv[0..end], constant, &[], h, &[], dirty, carries);
        b.cx(sig, c0);
        b.play(&load, true);
    };

    let use_mbu = !invert && !b.is_recording() && pool.len() >= guard - 1;

    // Radix-4 (r=2) batched signed-binary Horner for both z_is_zero == true (pool >= 280) and
    // z_is_zero == false (pool >= 140, using dirty wires for open_map_carry when pool < 280):
    //   Accumulates 2 signed bits of `a` into a 260-bit two's-complement register [lo0, lo1, zv, hi0, hi1],
    //   performs ONE q_top * C fold (|q_top| <= 6) per 2 bits, uncomputes q_top[3] in 1 T, q_top[2] via
    //   one (guard+2)-bit add_ovf against precomputed b3_top = 3*b_top, and
    //   uncomputes q_top[0..2] algebraically via C == 1 (mod 4) in 1 T!
    let r2_min_pool = if z_is_zero { 280usize } else { 140usize };
    // A staged forward multiply can start batching as soon as the
    // released prefix covers the accumulator and the conditional probe
    // (4 + 1 + (guard+2) + (guard-1) + (guard+1)). The signed multiple and its shifted
    // source share wires. Preserve the same shifted initial value.
    let paired_bits = if consume.is_some() {
        let min_bank = 3 * guard + 7;
        let switch = std::env::var("LEHMER_STAGED_R2_AT").ok()
            .and_then(|s| s.parse::<usize>().ok()).unwrap_or(min_bank).max(min_bank);
        a.len().saturating_sub(switch.saturating_sub(pool.len())) & !1
    } else if !shifted && pool.len() >= r2_min_pool
        && std::env::var("LEHMER_MUL_R2").map(|v| v != "0").unwrap_or(true) {
        256
    } else { 0 };

    // One signed modular add/sub step: zv <- (zv + (1 - 2*sig) * addend) mod p
    let mod_addsub = |b: &mut B, zv: &[QubitId], sig: QubitId, fused_double: bool, pool: &[QubitId]| {
        let narrow_pair = paired && fused_double && sig != sub && pool.len() < min_bank + 4
            && super::lehmer_pl::staged_v4() && (750..=795).contains(&super::lehmer_pl::lehmer_q_cap());
        if narrow_pair {
            // Use the digit itself as sign. Complementing the accumulator
            // changes addition into subtraction with zero incoming carry.
            for &q in zv.iter().chain(&[k]) { b.cx(sig, q); }
            let a = pool.len() + 1;
            // After each open only one flag survives. Leave the largest
            // triangular suffix for the cheaper paired block addition.
            let cut = 256usize.saturating_sub(a * (a + 1) / 2 + 1);
            let id = b.open_stream_prefix(&zv[..cut], &addend[..cut], c0, h, sub);
            super::lehmer_inv::add_unsigned_with_carry(b, &zv[cut..], &addend[cut..], k, h, sub, pool);
            b.close_map_carry(id);
            for &q in zv.iter().chain(&[k]) { b.cx(sig, q); }
        } else {
            b.cx(sig, c0);
            add_signed_tail(b, sig, c0, zv, addend, &[k], h, &[], dirty, pool);
            b.cx(sig, c0);
        }
        if fused_double {
            fold_fused(b, zv, sig, pool);
        } else {
            if pool.len() < min_bank {
                for &q in &zv[..end] { b.cx(sig, q); }
                narrow_constant(b, &zv[..end], super::frogdrop_sched::N::from(C), Some(k), &[pool, &[h, c0]].concat(), addend);
                for &q in &zv[..end] { b.cx(sig, q); }
            } else {
                fold_signed(b, zv, sig, pool);
            }
        }
        // Uncompute k = [addend + (zv ^ (!sig)) >= 2^256] using top guard bits
        b.x(sig);
        let hi_z = &zv[256 - guard..];
        let hi_b = &addend[256 - guard..];
        for &q in hi_z { b.cx(sig, q); }
        if use_mbu || (consume.is_some() && pool.len() >= guard - 1) {
            uncompute_add_ovf_mbu(b, hi_b, hi_z, k, pool);
        } else if paired {
            // A paired product will recreate this fresh predicate in
            // its adjoint. Keep just the X mask until that point.
            for &q in hi_b { b.x(q); }
            b.x(k);
            b.begin();
            super::lehmer_inv::ge_probe_pool_fresh(b, hi_b, hi_z, k, None, c0, pool, dirty);
            let probe = b.end();
            b.play(&probe, true);
            for &q in hi_b { b.x(q); }
        } else if pool.len() < guard {
            // Carry(a + d) iff d > ~a. c0 is the clean incoming borrow.
            for &q in hi_b { b.x(q); }
            b.x(k);
            super::lehmer_inv::ge_probe_pool(b, hi_b, hi_z, k, None, c0, pool, dirty);
            for &q in hi_b { b.x(q); }
        } else {
            add_ovf_probe(b, hi_b, hi_z, k, None, pool, dirty);
        }
        for &q in hi_z { b.cx(sig, q); }
        b.x(sig);
    };

    let record = !use_mbu && consume.is_none();
    if record { b.begin(); }
    let mut zv = z.to_vec();
    if let Some(start) = initialized {
        // The compact multiplier has already applied the translation,
        // consumed a prefix and recovered the four ordinary controls.
        assert!(shifted && consume.is_some() && z_is_zero && a.len() < 256);
        zv = start;
    } else if z_is_zero {
        // z starts at |0>: relabel wire order by 1 right so the final halve lands back on z!
        zv.rotate_right(if paired_bits == 256 { 3 } else { 1 });
        if shifted {
            let r = horner_shift();
            for (j, &q) in zv.iter().enumerate() { if r.bit(j) { b.x(q); } }
            mod_addsub(b, &zv, sub, false, pool);
        } else {
            for (&dst, &src) in zv.iter().zip(addend) { b.cx(src, dst); }
        }
    } else {
        if negate_z {
            // zv <- -zv = (2^256 - 1 - zv) - (C - 1) mod p
            for &q in &zv { b.x(q); }
            b.x(sub);
            fold_u(b, &zv, sub, 4, true, pool);
            b.x(sub);
        }
        // Halve 255 times: zv <- zv_0 * 2^{-255} mod p
        if pool.len() >= 120 {
            for _ in 0..25 {
                halve10(b, &mut zv);
            }
            fold_halve_r(b, &mut zv, 4);
            fold_u(b, &zv, zv[0], 4, true, pool);
            zv.rotate_left(1);
        } else {
            for _ in 0..31 {
                halve8(b, &mut zv);
            }
            fold_halve_r(b, &mut zv, 4);
            fold_halve_r(b, &mut zv, 3);
        }
        // Add addend (mod p): sig == 0 (sub is |0>)
        mod_addsub(b, &zv, sub, false, pool);
    }

    // Single-bit prefix: zv <- 2*zv + (2*a[i] - 1) * addend (mod p)
    // A consumed digit never controls a future row. Move its HMR
    // across that suffix and lend the now-zero qubit to the carry bank.
    let mut growing = pool.to_vec();
    for i in (paired_bits..a.len()).rev() {
        zv.rotate_right(1);
        if growing.len() < min_bank + 4 || phase_fold {
            b.x(a[i]);
            mod_addsub(b, &zv, a[i], true, &growing);
            b.x(a[i]);
        } else {
            b.x(sub);
            b.cx(a[i], sub);
            mod_addsub(b, &zv, sub, true, &growing);
            b.cx(a[i], sub);
            b.x(sub);
        }
        if let Some(masks) = consume {
            b.hmr_to(a[i], masks[i]);
            growing.push(a[i]);
        }
    }

    if paired_bits != 0 {
        let use_mbu = use_mbu || consume.is_some();
        let (acc4, rest) = growing.split_at(4);
        let (orig_lo0, orig_lo1, hi0, hi1) = (acc4[0], acc4[1], acc4[2], acc4[3]);
        let mut lo0 = orig_lo0;
        let mut lo1 = orig_lo1;
        let mut bank = rest.to_vec();
        let mut b3_rec_opt = None;
        // Once the remaining rows have enough space for carries, keep
        // the top guard+2 bits of the triple live across every remaining
        // comparator. Amortize its build and inverse over >= 5 pairs.
        for pair in (0..paired_bits / 2).rev() {
            if b3_rec_opt.is_none() && (!use_mbu || (bank.len() >= 245 + guard && (consume.is_none() || pair >= 4))) {
                let (b3_top, rem_pool) = bank.split_at(guard + 2);
                b.begin();
                for j in 0..guard { b.cx(addend[offset + j], b3_top[j]); }
                add_unsigned(b, &b3_top[1..guard + 2], &addend[offset..256], false, c0, h, rem_pool, dirty);
                let rec = b.end_carry_pair();
                b.play(&rec, false);
                b3_rec_opt = Some(rec);
            }
            let precomp_b3 = b3_rec_opt.is_some();
            let (b3_top, rem_pool) = bank.split_at(if precomp_b3 { guard + 2 } else { 0 });
            let a_lo = a[2 * pair];
            let a_hi = a[2 * pair + 1];
            let mut acc = Vec::with_capacity(260);
            acc.push(lo0);
            acc.push(lo1);
            acc.extend_from_slice(&zv);
            acc.push(hi0);
            acc.push(hi1);

            // 1a. acc[0..260] += (2*a_lo - 1) * addend
            let (anc4, car4_base) = rem_pool.split_at(2);
            let mut car4 = Vec::with_capacity(car4_base.len() + 1);
            car4.push(k);
            car4.extend_from_slice(car4_base);
            b.x(sub);
            b.cx(a_lo, sub);
            b.cx(sub, c0);
            add_signed_tail(b, sub, c0, &acc[0..256], addend, &acc[256..260], h, anc4, dirty, &car4);
            b.cx(sub, c0);
            b.cx(a_lo, sub);
            b.x(sub);

            // 1b. acc[1..260] += (2*a_hi - 1) * addend (keep sub = !a_hi live!)
            let (anc3, car3_base) = rem_pool.split_at(1);
            let mut car3 = Vec::with_capacity(car3_base.len() + 1);
            car3.push(k);
            car3.extend_from_slice(car3_base);
            b.x(sub);
            b.cx(a_hi, sub);
            b.cx(sub, c0);
            add_signed_tail(b, sub, c0, &acc[1..257], addend, &acc[257..260], h, anc3, dirty, &car3);
            b.cx(sub, c0);

            // 2. Fold acc[0..63] += q_top * C (q_top = acc[256..260] in [-3, +6], |q_top| in 0..=6)
            {
                const F2_BODY: usize = 35;
                let fold_end = F2_BODY + end - 32;
                let (q0, q1, q2, q_neg) = (acc[256], acc[257], acc[258], acc[259]);
                let (aux6, frest) = rem_pool.split_at(6);
                let (t_m1, m1, m2, p01, p02, p12) = (aux6[0], aux6[1], aux6[2], aux6[3], aux6[4], aux6[5]);
                let (constant, frest) = frest.split_at(F2_BODY);
                let (f_anc, f_car) = frest.split_at(end - 33);
                let f_car = &f_car[..F2_BODY.min(f_car.len())];

                // |q_top| in 0..=6: m2 = q2 ^ q_neg (0 T!), and p012 = q0 & m1 & m2 == 0 identically!
                b.cx(q1, m1);
                b.and_c(q_neg, q0, t_m1);
                b.cx(t_m1, m1);
                b.cx(q2, m2);
                b.cx(q_neg, m2);

                b.and_c(q0, m1, p01);
                b.and_c(q0, m2, p02);
                b.and_c(m1, m2, p12);

                let mask_w = [q0, q0, m1, p01, m2, p02, p12];
                b.begin();
                b.cx(q0, constant[32]);
                b.cx(m1, constant[33]);
                b.cx(m2, constant[34]);
                for m in 1usize..7 {
                    let mut coeff = 0u64;
                    for s_m in 0usize..7 {
                        if (s_m & !m) == 0 { coeff ^= (s_m as u64) * 977; }
                    }
                    if coeff == 0 { continue; }
                    let src = mask_w[m];
                    for j in 0..13 {
                        if (coeff >> j) & 1 != 0 { b.cx(src, constant[j]); }
                    }
                }
                let load = b.end();
                b.play(&load, false);
                b.cx(q_neg, c0);
                add_signed_tail(b, q_neg, c0, &acc[0..F2_BODY], constant, &acc[F2_BODY..fold_end], h, f_anc, dirty, f_car);
                b.cx(q_neg, c0);
                b.play(&load, true);

                b.and_u(m1, m2, p12);
                b.and_u(q0, m2, p02);
                b.and_u(q0, m1, p01);
                b.cx(q_neg, m2);
                b.cx(q2, m2);
                b.cx(t_m1, m1);
                b.and_u(q_neg, q0, t_m1);
                b.cx(q1, m1);
            }

            // In [-3,6], bit 3 equals sub AND bit 2: negative
            // coefficients allow -3..3 and positive ones 0..6.
            // A consumed product never replays this sign erasure.
            if consume.is_some() {
                b.and_u(sub, acc[258], acc[259]);
            } else {
                b.ccx(sub, acc[258], acc[259]);
            }
            {
                let (aux1, orest) = rem_pool.split_at(1);
                let is3 = aux1[0];
                let (s_top, opool) = orest.split_at(guard + 2);
                let hi_a = &acc[offset..258];

                b.x(is3);
                b.cx(a_hi, is3);
                b.cx(a_lo, is3);
                b.x(sub);
                for &q in hi_a { b.cx(sub, q); }

                if use_mbu {
                    b.row_measure(acc[258]);
                    b.row_condition(true);
                    let start = b.tof;
                    // s = x + 2 * (is3 & x). Put the masked bits directly
                    // into s[1..guard + 1], then ripple in x. All temporary ANDs
                    // uncompute by HMR after the phase comparator.
                    b.begin();
                    b.cx(addend[offset], s_top[0]);
                    let anc = if precomp_b3 {
                        for j in 1..guard { b.cx(addend[offset + j], b3_top[j]); }
                        for j in 1..guard + 2 { b.and_c(is3, b3_top[j], s_top[j]); }
                        for j in 1..guard {
                            b.cx(addend[offset + j], s_top[j]);
                            b.cx(addend[offset + j], b3_top[j]);
                        }
                        &opool[..guard + 1]
                    } else {
                        let (carries, anc) = opool.split_at(guard - 1);
                        for j in 0..guard { b.and_c(is3, addend[offset + j], s_top[j + 1]); }
                        b.and_c(addend[offset + 1], s_top[1], carries[0]);
                        b.cx(addend[offset + 1], s_top[1]);
                        for j in 1..guard - 1 {
                            let (x, t, cp, cn) = (addend[offset + 1 + j], s_top[j + 1], carries[j - 1], carries[j]);
                            b.cx(cp, t);
                            b.cx(cp, x);
                            b.and_c(x, t, cn);
                            b.cx(cp, cn);
                            b.cx(cp, x);
                            b.cx(x, t);
                        }
                        b.and_c(s_top[guard], carries[guard - 2], s_top[guard + 1]);
                        b.cx(carries[guard - 2], s_top[guard]);
                        &anc[..guard + 1]
                    };
                    let source = b.end();
                    b.play(&source, false);
                    super::row_add::cmp_phase(b, s_top, hi_a, c0, anc);
                    b.play(&source, true);
                    b.map_conditional_tof += b.tof - start;
                    b.row_condition(false);
                } else {
                    for j in 0..guard { b.cx(addend[offset + j], b3_top[j]); }
                    for j in 0..guard + 2 { b.and_c(is3, b3_top[j], s_top[j]); }
                    for j in 0..guard {
                        b.cx(addend[offset + j], s_top[j]);
                        b.cx(addend[offset + j], b3_top[j]);
                    }
                    add_ovf_probe(b, s_top, hi_a, acc[258], None, opool, dirty);
                    for j in 0..guard {
                        b.cx(addend[offset + j], b3_top[j]);
                        b.cx(addend[offset + j], s_top[j]);
                    }
                    for j in (0..guard + 2).rev() { b.and_u(is3, b3_top[j], s_top[j]); }
                    for j in 0..guard { b.cx(addend[offset + j], b3_top[j]); }
                }

                for &q in hi_a { b.cx(sub, q); }
                b.x(sub);
                b.cx(a_lo, is3);
                b.cx(a_hi, is3);
                b.x(is3);
            }
            b.cx(a_hi, sub);
            b.x(sub);

            // 3a. Erase q_top[0..2] algebraically via C == 1 (mod 4) in 1 T!
            b.cx(acc[0], acc[256]);
            b.cx(addend[0], acc[256]);
            let t_bit = rem_pool[0];
            b.x(t_bit);
            b.cx(a_lo, t_bit);
            b.cx(acc[0], t_bit);
            b.ccx(t_bit, addend[0], acc[257]);
            b.cx(acc[0], t_bit);
            b.cx(a_lo, t_bit);
            b.x(t_bit);
            b.cx(acc[1], acc[257]);
            b.cx(addend[1], acc[257]);

            // 4. Advance 258-wire ring: acc[256..258] are now |0, 0> (next lo0, lo1)!
            lo0 = acc[256];
            lo1 = acc[257];
            zv.copy_from_slice(&acc[0..256]);
            if let Some(masks) = consume {
                b.hmr_to(a_hi, masks[2 * pair + 1]);
                b.hmr_to(a_lo, masks[2 * pair]);
                bank.extend([a_hi, a_lo]);
            }
        }

        // The two original low wires advance by two slots per pair.
        let pos = paired_bits - 2;
        debug_assert_eq!(zv[pos], orig_lo0);
        debug_assert_eq!(zv[pos + 1], orig_lo1);
        b.swap(orig_lo0, lo0);
        b.swap(orig_lo1, lo1);
        zv[pos] = lo0;
        zv[pos + 1] = lo1;

        // Uncompute b3_top -> |0> before final subtract/halve
        if let Some(b3_rec) = b3_rec_opt {
            b.play(&b3_rec, true);
        }

        if consume.is_some() { growing.extend_from_slice(&a[..paired_bits]); }
    }
    let pool = &growing[..];

    // Subtract addend (mod p): sig == 1
    b.x(sub);
    mod_addsub(b, &zv, sub, false, pool);
    b.x(sub);

    // Final halve: zv <- zv / 2 (mod p)
    fold_u(b, &zv, zv[0], 4, true, pool);
    zv.rotate_left(1);
    // A partial radix-4 suffix rotates a 258-wire ring. Restore the
    // promised physical order after returning the two extra zero wires.
    for i in 0..z.len() {
        while zv[i] != z[i] {
            let dst = z.iter().position(|&q| q == zv[i]).unwrap();
            b.swap(zv[i], zv[dst]);
            zv.swap(i, dst);
        }
    }
    assert_eq!(zv, z);
    if shifted {
        if consume.is_some() {
            let mut wide = work.clone();
            wide.extend_from_slice(a);
            remove_horner_shift(b, z, &wide, addend, false);
        } else {
            remove_horner_shift(b, z, &work, addend, paired && !extra_clean.is_empty());
        }
    }

    if record {
        let rec = b.end();
        b.play(&rec, invert);
    }
    b.free_n(&allocated);
}

/// Fast in-place modular addition `z <- (z + addend) mod p` using signed-tail + MBU overflow uncompute (~350 T).
pub(crate) fn mod_add_p_fast(
    b: &mut B,
    z: &[QubitId],
    addend: &[QubitId],
    scratch_n: usize,
    dirty: &[QubitId],
) {
    use super::lehmer_inv::add_signed_tail;
    use super::modp_frogdrop::C;
    const S_HEAD: usize = 28;
    let cmp = if super::lehmer_pl::low_pareto() { 48 } else { 28 };
    let end = 32 + S_HEAD;
    assert!(scratch_n >= 4 + 2 * end, "mod_add_p_fast needs >= {} scratch qubits", 4 + 2 * end);
    let work = b.alloc_n(scratch_n);
    let (k, sub, c0, h) = (work[0], work[1], work[2], work[3]);
    let pool = &work[4..];
    add_signed_tail(b, sub, c0, z, addend, &[k], h, &[], dirty, pool);
    {
        let (constant, carries) = pool.split_at(end);
        b.begin();
        for (i, &q) in constant.iter().enumerate() {
            if (C >> i) & 1 != 0 { b.cx(k, q); }
        }
        let load = b.end();
        b.play(&load, false);
        add_signed_tail(b, sub, c0, &z[0..end], constant, &[], h, &[], dirty, carries);
        b.play(&load, true);
    }
    b.x(sub);
    let hi_z = &z[256 - cmp..];
    let hi_b = &addend[256 - cmp..];
    for &q in hi_z { b.cx(sub, q); }
    if !b.is_recording() && pool.len() >= cmp - 1 {
        uncompute_add_ovf_mbu(b, hi_b, hi_z, k, pool);
    } else {
        add_ovf_probe(b, hi_b, hi_z, k, None, pool, dirty);
    }
    for &q in hi_z { b.cx(sub, q); }
    b.x(sub);
    b.free_n(&work);
}

/// Triangular signed-binary Horner modular squaring:
///   `z <- (lam^2 + (negate_z ? -z : z)) mod p` in **`~52k T`** (or **`~48k T`** when `z_is_zero == true`)!
pub(crate) fn sq_mod_p_signed(
    b: &mut B,
    z: &[QubitId],
    lam: &[QubitId],
    negate_z: bool,
    scratch_n: usize,
    dirty: &[QubitId],
) {
    sq_mod_p_signed_ex(b, z, lam, false, negate_z, false, scratch_n, dirty, None, None, false);
}

/// Hardened low-Q triangular signed-binary Horner squaring `z <- lam^2 - z (mod p)`
/// with explicit `end` (60/70/80), `guard` (28/48), and dense `horner_shift` translation
/// down to `scratch_n >= 132` (`Q >= 644`, 0 boundary errors!).
pub(crate) fn sq_mod_p_signed_tuned(
    b: &mut B,
    z: &[QubitId],
    lam: &[QubitId],
    negate_z: bool,
    scratch_n: usize,
    end_override: Option<usize>,
    guard_override: Option<usize>,
    force_translate: bool,
    dirty: &[QubitId],
) {
    sq_mod_p_signed_ex(
        b, z, lam, false, negate_z, false, scratch_n, dirty,
        end_override, guard_override, force_translate,
    );
}

/// Zero-initialized triangular squaring `z (|0>) <-> lam^2 (mod p)` (`invert = false` builds, `invert = true` erases).
/// Skips all 254 initial halvings AND final `CONST_ADD` by preloading `CONST_ADD * 2^{-254} mod p` via pure X gates!
pub(crate) fn sq_mod_p_signed_zero(
    b: &mut B,
    z: &[QubitId],
    lam: &[QubitId],
    invert: bool,
    scratch_n: usize,
    dirty: &[QubitId],
) {
    sq_mod_p_signed_ex(b, z, lam, true, false, invert, scratch_n, dirty, None, None, false);
}

fn sq_mod_p_signed_ex(
    b: &mut B,
    z: &[QubitId],
    lam: &[QubitId],
    z_is_zero: bool,
    negate_z: bool,
    invert: bool,
    scratch_n: usize,
    dirty: &[QubitId],
    end_override: Option<usize>,
    guard_override: Option<usize>,
    force_translate: bool,
) {
    use super::lehmer_inv::{add_signed_tail, add_unsigned};
    use super::modp_frogdrop::C;
    let end = end_override.unwrap_or_else(|| if scratch_n >= 164 { tight_product::fold_width() } else { 60 });
    let narrow = super::lehmer_pl::staged_v4()
        && (750..=780).contains(&super::lehmer_pl::lehmer_q_cap());
    let guard = guard_override.unwrap_or_else(|| if narrow || super::lehmer_pl::low_pareto() { 48 } else { 28 });
    let tail_w = end - 32;
    // Moving the boundary by whole ten-row groups preserves the radix
    // schedule and the corrections starting at row 33.
    let extra = tail_w - 28;
    // CONST_ADD = (((4^256 - 1)/3 - (1 - C)^2) * 4^{-1}) mod p
    const CONST_ADD: [u64; 4] = [
        0x2aaaa9652aa83ddd,
        0x5555555555555555,
        0x5555555555555555,
        0x5555555555555555,
    ];
    // CONST_ADD_INIT_ZERO = (CONST_ADD * 2^{-254}) mod p (preloaded via pure X gates when z_is_zero!)
    const CONST_ADD_INIT_ZERO: [u64; 4] = [
        0xdfb5492c9f752c28,
        0xaf127aac2fcf2a32,
        0x2fa1a6fc8d670b7d,
        0x485933f938e5fb33,
    ];
    let kbit = |idx: usize| -> bool { ((CONST_ADD[idx >> 6] >> (idx & 63)) & 1) != 0 };
    let kbit0 = |idx: usize| -> bool { ((CONST_ADD_INIT_ZERO[idx >> 6] >> (idx & 63)) & 1) != 0 };

    let min_scratch = (4 + 2 * end).max(if force_translate { 132 } else { 132 });
    assert!(scratch_n >= min_scratch, "sq_mod_p_signed needs >= {min_scratch} scratch qubits (got {scratch_n})");
    let work = b.alloc_n(scratch_n);
    let (k, sub, c0, h) = (work[0], work[1], work[2], work[3]);
    let pool = &work[4..];
    if invert { b.begin(); }

    let fold_u = |b: &mut B, zv: &[QubitId], ctrl: QubitId, lo: usize, do_sub: bool| {
        let (constant, carries) = pool.split_at(end - lo);
        let value = if lo == 0 { C } else { C - 1 };
        b.begin();
        for (i, &q) in constant.iter().enumerate() {
            if i + lo < 64 && (value >> (i + lo)) & 1 != 0 { b.cx(ctrl, q); }
        }
        let load = b.end();
        b.play(&load, false);
        b.begin();
        add_signed_tail(b, h, c0, &zv[lo..end], constant, &[], h, &[], dirty, carries);
        let add = b.end();
        b.play(&add, do_sub);
        b.play(&load, true);
    };

    let fold_signed = |b: &mut B, zv: &[QubitId], sig: QubitId| {
        let (constant, carries) = pool.split_at(end);
        b.begin();
        for (i, &q) in constant.iter().enumerate() {
            if i < 64 && (C >> i) & 1 != 0 { b.cx(k, q); }
        }
        let load = b.end();
        b.play(&load, false);
        b.cx(sig, c0);
        add_signed_tail(b, sig, c0, &zv[0..end], constant, &[], h, &[], dirty, carries);
        b.cx(sig, c0);
        b.play(&load, true);
    };

    // Fused double-and-signed fold for odd M_i (M_i[0] == 1, so v_bit = zv_mid[0] ^ 1):
    let fold_fused_odd = |b: &mut B, zv: &[QubitId], sig: QubitId| {
        const F_BODY: usize = 34;
        let (aux4, rest) = pool.split_at(4);
        let (v_bit, s_d, vk, c3) = (aux4[0], aux4[1], aux4[2], aux4[3]);
        let (constant, rest) = rest.split_at(F_BODY);
        let tail_len = end - F_BODY;
        let (anc, carries) = rest.split_at(tail_len - 1);
        let carries = &carries[..F_BODY];

        b.x(v_bit);
        b.cx(zv[0], v_bit);
        b.and_c(k, sig, s_d);
        b.and_c(v_bit, k, vk);
        b.and_c(v_bit, s_d, c3);

        b.begin();
        let c_m1 = C - 1;
        let c2_m1 = 2 * C - 1;
        for (j, &q) in constant.iter().enumerate() {
            let b0 = (c_m1 >> j) & 1;
            let b1 = (C >> j) & 1;
            let b2 = (c2_m1 >> j) & 1;
            let b3 = (1u64 >> j) & 1;
            if b0 != 0 { b.cx(v_bit, q); }
            if b1 != 0 { b.cx(k, q); }
            if (b0 ^ b1 ^ b2) != 0 { b.cx(vk, q); }
            if (b2 ^ b3) != 0 { b.cx(c3, q); }
        }
        let load = b.end();

        b.play(&load, false);
        b.cx(s_d, c0);
        add_signed_tail(b, s_d, c0, &zv[0..F_BODY], constant, &zv[F_BODY..end], h, anc, dirty, carries);
        b.cx(s_d, c0);
        b.play(&load, true);

        b.and_u(v_bit, s_d, c3);
        b.and_u(v_bit, k, vk);
        b.and_u(k, sig, s_d);
        b.cx(zv[0], v_bit);
        b.cx(k, v_bit);
        b.x(v_bit);
    };

    // Radix-2^r halving (`do_double == false`) or exact inverse radix-2^r doubling (`do_double == true`)
    let fold_shift_r = |b: &mut B, zv: &mut Vec<QubitId>, r: usize, do_double: bool| {
        debug_assert!(r == 3 || r == 4);
        if do_double { zv.rotate_right(r); }
        let end_h = 66 + extra;
        let body_len = 28 + r;
        let tail_len = (end_h - 4) - body_len;
        let n_masks = (1usize << r) - 1 - r;
        let (prods, rest) = pool.split_at(n_masks);
        let (constant, rest) = rest.split_at(body_len);
        let (anc, carries) = rest.split_at(tail_len - 1);
        let carries = &carries[..body_len];

        let mut mask_wire: [Option<QubitId>; 16] = [None; 16];
        for i in 0..r { mask_wire[1 << i] = Some(zv[i]); }
        let mut prod_ops: Vec<(QubitId, QubitId, QubitId)> = Vec::with_capacity(n_masks);
        let mut pi = 0usize;
        for pc in 2..=r {
            for m in 1usize..(1 << r) {
                if m.count_ones() as usize != pc { continue; }
                let lsb = m & m.wrapping_neg();
                let a_w = mask_wire[m ^ lsb].unwrap();
                let b_w = mask_wire[lsb].unwrap();
                let dst = prods[pi];
                pi += 1;
                b.and_c(a_w, b_w, dst);
                mask_wire[m] = Some(dst);
                prod_ops.push((a_w, b_w, dst));
            }
        }

        b.begin();
        for i in 0..r { b.cx(zv[i], constant[28 + i]); }
        for m in 1usize..(1 << r) {
            let mut coeff = 0u64;
            for sub_m in 0usize..(1 << r) {
                if (sub_m & !m) == 0 { coeff ^= (sub_m as u64) * 61; }
            }
            if coeff == 0 { continue; }
            let src = mask_wire[m].unwrap();
            for j in 0..10 {
                if (coeff >> j) & 1 != 0 { b.cx(src, constant[j]); }
            }
        }
        let load = b.end();

        b.play(&load, false);
        b.begin();
        add_signed_tail(b, h, c0, &zv[4..4 + body_len], constant, &zv[4 + body_len..end_h], h, anc, dirty, carries);
        let add = b.end();
        b.play(&add, !do_double);
        b.play(&load, true);

        for &(a_w, b_w, dst) in prod_ops.iter().rev() {
            b.and_u(a_w, b_w, dst);
        }
        if !do_double { zv.rotate_left(r); }
    };

    let sq_mbu = !b.is_recording() && pool.len() >= guard - 1;

    // Exact modular +/- lam step (no double): zv <- (zv + (do_sub ? -lam : lam)) mod p
    let mod_addsub_lam = |b: &mut B, zv: &[QubitId], do_sub: bool| {
        if do_sub { b.x(sub); }
        b.cx(sub, c0);
        add_signed_tail(b, sub, c0, zv, lam, &[k], h, &[], dirty, pool);
        b.cx(sub, c0);
        fold_signed(b, zv, sub);
        b.x(sub);
        let hi_z = &zv[256 - guard..];
        let hi_b = &lam[256 - guard..];
        for &q in hi_z { b.cx(sub, q); }
        if sq_mbu {
            uncompute_add_ovf_mbu(b, hi_b, hi_z, k, pool);
        } else {
            add_ovf_probe(b, hi_b, hi_z, k, None, pool, dirty);
        }
        for &q in hi_z { b.cx(sub, q); }
        b.x(sub);
        if do_sub { b.x(sub); }
    };

    // Exact modular +/- M_i step for the leading rows (with optional fused double):
    let mod_addsub_m = |b: &mut B, zv: &mut Vec<QubitId>, i: usize, fused_double: bool| {
        debug_assert!(i >= 229 - extra && i <= 255);
        b.cx(lam[i], sub);
        b.cx(lam[i - 1], sub);
        b.x(lam[i - 1]);
        for &q in &lam[0..i - 1] { b.cx(lam[i - 1], q); }

        if fused_double { zv.rotate_right(1); }
        b.x(zv[0]);
        b.x(c0);
        b.cx(zv[0], c0);
        let mut tail_vec: Vec<QubitId> = Vec::with_capacity(257 - i);
        tail_vec.extend_from_slice(&zv[i..256]);
        tail_vec.push(k);
        let need = tail_vec.len().saturating_sub(2);
        add_signed_tail(b, sub, c0, &zv[1..i], &lam[0..i - 1], &tail_vec, h, &pool[..need], dirty, &pool[need..]);
        b.cx(zv[0], c0);
        b.x(c0);

        if fused_double {
            fold_fused_odd(b, zv, sub);
        } else {
            fold_signed(b, zv, sub);
        }

        b.x(sub);
        let hi_z = &zv[256 - guard..];
        for &q in hi_z { b.cx(sub, q); }
        if sq_mbu {
            uncompute_add_ovf_short_mbu(b, &lam[256 - guard - 1..i - 1], hi_z, k, pool);
        } else {
            add_ovf_probe_short(b, &lam[256 - guard - 1..i - 1], hi_z, k, pool);
        }
        for &q in hi_z { b.cx(sub, q); }
        b.x(sub);

        for &q in &lam[0..i - 1] { b.cx(lam[i - 1], q); }
        b.x(lam[i - 1]);
        b.cx(lam[i - 1], sub);
        b.cx(lam[i], sub);
    };

    // Tail-truncated +/- (M_j << off) step (no k overflow, off + j + tail_len <= 256):
    let add_tail_m_no_k = |b: &mut B, zv: &[QubitId], off: usize, j: usize, tail_len: usize| {
        debug_assert!(off + j + tail_len <= 256);
        b.cx(lam[j], sub);
        b.cx(lam[j - 1], sub);
        if j >= 2 {
            b.x(lam[j - 1]);
            for &q in &lam[0..j - 1] { b.cx(lam[j - 1], q); }
            b.x(zv[off]);
            b.x(c0);
            b.cx(zv[off], c0);
            let tl = &zv[off + j..off + j + tail_len];
            let need = tail_len.saturating_sub(2);
            add_signed_tail(b, sub, c0, &zv[off + 1..off + j], &lam[0..j - 1], tl, h, &pool[..need], dirty, &pool[need..]);
            b.cx(zv[off], c0);
            b.x(c0);
            for &q in &lam[0..j - 1] { b.cx(lam[j - 1], q); }
            b.x(lam[j - 1]);
        } else {
            // j == 1: M_1 == 1
            b.x(zv[off]);
            b.x(c0);
            b.cx(zv[off], c0);
            let zero_w = pool[0];
            let rest = &pool[1..];
            let tl = &zv[off + 2..off + 1 + tail_len];
            let need = tl.len().saturating_sub(2);
            add_signed_tail(b, sub, c0, &zv[off + 1..off + 2], &[zero_w], tl, h, &rest[..need], dirty, &rest[need..]);
            b.cx(zv[off], c0);
            b.x(c0);
        }
        b.cx(lam[j - 1], sub);
        b.cx(lam[j], sub);
    };

    // Column-blocked multi-row tail sharing for `k >= 2` consecutive rows `(off0+r, j0+r)`:
    //   Rewrites (1 - 2*sig_r)*M_{j_r} << off_r == (U_r << off_r) - sig_r * 2^cut where
    //   U_r[0] = 1, U_r[1..j_r] = lam[0..j_r-1] ^ !lam[j_r], U_r[j_r..W_r] = sig_r.
    //   Computes all k rows' carries column-by-column, adds the single signed overflow
    //   Delta = sum_r (car[r] - sig_r) into zv[cut..cut+tail_len] ONCE, then uncomputes
    //   all carries in 0 T via and_u!
    let add_tail_m_block = |b: &mut B, zv: &[QubitId], off0: usize, j0: usize, k: usize, tail_len: usize| {
        debug_assert!(k >= 2 && k <= 6);
        let cut = (off0 + k - 1) + (j0 + k - 1);
        debug_assert!(cut + tail_len <= 256);
        let w_ovf: usize = if k <= 3 { 3 } else { 4 };
        let mut car_offsets = Vec::with_capacity(k + 1);
        let mut total_car = 0usize;
        for r in 0..k {
            car_offsets.push(total_car);
            total_car += cut - (off0 + r);
        }
        car_offsets.push(total_car);
        let ovf_anc_n = match k {
            2 => 4,
            3 => 5,
            4 => 7,
            _ => 2 * k * (w_ovf - 1),
        };
        let (car_all, rest) = pool.split_at(total_car);
        let (ovf, rest) = rest.split_at(w_ovf);
        let (nsig, rest) = rest.split_at(k);
        let (ovf_anc, tail_pool) = rest.split_at(ovf_anc_n);
        let car = |r: usize, i: usize| -> QubitId { car_all[car_offsets[r] + i] };

        let xor_u_bit = |b: &mut B, r: usize, i: usize, dst: QubitId| {
            let j_r = j0 + r;
            if i == 0 {
                b.x(dst);
            } else if i < j_r {
                b.cx(lam[i - 1], dst);
                b.cx(lam[j_r], dst);
                b.x(dst);
            } else {
                b.cx(lam[j_r], dst);
                b.cx(lam[j_r - 1], dst);
            }
        };

        // 1. Forward column-by-column carry accumulation into zv[off0..cut]
        for col in off0..cut {
            for r in 0..k {
                let off_r = off0 + r;
                if col < off_r { continue; }
                let i = col - off_r;
                if i == 0 {
                    b.cx(zv[col], car(r, 0));
                    b.x(zv[col]);
                } else {
                    xor_u_bit(b, r, i, h);
                    let c_in = car(r, i - 1);
                    let c_out = car(r, i);
                    b.cx(c_in, zv[col]);
                    b.cx(c_in, h);
                    b.and_c(zv[col], h, c_out);
                    b.cx(c_in, c_out);
                    b.cx(h, zv[col]);
                    b.cx(c_in, zv[col]);
                    b.cx(c_in, h);
                    xor_u_bit(b, r, i, h);
                }
            }
        }

        // 2. Build signed w_ovf-bit Delta = sum_r (car_out[r] + (1 - sig_r)) - k (0 T reverse via and_u!)
        b.begin();
        for r in 0..k {
            let j_r = j0 + r;
            b.x(nsig[r]);
            b.cx(lam[j_r], nsig[r]);
            b.cx(lam[j_r - 1], nsig[r]);
        }
        let fa_ro = |b: &mut B, x: QubitId, y: QubitId, z: QubitId, s_dst: QubitId, c_dst: QubitId| {
            b.cx(z, x);
            b.cx(z, y);
            b.and_c(x, y, c_dst);
            b.cx(z, c_dst);
            b.cx(x, s_dst);
            b.cx(y, s_dst);
            b.cx(z, s_dst);
            b.cx(z, y);
            b.cx(z, x);
        };
        if k == 2 {
            // For four bits of weight one, a full adder followed by
            // a half adder leaves exactly two bits of weight two.
            // Delta = parity + 2*(c0a+c1a-1), so its sign is NOR.
            let b0 = car(0, cut - off0 - 1);
            let b2 = car(1, cut - off0 - 2);
            let (c0a, c1a) = (ovf_anc[0], ovf_anc[1]);
            fa_ro(b, b0, nsig[0], b2, ovf[0], c0a);
            b.and_c(ovf[0], nsig[1], c1a);
            b.cx(nsig[1], ovf[0]);
            b.x(c0a);
            b.x(c1a);
            b.and_c(c0a, c1a, ovf[2]);
            b.x(c1a);
            b.x(c0a);
            b.cx(c0a, ovf[1]);
            b.cx(c1a, ovf[1]);
            b.x(ovf[1]);
        } else if k == 3 {
            // Exact 5-T CSA for 6 bits (b0..b5) - 3 in 3-bit signed:
            let b0 = car(0, cut - off0 - 1);
            let b1 = nsig[0];
            let b2 = car(1, cut - (off0 + 1) - 1);
            let b3 = nsig[1];
            let b4 = car(2, cut - (off0 + 2) - 1);
            let b5 = nsig[2];
            let (c0a, c1a, c2a, m2a, c3a) = (ovf_anc[0], ovf_anc[1], ovf_anc[2], ovf_anc[3], ovf_anc[4]);
            fa_ro(b, b0, b1, b2, ovf[0], c0a);
            fa_ro(b, b3, b4, b5, ovf[1], c1a);
            b.and_c(ovf[0], ovf[1], c2a);
            b.cx(ovf[1], ovf[0]); // ovf[0] = sum_bit0
            b.cx(b3, ovf[1]); b.cx(b4, ovf[1]); b.cx(b5, ovf[1]); // clear ovf[1] -> |0>
            fa_ro(b, c0a, c1a, c2a, ovf[1], m2a); // ovf[1] = p2, m2a = m2
            // sum - 3 == sum + 5 (mod 8):
            b.and_c(ovf[0], ovf[1], c3a);
            b.cx(m2a, ovf[2]);
            b.cx(c3a, ovf[2]);
            b.x(ovf[2]);
            b.cx(ovf[0], ovf[1]);
            b.x(ovf[0]);
        } else if k == 4 {
            // Exact 7-T CSA for 8 bits (b0..b7) - 4 in 4-bit signed:
            let b0 = car(0, cut - off0 - 1);
            let b1 = nsig[0];
            let b2 = car(1, cut - (off0 + 1) - 1);
            let b3 = nsig[1];
            let b4 = car(2, cut - (off0 + 2) - 1);
            let b5 = nsig[2];
            let b6 = car(3, cut - (off0 + 3) - 1);
            let b7 = nsig[3];
            let (c0a, c1a, c2a, c3a, d0a, d1a, m8a) = (
                ovf_anc[0], ovf_anc[1], ovf_anc[2], ovf_anc[3], ovf_anc[4], ovf_anc[5], ovf_anc[6],
            );
            fa_ro(b, b0, b1, b2, ovf[0], c0a);
            fa_ro(b, b3, b4, b5, ovf[1], c1a);
            b.and_c(b6, b7, c2a);
            b.cx(b6, ovf[2]); b.cx(b7, ovf[2]);
            fa_ro(b, ovf[0], ovf[1], ovf[2], ovf[3], c3a); // ovf[3] = sum_bit0
            b.cx(b0, ovf[0]); b.cx(b1, ovf[0]); b.cx(b2, ovf[0]);
            b.cx(b3, ovf[1]); b.cx(b4, ovf[1]); b.cx(b5, ovf[1]);
            b.cx(b6, ovf[2]); b.cx(b7, ovf[2]);
            b.cx(ovf[3], ovf[0]); b.cx(ovf[0], ovf[3]); // move sum_bit0 -> ovf[0], clear ovf[3]
            fa_ro(b, c0a, c1a, c2a, ovf[1], d0a); // ovf[1] = t0
            b.and_c(ovf[1], c3a, d1a);
            b.cx(c3a, ovf[1]); // ovf[1] = sum_bit1
            b.and_c(d0a, d1a, m8a); // m8a = sum_bit3
            b.cx(d0a, ovf[2]); b.cx(d1a, ovf[2]); // ovf[2] = p4 = sum_bit2
            // sum - 4 == sum + 12 (mod 16): bit2 = !p4, bit3 = !(m8a ^ p4)
            b.cx(m8a, ovf[3]);
            b.cx(ovf[2], ovf[3]);
            b.x(ovf[3]);
            b.x(ovf[2]);
        } else {
            let init_val = (1usize << w_ovf) - k;
            for m in 0..w_ovf {
                if (init_val >> m) & 1 != 0 { b.x(ovf[m]); }
            }
            let mut a_pos = 0usize;
            for r in 0..k {
                let w_r = cut - (off0 + r);
                for &bit in &[car(r, w_r - 1), nsig[r]] {
                    let anc = &ovf_anc[a_pos..a_pos + w_ovf - 1];
                    a_pos += w_ovf - 1;
                    b.and_c(bit, ovf[0], anc[0]);
                    b.cx(bit, ovf[0]);
                    for m in 1..w_ovf - 1 {
                        b.and_c(anc[m - 1], ovf[m], anc[m]);
                        b.cx(anc[m - 1], ovf[m]);
                    }
                    b.cx(anc[w_ovf - 2], ovf[w_ovf - 1]);
                }
            }
        }
        let ovf_rec = b.end();
        b.play(&ovf_rec, false);

        // 3. Single shared tail add: zv[cut..cut+tail_len] += signed(ovf)
        //    With c0 == 0: sig==0 => zv + mag; sig==1 => zv - (~ovf) - 1 == zv - |D|!
        let sign_ovf = ovf[w_ovf - 1];
        let mag = &ovf[..w_ovf - 1];
        for &q in mag { b.cx(sign_ovf, q); }
        let tl = &zv[cut + mag.len()..cut + tail_len];
        let need_anc = tl.len().saturating_sub(2).min(tail_pool.len());
        let (t_anc, t_andc) = tail_pool.split_at(need_anc);
        add_signed_tail(b, sign_ovf, c0, &zv[cut..cut + mag.len()], mag, tl, h, t_anc, dirty, t_andc);
        for &q in mag { b.cx(sign_ovf, q); }

        // 4. Uncompute ovf -> |0> in 0 T!
        b.play(&ovf_rec, true);

        // 5. Reverse column-by-column carry uncomputation in 0 T (preserving zv[off0..cut]!)
        for col in (off0..cut).rev() {
            b.cx(zv[col], c0);
            for r in (0..k).rev() {
                let off_r = off0 + r;
                if col < off_r { continue; }
                let i = col - off_r;
                if i == 0 {
                    b.x(c0);
                    b.cx(c0, car(r, 0));
                } else {
                    xor_u_bit(b, r, i, h);
                    let c_in = car(r, i - 1);
                    let c_out = car(r, i);
                    b.cx(c_in, h);
                    b.cx(c_in, c0);
                    b.cx(h, c0);
                    b.cx(c_in, c_out);
                    b.and_u(c0, h, c_out);
                    b.cx(c_in, h);
                    b.cx(c_in, c0);
                    xor_u_bit(b, r, i, h);
                }
            }
            // c0 now holds zv_old[col]; erase via zv_old[col] ^ zv_new[col] = XOR_r(U_r[i] ^ c_in)!
            b.cx(zv[col], c0);
            for r in 0..k {
                let off_r = off0 + r;
                if col < off_r { continue; }
                let i = col - off_r;
                xor_u_bit(b, r, i, c0);
                if i > 0 { b.cx(car(r, i - 1), c0); }
            }
        }
    };

    // Exact mini-DP partitioning `count` rows `(off_base+r, j_base+r)` into solo or k-row blocks.
    let add_tail_m_group = |b: &mut B, zv: &[QubitId], off_base: usize, j_base: usize, count: usize, tail_len: usize| {
        let blk_on = std::env::var("LEHMER_SQ_BLK").map(|v| v != "0").unwrap_or(true);
        let mut dp = vec![usize::MAX; count + 1];
        let mut pick = vec![1usize; count + 1];
        dp[0] = 0;
        for pos in 1..=count {
            let j_s = j_base + pos - 1;
            let solo_c = j_s.saturating_sub(1) + tail_len.saturating_sub(1);
            dp[pos] = dp[pos - 1] + solo_c;
            pick[pos] = 1;
            if !blk_on { continue; }
            for k in 2..=pos.min(6) {
                let start = pos - k;
                let off0 = off_base + start;
                let j0 = j_base + start;
                let cut = (off0 + k - 1) + (j0 + k - 1);
                if cut + tail_len > 256 { continue; }
                let w_ovf: usize = if k <= 3 { 3 } else { 4 };
                let total_car: usize = (0..k).map(|r| cut - (off0 + r)).sum();
                let ovf_anc_n = match k {
                    2 => 4,
                    3 => 5,
                    4 => 7,
                    _ => 2 * k * (w_ovf - 1),
                };
                let need_p = total_car + w_ovf + k + ovf_anc_n + tail_len;
                if need_p > pool.len() { continue; }
                let blk_c = (total_car - k) + ovf_anc_n + (tail_len - 1);
                if dp[start] + blk_c < dp[pos] {
                    dp[pos] = dp[start] + blk_c;
                    pick[pos] = k;
                }
            }
        }
        let mut segs: Vec<(usize, usize)> = Vec::new();
        let mut cur = count;
        while cur > 0 {
            let k = pick[cur];
            segs.push((cur - k, k));
            cur -= k;
        }
        for (start, k) in segs.into_iter().rev() {
            if k == 1 {
                add_tail_m_no_k(b, zv, off_base + start, j_base + start, tail_len);
            } else {
                add_tail_m_block(b, zv, off_base + start, j_base + start, k, tail_len);
            }
        }
    };

    // The first 2 * end wires hold tmp, zero padding and the fold
    // adder's carries. Keep the compressor above all three during use.
    let prepare_977 = |b: &mut B, m: &[QubitId], tmp: &[QubitId], rest: &[QubitId]| {
        let need = super::lehmer_inv::sparse_977_need(m.len());
        b.begin();
        if pool.len() >= 2 * end + need {
            super::lehmer_inv::sparse_977(b, m, tmp, &pool[2 * end..]);
        } else {
            for j in 0..m.len() {
                b.cx(m[j], tmp[j]);
                b.cx(m[j], tmp[10 + j]);
            }
            add_unsigned(b, &tmp[6..], m, true, c0, h, rest, dirty);
            add_unsigned(b, &tmp[4..], m, false, c0, h, rest, dirty);
        }
        b.end_carry_pair()
    };

    // Radix-256 halving (`do_double == false`) or exact inverse radix-256 doubling (`do_double == true`):
    // ~112 T vs 2 x 73 = 146 T for 2x radix-16! Uses 120 pool wires (pool.len() >= 132).
    let fold_shift_8 = |b: &mut B, zv: &mut Vec<QubitId>, do_double: bool| {
        if do_double { zv.rotate_right(8); }
        let (tmp, rest) = pool.split_at(18);
        let (zeros14, rest) = rest.split_at(14);
        let (padding, carries) = rest.split_at(tail_w);
        let carries = &carries[..end];
        b.begin();
        add_unsigned(b, &zv[4..8], &zv[0..4], false, c0, h, pool, dirty);
        add_unsigned(b, &zv[5..8], &zv[0..3], false, c0, h, pool, dirty);
        let m = &zv[0..8];
        let prep_qm = prepare_977(b, m, tmp, rest);
        b.play(&prep_qm, false);
        let mut sub_reg = Vec::with_capacity(end);
        sub_reg.extend_from_slice(&tmp[8..18]);
        sub_reg.extend_from_slice(zeros14);
        sub_reg.extend_from_slice(m);
        sub_reg.extend_from_slice(padding);
        b.x(sub);
        b.x(c0);
        add_signed_tail(b, sub, c0, &zv[8..8 + end], &sub_reg, &[], h, &[], dirty, carries);
        b.x(c0);
        b.x(sub);
        b.play(&prep_qm, true);
        let rec = b.end();
        b.play(&rec, do_double);
        if !do_double { zv.rotate_left(8); }
    };

    // Radix-1024 halving (`do_double == false`) or exact inverse doubling (`do_double == true`):
    // 10 = log2(1024) is the largest radix where m and 1024*m do not overlap in 20 bits!
    // Uses 977^{-1} == 0x131 == (1+16)(1+32)(1+256)(1+512) (mod 1024) in 10 T -> ~125 T / 10 bits (12.5 T/bit)!
    let fold_shift_10 = |b: &mut B, zv: &mut Vec<QubitId>, do_double: bool| {
        if do_double { zv.rotate_right(10); }
        let (tmp, rest) = pool.split_at(20);
        let (zeros12, rest) = rest.split_at(12);
        let (padding, carries) = rest.split_at(tail_w);
        let carries = &carries[..end];
        b.begin();
        add_unsigned(b, &zv[8..10], &zv[4..6], false, c0, h, pool, dirty);
        add_unsigned(b, &zv[4..10], &zv[0..4], false, c0, h, pool, dirty);
        add_unsigned(b, &zv[5..10], &zv[0..5], false, c0, h, pool, dirty);
        add_unsigned(b, &zv[8..10], &zv[0..2], false, c0, h, pool, dirty);
        b.cx(zv[0], zv[9]);
        let m = &zv[0..10];
        let prep_qm = prepare_977(b, m, tmp, rest);
        b.play(&prep_qm, false);
        let mut sub_reg = Vec::with_capacity(end);
        sub_reg.extend_from_slice(&tmp[10..20]);
        sub_reg.extend_from_slice(zeros12);
        sub_reg.extend_from_slice(m);
        sub_reg.extend_from_slice(padding);
        b.x(sub);
        b.x(c0);
        add_signed_tail(b, sub, c0, &zv[10..10 + end], &sub_reg, &[], h, &[], dirty, carries);
        b.x(c0);
        b.x(sub);
        b.play(&prep_qm, true);
        let rec = b.end();
        b.play(&rec, do_double);
        if !do_double { zv.rotate_left(10); }
    };

    // Use a dense offset through the triangular rows. Loading the square
    // constant here also avoids a short carry test at the final boundary.
    let translate = !z_is_zero && negate_z && !invert && !b.is_recording()
        && (force_translate && work.len() >= 132
            || ((pool.len() >= 256 || (narrow && work.len() >= 228))
                && super::lehmer_pl::staged_v4()));

    let mut zv = z.to_vec();
    if z_is_zero {
        // Skip negate_z AND all 254 halvings; preload CONST_ADD * 2^{-254} mod p in 0 T!
        zv.rotate_left(254);
        for j in 0..256 {
            if kbit0(j) { b.x(zv[j]); }
        }
    } else {
        if translate {
            use super::frogdrop_sched::{p, N};
            let [a, d, e, f] = CONST_ADD;
            let offset = (N::from_limbs([a, d, e, f, 0, 0]) + horner_shift()) % p();
            field_difference(b, z, offset, true, &work, lam);
        } else if negate_z {
            for &q in &zv { b.x(q); }
            b.x(sub);
            fold_u(b, &zv, sub, 4, true);
            b.x(sub);
        }

        // Halve 254 times = 25 * 10 + 4: zv <- z_init * 2^{-254} mod p
        for _ in 0..25 {
            fold_shift_10(b, &mut zv, false);
        }
        fold_shift_r(b, &mut zv, 4, false);
    }

    // i = 255 (no double before)
    mod_addsub_m(b, &mut zv, 255, false);

    // With the longer tail, move two more groups to the fused path.
    for i in (229 - extra..=254).rev() {
        mod_addsub_m(b, &mut zv, i, true);
    }

    // The next four rows take all remaining bits up to bit 256.
    for i in (225 - extra..=228 - extra).rev() {
        zv.rotate_right(1);
        fold_u(b, &zv, zv[0], 4, false);
        add_tail_m_no_k(b, &zv, 0, i, 256 - i);
    }

    // One radix-16 group.
    fold_shift_r(b, &mut zv, 4, true);
    add_tail_m_group(b, &zv, 0, 221 - extra, 4, tail_w);

    // One radix-256 group.
    fold_shift_8(b, &mut zv, true);
    add_tail_m_group(b, &zv, 0, 213 - extra, 8, tail_w);

    // Finish the radix-1024 groups at row 33 in both layouts.
    for g10 in (0..18 - extra / 10).rev() {
        let j_top = 42 + 10 * g10;
        fold_shift_10(b, &mut zv, true);
        add_tail_m_group(b, &zv, 0, j_top - 9, 10, tail_w);
    }
    // Right after j == 33 (32 doublings remaining): + 2^{32} * lam
    mod_addsub_lam(b, &zv, false);

    // i = 32..=13: 2 radix-1024 groups
    for &j_top in &[32usize, 22] {
        fold_shift_10(b, &mut zv, true);
        add_tail_m_group(b, &zv, 0, j_top - 9, 10, tail_w);
    }

    // i = 12..=1: batched radix-16 between the remaining (C - 1) * lam terms (+2^10 - 2^5 - 2^4)
    for &i in &[12usize, 11] {
        zv.rotate_right(1);
        fold_u(b, &zv, zv[0], 4, false);
        add_tail_m_no_k(b, &zv, 0, i, tail_w);
        if i == 11 {
            mod_addsub_lam(b, &zv, false);
        }
    }
    fold_shift_r(b, &mut zv, 4, true);
    add_tail_m_group(b, &zv, 0, 7, 4, tail_w);
    for &i in &[6usize, 5] {
        zv.rotate_right(1);
        fold_u(b, &zv, zv[0], 4, false);
        add_tail_m_no_k(b, &zv, 0, i, tail_w);
        mod_addsub_lam(b, &zv, true);
    }
    fold_shift_r(b, &mut zv, 4, true);
    add_tail_m_group(b, &zv, 0, 1, 4, tail_w);

    // Final + CONST_ADD (mod p) — already folded in 0 T when z_is_zero == true!
    if translate {
        field_difference(b, z, horner_shift(), false, &work, lam);
    } else if !z_is_zero {
        if pool.len() >= 255 {
            add_const_chunk(b, &zv, kbit, None, k, &pool[..255]);
        } else {
            add_const_chunk(b, &zv[..128], kbit, None, sub, &pool[..127]);
            add_const_chunk(b, &zv[128..256], |j| kbit(128 + j), Some(sub), k, &pool[..127]);
            const_ovf_probe(b, &zv[..128], kbit, true, Some(sub), &pool[..128]);
        }
        fold_u(b, &zv, k, 0, false);
        const_ovf_probe(b, &zv[256 - guard..], |j| kbit(256 - guard + j), true, Some(k), &pool[..guard]);
    }

    assert_eq!(zv, z);
    if invert {
        let rec = b.end();
        b.play(&rec, true);
    }
    b.free_n(&work);
}

#[cfg(test)]
#[test]
fn narrow_sum_exact() {
    use super::tests_frogdrop::{run, Rng};
    let mut rng = Rng::new(0x5a17);
    // Exhaust all 11-bit inputs and all control combinations, including
    // simultaneous sources. Put the outgoing carry in bit 11.
    for scratch in 0..=11 {
        let mut b = B::new();
        let x = b.alloc_n(12);
        let ctl = b.alloc_n(3);
        let bank = b.alloc_n(scratch);
        let dirty = b.alloc_n(16);
        let masks = [1u16, 976, 1952];
        let src: Vec<_> = (0..12).map(|i| {
            let mut terms = ctl.iter().zip(masks).filter(|(_, m)| m >> i & 1 != 0).map(|(&q, _)| q);
            FoldBit(terms.next(), terms.next())
        }).collect();
        narrow_sum(&mut b, &x, &src, &bank, &dirty);
        b.flush_dependency();
        for group in 0..256 {
            let mut init = vec![0u64; b.width() as usize];
            for &q in &dirty { init[q.0 as usize] = rng.next(); }
            let mut want = init.clone();
            for lane in 0..64 {
                let v = 64 * group + lane;
                let mut addend = 0;
                for (i, &q) in ctl.iter().enumerate() {
                    if (v >> (11 + i)) & 1 != 0 {
                        addend ^= masks[i] as usize;
                        init[q.0 as usize] |= 1 << lane;
                        want[q.0 as usize] |= 1 << lane;
                    }
                }
                let sum = (v & 2047) + addend;
                for (i, &q) in x.iter().enumerate() {
                    init[q.0 as usize] |= (((v & 2047) >> i & 1) as u64) << lane;
                    want[q.0 as usize] |= ((sum >> i & 1) as u64) << lane;
                }
            }
            let sim = run(&b.ops, init.len(), &|w| w.copy_from_slice(&init));
            assert_eq!(sim.phase, 0, "scratch={scratch} group={group}");
            assert_eq!(sim.q, want, "scratch={scratch} group={group}");
        }
    }
}

#[cfg(test)]
#[test]
fn lehmer_mul_mod_p_signed_gate_test() {
    use super::frogdrop_sched::{p, N};
    use super::tests_frogdrop::{run, Rng};
    let pv = p();
    let mut rng = Rng::new(0x1337_cafe);
    let rand_mod_p = |r: &mut Rng| -> N {
        let mut x = N::ZERO;
        for w in 0..4 { x |= N::from(r.next()) << (64 * w); }
        x % pv
    };
    let mut cases: Vec<(N, N, N)> = Vec::with_capacity(64);
    // Edge cases: a=0, a=1, b=0, p-1, a==b (x != 0 for sq_horner since dx != 0 on EC point add)
    cases.push((N::ZERO, rand_mod_p(&mut rng), N::from(1u64)));
    cases.push((N::from(1u64), rand_mod_p(&mut rng), rand_mod_p(&mut rng)));
    cases.push((rand_mod_p(&mut rng), N::ZERO, rand_mod_p(&mut rng)));
    cases.push((pv - N::from(1u64), rand_mod_p(&mut rng), rand_mod_p(&mut rng)));
    let sq_v = rand_mod_p(&mut rng);
    cases.push((sq_v, sq_v, rand_mod_p(&mut rng)));
    while cases.len() < 64 {
        cases.push((rand_mod_p(&mut rng), rand_mod_p(&mut rng), rand_mod_p(&mut rng)));
    }
    let put_n = |w: &mut [u64], qs: &[QubitId], shot: usize, v: &N| {
        for (i, &q) in qs.iter().enumerate() {
            if v.bit(i) { w[q.0 as usize] |= 1 << shot } else { w[q.0 as usize] &= !(1 << shot) }
        }
    };
    let get_n = |w: &[u64], qs: &[QubitId], shot: usize| -> N {
        let mut v = N::ZERO;
        for (i, &q) in qs.iter().enumerate() {
            if (w[q.0 as usize] >> shot) & 1 == 1 { v |= N::from(1u64) << i; }
        }
        v
    };

    let mul_mod_ref = |a: N, b: N| -> N {
        let mut acc = N::ZERO;
        for i in (0..256).rev() {
            acc = (acc + acc) % pv;
            if a.bit(i) { acc = (acc + b) % pv; }
        }
        acc
    };

    // 1. Test z_is_zero=true forward (z <- a*b mod p) AND exact inverse (z -> 0) at compact and full widths.
    for &scratch_n in &[24usize, 29, 31, 49, 66, 67, 79, 129, 189, 260, 310] {
        let mut b = B::new();
        let a = b.alloc_n(256);
        let bb = b.alloc_n(256);
        let z = b.alloc_n(256);
        mul_mod_p_signed(&mut b, &z, &a, &bb, true, false, false, scratch_n, &[]);
        let tof_fwd = b.tof;
        let cond_fwd = b.map_conditional_tof;
        let pk = b.peak;
        b.flush_dependency();
        let sim = run(&b.ops, pk as usize, &|w| {
            for (s, (av, bv, _)) in cases.iter().enumerate() {
                put_n(w, &a, s, av);
                put_n(w, &bb, s, bv);
            }
        });
        assert_eq!(sim.phase, 0, "mul_mod_p_signed fwd phase error (scratch={scratch_n})");
        for (s, (av, bv, _)) in cases.iter().enumerate() {
            let exp = mul_mod_ref(*av, *bv);
            assert_eq!(get_n(&sim.q, &a, s), *av, "a mutated shot {s} (scratch={scratch_n})");
            assert_eq!(get_n(&sim.q, &bb, s), *bv, "b mutated shot {s} (scratch={scratch_n})");
            assert_eq!(get_n(&sim.q, &z, s), exp, "z mismatch shot {s} (scratch={scratch_n})");
        }
        for wi in 768..pk as usize {
            assert_eq!(sim.q[wi], 0, "ancilla garbage wire {wi} (scratch={scratch_n})");
        }
        let exp_fwd = tof_fwd - cond_fwd / 2;
        eprintln!("mul_mod_p_signed fwd (scratch={scratch_n}, pk={pk}): emit={tof_fwd} exp={exp_fwd} T — PASS 64/64!");

        // Also test exact inverse (z = a*b -> |0>)!
        let mut bi = B::new();
        let ai = bi.alloc_n(256);
        let bbi = bi.alloc_n(256);
        let zi = bi.alloc_n(256);
        mul_mod_p_signed(&mut bi, &zi, &ai, &bbi, true, false, true, scratch_n, &[]);
        let tof_inv = bi.tof;
        let pki = bi.peak;
        bi.flush_dependency();
        let sim_i = run(&bi.ops, pki as usize, &|w| {
            for (s, (av, bv, _)) in cases.iter().enumerate() {
                let exp = mul_mod_ref(*av, *bv);
                put_n(w, &ai, s, av);
                put_n(w, &bbi, s, bv);
                put_n(w, &zi, s, &exp);
            }
        });
        assert_eq!(sim_i.phase, 0, "mul_mod_p_signed inv phase error (scratch={scratch_n})");
        for (s, (av, bv, _)) in cases.iter().enumerate() {
            assert_eq!(get_n(&sim_i.q, &ai, s), *av, "inv a mutated shot {s} (scratch={scratch_n})");
            assert_eq!(get_n(&sim_i.q, &bbi, s), *bv, "inv b mutated shot {s} (scratch={scratch_n})");
            assert_eq!(get_n(&sim_i.q, &zi, s), N::ZERO, "inv z not erased shot {s} (scratch={scratch_n})");
        }
        for wi in 768..pki as usize {
            assert_eq!(sim_i.q[wi], 0, "inv ancilla garbage wire {wi} (scratch={scratch_n})");
        }
        eprintln!("mul_mod_p_signed inv (scratch={scratch_n}, pk={pki}): emit={tof_inv} T — PASS 64/64!");
    }

    // 2. Test sq_horner_signed (x <- lam^2 - x mod p) at Q=720 (205 scratch) and Q=1040 (260 scratch)
    for &scratch_n in &[205usize, 260usize] {
        let mut b = B::new();
        let x = b.alloc_n(256);
        let lam = b.alloc_n(256);
        let dirty = b.alloc_n(0);
        mul_mod_p_signed(&mut b, &x, &lam, &lam, false, true, false, scratch_n, &dirty);
        let tof_sq = b.tof;
        let pk = b.peak;
        b.flush_dependency();
        let sim = run(&b.ops, pk as usize, &|w| {
            for (s, (av, _, xv)) in cases.iter().enumerate() {
                put_n(w, &lam, s, av);
                put_n(w, &x, s, xv);
            }
        });
        assert_eq!(sim.phase, 0, "sq_horner_signed phase error (scratch={scratch_n})");
        for (s, (av, _, xv)) in cases.iter().enumerate() {
            let sq = mul_mod_ref(*av, *av);
            let exp = if sq >= *xv { sq - *xv } else { sq + pv - *xv };
            assert_eq!(get_n(&sim.q, &lam, s), *av, "lam mutated shot {s}");
            assert_eq!(get_n(&sim.q, &x, s), exp, "sq_horner mismatch shot {s}");
        }
        for wi in 512..pk as usize {
            assert_eq!(sim.q[wi], 0, "sq ancilla garbage wire {wi}");
        }
        eprintln!("sq_horner_signed (scratch={scratch_n}, pk={pk}): {tof_sq} T — PASS 64/64!");
    }
}

#[cfg(test)]
#[test]
fn staged_square_corners() {
    use super::frogdrop_sched::{p, N};
    use super::tests_frogdrop::run;
    if !super::lehmer_pl::staged_v4() {
        return;
    }
    let one = N::from(1);
    let cases = [
        N::ZERO,
        one,
        p() - one,
        one << 32,
        one << 60,
        one << 127,
        one << 228,
        one << 255,
    ];
    let saved = super::lehmer_pl::lehmer_q_cap();
    for work in (237..=267).chain([268, 287, 334, 384, 387, 484, 564, 964]) {
        // The point addition also keeps a single scratch bit live.
        // Also run the original 268-wire audit with the 48-bit guard.
        super::lehmer_pl::set_lehmer_q_cap(if work == 268 { 780 } else { work + 513 });
        let mut b = B::new();
        let x = b.alloc_n(256);
        let y = b.alloc_n(256);
        sq_mod_p_signed(&mut b, &x, &y, true, work, &[]);
        b.flush_dependency();
        let sim = run(&b.ops, b.width() as usize, &|q| {
            for k in 0..64 {
                for i in 0..256 {
                    q[x[i].0 as usize] |= u64::from(cases[k / 8].bit(i)) << k;
                    q[y[i].0 as usize] |= u64::from(cases[k % 8].bit(i)) << k;
                }
            }
        });
        eprintln!("width={work} avg_T={} phase={:x}", sim.tof / 64, sim.phase);
        for k in 0..64 {
            let a = cases[k % 8];
            let mut want = N::ZERO;
            for i in (0..256).rev() {
                want = (want + want + if a.bit(i) { a } else { N::ZERO }) % p();
            }
            want = (want + p() - cases[k / 8]) % p();
            for i in 0..256 {
                assert_eq!(
                    sim.q[x[i].0 as usize] >> k & 1,
                    u64::from(want.bit(i)),
                    "width={work} lane={k} bit={i}"
                );
                assert_eq!(sim.q[y[i].0 as usize] >> k & 1, u64::from(a.bit(i)));
            }
        }
        assert_eq!(sim.phase, 0);
        assert!(sim.q[512..].iter().all(|&q| q == 0));
    }
    super::lehmer_pl::set_lehmer_q_cap(saved);
}

#[cfg(test)]
#[test]
fn lehmer_sq_mod_p_signed_gate_test() {
    use super::frogdrop_sched::{p, N};
    use super::tests_frogdrop::{run, Rng};
    let pv = p();
    let mut rng = Rng::new(0x501a_beef);
    let rand_mod_p = |r: &mut Rng| -> N {
        let mut x = N::ZERO;
        for w in 0..4 { x |= N::from(r.next()) << (64 * w); }
        x % pv
    };
    let put_n = |w: &mut [u64], qs: &[QubitId], shot: usize, v: &N| {
        for (i, &q) in qs.iter().enumerate() {
            if v.bit(i) { w[q.0 as usize] |= 1 << shot } else { w[q.0 as usize] &= !(1 << shot) }
        }
    };
    let get_n = |w: &[u64], qs: &[QubitId], shot: usize| -> N {
        let mut v = N::ZERO;
        for (i, &q) in qs.iter().enumerate() {
            if (w[q.0 as usize] >> shot) & 1 == 1 { v |= N::from(1u64) << i; }
        }
        v
    };
    let mul_mod_ref = |a: N, b: N| -> N {
        let mut acc = N::ZERO;
        for i in (0..256).rev() {
            acc = (acc + acc) % pv;
            if a.bit(i) { acc = (acc + b) % pv; }
        }
        acc
    };

    for &scratch_n in &[160usize, 205usize, 260usize, 310usize] {
        let mut b = B::new();
        let x = b.alloc_n(256);
        let lam = b.alloc_n(256);
        sq_mod_p_signed(&mut b, &x, &lam, true, scratch_n, &[]);
        let tof_sq = b.tof;
        let pk = b.peak;
        b.flush_dependency();
        let mut total_tested = 0usize;
        for batch in 0..8 {
            let mut cases: Vec<(N, N)> = Vec::with_capacity(64);
            for _ in 0..64 {
                let mut xv = rand_mod_p(&mut rng);
                if xv == N::ZERO { xv = N::from(1u64); }
                let lv = rand_mod_p(&mut rng);
                cases.push((lv, xv));
            }
            let sim = run(&b.ops, pk as usize, &|w| {
                for (s, (lv, xv)) in cases.iter().enumerate() {
                    put_n(w, &lam, s, lv);
                    put_n(w, &x, s, xv);
                }
            });
            assert_eq!(sim.phase, 0, "sq_mod_p_signed phase error (scratch={scratch_n}, batch={batch})");
            for (s, (lv, xv)) in cases.iter().enumerate() {
                let sq = mul_mod_ref(*lv, *lv);
                let exp = if sq >= *xv { sq - *xv } else { sq + pv - *xv };
                assert_eq!(get_n(&sim.q, &lam, s), *lv, "lam mutated batch {batch} shot {s}");
                assert_eq!(get_n(&sim.q, &x, s), exp, "sq_mod_p_signed mismatch batch {batch} shot {s}");
            }
            for wi in 512..pk as usize {
                assert_eq!(sim.q[wi], 0, "sq_mod_p_signed ancilla garbage wire {wi} (scratch={scratch_n})");
            }
            total_tested += 64;
        }
        eprintln!("sq_mod_p_signed (scratch={scratch_n}, pk={pk}): {tof_sq} T — PASS {total_tested}/{total_tested}!");

        // Also test sq_mod_p_signed_zero (forward + inverse)
        let mut bz = B::new();
        let s_reg = bz.alloc_n(256);
        let lamz = bz.alloc_n(256);
        sq_mod_p_signed_zero(&mut bz, &s_reg, &lamz, false, scratch_n, &[]);
        let tof_z_fwd = bz.tof;
        let pkz = bz.peak;
        bz.flush_dependency();
        let mut bzi = B::new();
        let s_regi = bzi.alloc_n(256);
        let lamzi = bzi.alloc_n(256);
        sq_mod_p_signed_zero(&mut bzi, &s_regi, &lamzi, true, scratch_n, &[]);
        let pkzi = bzi.peak;
        bzi.flush_dependency();
        let mut cases: Vec<N> = Vec::with_capacity(64);
        for _ in 0..64 { cases.push(rand_mod_p(&mut rng)); }
        let sim_z = run(&bz.ops, pkz as usize, &|w| {
            for (s, lv) in cases.iter().enumerate() { put_n(w, &lamz, s, lv); }
        });
        assert_eq!(sim_z.phase, 0, "sq_mod_p_signed_zero fwd phase error (scratch={scratch_n})");
        for (s, lv) in cases.iter().enumerate() {
            assert_eq!(get_n(&sim_z.q, &lamz, s), *lv, "zero fwd lam mutated shot {s}");
            assert_eq!(get_n(&sim_z.q, &s_reg, s), mul_mod_ref(*lv, *lv), "zero fwd mismatch shot {s}");
        }
        for wi in 512..pkz as usize {
            assert_eq!(sim_z.q[wi], 0, "zero fwd ancilla garbage wire {wi} (scratch={scratch_n})");
        }
        let sim_zi = run(&bzi.ops, pkzi as usize, &|w| {
            for (s, lv) in cases.iter().enumerate() {
                let sq = mul_mod_ref(*lv, *lv);
                put_n(w, &lamzi, s, lv);
                put_n(w, &s_regi, s, &sq);
            }
        });
        assert_eq!(sim_zi.phase, 0, "sq_mod_p_signed_zero inv phase error (scratch={scratch_n})");
        for (s, lv) in cases.iter().enumerate() {
            assert_eq!(get_n(&sim_zi.q, &lamzi, s), *lv, "zero inv lam mutated shot {s}");
            assert_eq!(get_n(&sim_zi.q, &s_regi, s), N::ZERO, "zero inv s not erased shot {s}");
        }
        for wi in 512..pkzi as usize {
            assert_eq!(sim_zi.q[wi], 0, "zero inv ancilla garbage wire {wi} (scratch={scratch_n})");
        }
        eprintln!("sq_mod_p_signed_zero fwd+inv (scratch={scratch_n}, pk={pkz}): fwd={tof_z_fwd} T — PASS 64/64!");
    }
}

/// x <- lambda^2 - x (mod p) in place (lambda in `lam`, untouched): x <- -x 2^-256, then 256 rounds x = 2x + lam_i lam.
pub(crate) fn sq_horner(b: &mut B, x: &[QubitId], lam: &[QubitId], d: QubitId) {
    let released = (b.peak - b.live) as usize;
    if released >= 4 + 2 * (32 + super::modp_frogdrop::HEAD) {
        return sq_horner_reuse(b, x, lam, d, released.min(260));
    }
    let ms = Ms::alloc(b);
    let c = b.alloc();
    ctrl_neg(b, &ms, x, None, lam);
    let mut xv = x.to_vec();
    for _ in 0..256 {
        super::modp_frogdrop::mod_halve(b, &ms, &mut xv, lam);
    }
    for i in (0..256).rev() {
        super::modp_frogdrop::mod_double(b, &ms, &mut xv, lam);
        b.cx(lam[i], c);
        super::modp_frogdrop::ctrl_modadd(b, &ms, &xv, lam, c, d);
        b.cx(lam[i], c);
    }
    assert_eq!(xv, x.to_vec());
    b.free(c);
    ms.release(b);
}

/// Signed-binary Horner squaring `x <- lam^2 - x (mod p)` for valid secp256k1 field elements (`0 < x < p`, `0 <= lam < p`).
/// Saves ~78k Toffolis over unsigned `sq_horner_reuse` whenever `>= 124` released wires are available.
pub(crate) fn sq_horner_signed(b: &mut B, x: &[QubitId], lam: &[QubitId], d: QubitId) {
    let released = (b.peak - b.live) as usize;
    if released >= 4 + 2 * 66 {
        // Lend the remaining V4 wires to the triangular row partitioner.
        let work = if super::lehmer_pl::staged_v4() { released } else { released.min(268) };
        return sq_mod_p_signed(b, x, lam, true, work, &[]);
    }
    if released >= 4 + 2 * (32 + super::modp_frogdrop::HEAD) {
        return mul_mod_p_signed(b, x, lam, lam, false, true, false, released.min(260), &[]);
    }
    sq_horner(b, x, lam, d);
}

pub fn point_add_pl(b: &mut B) -> (Vec<QubitId>, Vec<QubitId>) {
    use super::payload::NP;
    let x = b.alloc_n(256);
    let y = b.alloc_n(256);
    b.declare_qubits(0, &x);
    b.declare_qubits(1, &y);
    let ox: Vec<BitId> = b.declare_bits(2, 256);
    let oy: Vec<BitId> = b.declare_bits(3, 256);

    // dx, dy (classical offsets loaded 128 bits at a time)
    let cl_op = |b: &mut B, z: &[QubitId], c: &[BitId], sub: bool, dirty: &[QubitId]| {
        let t = b.alloc_n(128);
        let f = b.alloc_n(3);
        modadd_cl(b, z, c, sub, &t, f[0], f[1], f[2], dirty);
        b.free_n(&f);
        b.free_n(&t);
    };
    cl_op(b, &x, &ox, true, &y);
    cl_op(b, &y, &oy, true, &x);
    // payload register: d = dy in y, W = 0 in three more lanes
    let mut p = y.clone();
    p.extend(b.alloc_n(NP - 256));
    let c = from_text(&sched_text()).cols.len();
    let flip = c % 2 == 1;

    // ---------------- T1: forward with payload; lambda
    ck(b, "-- T1");
    b.sect(1);
    // bulengerk round07c: forward row-boundary phases are deferred to the paired inverse traversal
    if std::env::var("FD_NODEFER").is_err() { b.deferred_forward(); }
    let t1 = trav_forward_pl(b, &x, &p, Some(&p));
    if std::env::var("FD_NODEFER").is_err() { b.deferred_suspend(); }
    b.x(p[1]); // offset form -> two's complement W
    {
        let aux = b.alloc_n(4);
        pl_convert(b, &p, &t1.fd.ring[0..255], sign_lane(&t1), flip, &aux);
        b.free_n(&aux);
    }
    // ---------------- T2: inverse without payload
    ck(b, "-- T2");
    b.sect(2);
    if std::env::var("FD_NODEFER").is_err() { b.deferred_inverse(); }
    trav_inverse(b, t1, &p);
    if std::env::var("FD_NODEFER").is_err() { b.deferred_finish(); }
    // ---------------- x: dx' = lambda^2 - dx - 3 ox
    ck(b, "-- x: lambda^2");
    b.sect(5);
    let lam: Vec<QubitId> = (0..256).map(|i| p[NP - 1 - i]).collect();
    sq_horner(b, &x, &lam, p[0]);
    for _ in 0..3 {
        cl_op(b, &x, &ox, true, &lam);
    }
    // ---------------- T3: forward without payload; lambda -> W
    ck(b, "-- T3");
    b.sect(3);
    if std::env::var("FD_NODEFER").is_err() { b.deferred_forward(); }
    let t3 = trav_forward_pl(b, &x, &p, None);
    if std::env::var("FD_NODEFER").is_err() { b.deferred_suspend(); }
    {
        let aux = b.alloc_n(4);
        b.begin();
        pl_convert(b, &p, &t3.fd.ring[0..255], sign_lane(&t3), flip, &aux);
        let r = b.end();
        b.play(&r, true);
        b.free_n(&aux);
    }
    b.x(p[1]);
    // ---------------- T4: inverse with payload: d = lambda dx'
    ck(b, "-- T4");
    b.sect(4);
    if std::env::var("FD_NODEFER").is_err() { b.deferred_inverse(); }
    trav_inverse_pl(b, t3, &p, Some(&p));
    if std::env::var("FD_NODEFER").is_err() { b.deferred_finish(); }
    b.free_n(&p[256..]);
    // ---------------- y3 = -d - oy, x3 = dx' + ox
    ck(b, "-- x3, y3");
    b.sect(6);
    {
        let ms = Ms::alloc(b);
        ctrl_neg(b, &ms, &y, None, &x);
        ms.release(b);
    }
    cl_op(b, &x, &ox, false, &y);
    cl_op(b, &y, &oy, true, &x);
    b.x_barrier(QubitId(super::NONCE as u64));
    b.x_barrier(QubitId(super::NONCE as u64));
    ck(b, "end");
    b.tally_print();
    (x, y)
}

/// z <- z - c (sub) or z + c (mod p, lazy reduction as the shell's other modular adds) for a classical 256-bit c
/// (bits of an input register), with a 128-lane loading register `t`, flags `fb` (half carry/borrow) and `fk`
/// (overflow), carry-in `c0` (all |0>), and >= 65 borrowed lanes `dirty` outside z/t/flags.
pub(crate) fn modadd_cl(b: &mut B, z: &[QubitId], c: &[BitId], sub: bool, t: &[QubitId], fb: QubitId, fk: QubitId, c0: QubitId,
             dirty: &[QubitId]) {
    use super::arith::{down_m, up_m, Dm};
    use super::lehmer_inv::add_unsigned;
    use super::modp_frogdrop::{C, HEAD};
    assert!(z.len() == 256 && c.len() == 256 && t.len() == 128);
    let (zl, zh) = (&z[..128], &z[128..]);
    let (cl, ch) = (&c[..128], &c[128..]);
    let end = tight_product::fold_width().max(32 + HEAD);
    let fold_c_clean = |b: &mut B| {
        let (constant, rest) = t.split_at(end);
        let carries = &rest[..end.min(rest.len())];
        b.begin();
        for (i, &q) in constant.iter().take(64).enumerate() {
            if (C >> i) & 1 != 0 { b.cx(fk, q); }
        }
        let load = b.end();
        b.play(&load, false);
        add_unsigned(b, &z[..end], constant, sub, c0, fb, carries, dirty);
        b.play(&load, true);
    };

    // Single-bit_q classical-bit Gidney + MBU exact path:
    // Classical bits `c[j]` are loaded 1 bit at a time onto a single `bit_q` qubit via `x_if`,
    // freeing all 128 qubits of `t` (plus any spare qubits under cap) as a clean carry ladder!
    //   - One-shot 256-bit (cap >= b.live + 126): 256 + 59 + 127.5 = 442.5 T!
    //   - Asymmetric 2-chunk (lo_n, hi_n) (0 extra qubits needed!): 256 + 59 + 127 + lo_n T
    //     (e.g. 444.0 T @ Q=1280 use_alg_sq, 484 T @ Q=1240, vs 635 T 4-chunk / 1,950 T Cuccaro!).
    let cap = super::lehmer_pl::lehmer_q_cap();
    if !b.is_recording() && cap >= b.live as usize {
        let cl_gidney_add = |b: &mut B, zz: &[QubitId], cb: &[BitId], cin_opt: Option<QubitId>,
                             flag: QubitId, bit_q: QubitId, carries: &[QubitId]| {
            let n = zz.len();
            debug_assert!(n >= 2 && cb.len() == n && carries.len() >= n - 1);
            for j in 0..n - 1 {
                b.x_if(bit_q, cb[j]);
                if j == 0 && cin_opt.is_none() {
                    b.and_c(zz[0], bit_q, carries[0]);
                } else {
                    let ci = if j == 0 { cin_opt.unwrap() } else { carries[j - 1] };
                    b.cx(ci, zz[j]);
                    b.cx(ci, bit_q);
                    b.and_c(zz[j], bit_q, carries[j]);
                    b.cx(ci, carries[j]);
                    b.cx(ci, bit_q);
                }
                b.x_if(bit_q, cb[j]);
            }
            {
                let ci = carries[n - 2];
                b.x_if(bit_q, cb[n - 1]);
                b.cx(ci, zz[n - 1]);
                b.cx(ci, bit_q);
                b.ccx(zz[n - 1], bit_q, flag);
                b.cx(ci, flag);
                b.cx(ci, bit_q);
                b.x_if(bit_q, cb[n - 1]);
                b.x_if(zz[n - 1], cb[n - 1]);
            }
            for j in (0..n - 1).rev() {
                b.x_if(bit_q, cb[j]);
                if j == 0 && cin_opt.is_none() {
                    b.and_u(zz[0], bit_q, carries[0]);
                } else {
                    let ci = if j == 0 { cin_opt.unwrap() } else { carries[j - 1] };
                    b.cx(ci, carries[j]);
                    b.cx(ci, bit_q);
                    b.and_u(zz[j], bit_q, carries[j]);
                    b.cx(ci, bit_q);
                }
                b.x_if(bit_q, cb[j]);
                b.x_if(zz[j], cb[j]);
            }
        };
        let cl_cmp_phase = |b: &mut B, zz: &[QubitId], cb: &[BitId], cin_opt: Option<QubitId>,
                            bit_q: QubitId, carries: &[QubitId]| {
            let n = zz.len();
            debug_assert!(n >= 2 && cb.len() == n && carries.len() >= n - 1);
            for j in 0..n - 1 {
                b.x_if(bit_q, cb[j]);
                if j == 0 && cin_opt.is_none() {
                    b.and_c(zz[0], bit_q, carries[0]);
                } else {
                    let ci = if j == 0 { cin_opt.unwrap() } else { carries[j - 1] };
                    b.cx(ci, zz[j]);
                    b.cx(ci, bit_q);
                    b.and_c(zz[j], bit_q, carries[j]);
                    b.cx(ci, carries[j]);
                    b.cx(ci, bit_q);
                }
                b.x_if(bit_q, cb[j]);
            }
            {
                let ci = carries[n - 2];
                b.z(ci);
                b.x_if(bit_q, cb[n - 1]);
                b.cx(ci, zz[n - 1]);
                b.cx(ci, bit_q);
                b.cz(zz[n - 1], bit_q);
                b.cx(ci, bit_q);
                b.cx(ci, zz[n - 1]);
                b.x_if(bit_q, cb[n - 1]);
            }
            for j in (0..n - 1).rev() {
                b.x_if(bit_q, cb[j]);
                if j == 0 && cin_opt.is_none() {
                    b.and_u(zz[0], bit_q, carries[0]);
                } else {
                    let ci = if j == 0 { cin_opt.unwrap() } else { carries[j - 1] };
                    b.cx(ci, carries[j]);
                    b.cx(ci, bit_q);
                    b.and_u(zz[j], bit_q, carries[j]);
                    b.cx(ci, bit_q);
                    b.cx(ci, zz[j]);
                }
                b.x_if(bit_q, cb[j]);
            }
        };
        let cl_probe_ovf = |b: &mut B, zz: &[QubitId], cb: &[BitId],
                            flag: QubitId, bit_q: QubitId, carries: &[QubitId]| {
            let n = zz.len();
            debug_assert!(n >= 2 && cb.len() == n && carries.len() >= n - 1);
            for j in 0..n - 1 {
                b.x_if(bit_q, cb[j]);
                if j == 0 {
                    b.and_c(zz[0], bit_q, carries[0]);
                } else {
                    let ci = carries[j - 1];
                    b.cx(ci, zz[j]);
                    b.cx(ci, bit_q);
                    b.and_c(zz[j], bit_q, carries[j]);
                    b.cx(ci, carries[j]);
                    b.cx(ci, bit_q);
                }
                b.x_if(bit_q, cb[j]);
            }
            {
                let ci = carries[n - 2];
                b.x_if(bit_q, cb[n - 1]);
                b.cx(ci, zz[n - 1]);
                b.cx(ci, bit_q);
                b.ccx(zz[n - 1], bit_q, flag);
                b.cx(ci, flag);
                b.cx(ci, bit_q);
                b.cx(ci, zz[n - 1]);
                b.x_if(bit_q, cb[n - 1]);
            }
            for j in (0..n - 1).rev() {
                b.x_if(bit_q, cb[j]);
                if j == 0 {
                    b.and_u(zz[0], bit_q, carries[0]);
                } else {
                    let ci = carries[j - 1];
                    b.cx(ci, carries[j]);
                    b.cx(ci, bit_q);
                    b.and_u(zz[j], bit_q, carries[j]);
                    b.cx(ci, bit_q);
                    b.cx(ci, zz[j]);
                }
                b.x_if(bit_q, cb[j]);
            }
        };

        let spare = cap - b.live as usize;
        if spare >= 126 {
            // One-shot 256-bit classical Gidney + MBU (442.5 T exact!)
            let extra = b.alloc_n(126);
            let mut carries = Vec::with_capacity(255);
            carries.extend_from_slice(t);
            carries.push(fb);
            carries.extend_from_slice(&extra);
            // 1. z +-= c mod 2^256 (256 T)
            if sub { for &q in z { b.x(q); } }
            cl_gidney_add(b, z, c, None, fk, c0, &carries);
            if sub { for &q in z { b.x(q); } }
            // 2. Fold fk * C (59 T)
            fold_c_clean(b);
            // 3. Erase fk via one-shot 256-bit MBU phase comparison (0.5 * 255 = 127.5 T expected!)
            b.row_measure(fk);
            b.row_condition(true);
            let start = b.tof;
            if !sub { for &q in z { b.x(q); } }
            cl_cmp_phase(b, z, c, None, c0, &carries);
            if !sub { for &q in z { b.x(q); } }
            b.map_conditional_tof += b.tof - start;
            b.row_condition(false);
            b.free_n(&extra);
            return;
        }

        // Asymmetric 2-chunk (lo_n, hi_n) with lo_n minimized to minimize Step 2 + Step 4 (= 127 + lo_n T)!
        let extra_n = spare.min(125);
        let extra = b.alloc_n(extra_n);
        let mut carries = Vec::with_capacity(128 + extra_n);
        carries.extend_from_slice(t);
        carries.extend_from_slice(&extra);
        let hi_n = (carries.len() + 1).min(254);
        let lo_n = 256 - hi_n;
        let (z_lo, z_hi) = z.split_at(lo_n);
        let (c_lo, c_hi) = c.split_at(lo_n);

        // 1. z +-= c mod 2^256 (lo_n + hi_n = 256 T)
        if sub { for &q in z { b.x(q); } }
        cl_gidney_add(b, z_lo, c_lo, None, fb, c0, &carries);
        cl_gidney_add(b, z_hi, c_hi, Some(fb), fk, c0, &carries);
        if sub { for &q in z { b.x(q); } }

        // 2. Erase fb via lo_n-bit MBU phase comparison (0.5 * (lo_n - 1) T expected!)
        b.row_measure(fb);
        b.row_condition(true);
        let start = b.tof;
        if !sub { for &q in z_lo { b.x(q); } }
        cl_cmp_phase(b, z_lo, c_lo, None, c0, &carries);
        if !sub { for &q in z_lo { b.x(q); } }
        b.map_conditional_tof += b.tof - start;
        b.row_condition(false);

        // 3. Fold fk * C (59 T)
        fold_c_clean(b);

        // 4. Erase fk via lo_n-bit probe + hi_n-bit MBU phase + lo_n-bit unprobe (0.5 * (255 + lo_n) T expected!)
        b.row_measure(fk);
        b.row_condition(true);
        let start = b.tof;
        if !sub { for &q in z { b.x(q); } }
        cl_probe_ovf(b, z_lo, c_lo, fb, c0, &carries);
        cl_cmp_phase(b, z_hi, c_hi, Some(fb), c0, &carries);
        cl_probe_ovf(b, z_lo, c_lo, fb, c0, &carries);
        if !sub { for &q in z { b.x(q); } }
        b.map_conditional_tof += b.tof - start;
        b.row_condition(false);

        b.free_n(&extra);
        return;
    }

    // flag ^= carry of (T~ + t + cin) (cmpl: borrow of T - t - cin) with optional write
    let half = |b: &mut B, tt: &[QubitId], cb: &[BitId], cin: QubitId, flag: QubitId, cmpl: bool, write: bool| {
        load_bits(b, t, cb);
        let u = up_m(b, tt, t, cin, cmpl);
        b.play(&u, false);
        b.cx(t[127], flag);
        let d = down_m(b, tt, t, cin, if write { Dm::Sum } else { Dm::Restore }, cmpl);
        b.play(&d, false);
        load_bits(b, t, cb);
    };
    // z +-= c mod 2^256: fb = low carry/borrow, fk = overall
    half(b, zl, cl, c0, fb, sub, true);
    half(b, zh, ch, fb, fk, sub, true);
    // erase fb: add: fb = borrow(z_lo' - c_lo); sub: fb = carry(z_lo' + c_lo)
    half(b, zl, cl, c0, fb, !sub, false);
    // reduce: add C (add) / subtract C (sub) where fk using t[0..120] (59 T vs ~900 T!)
    fold_c_clean(b);
    // erase fk: add: fk = borrow(z_f - c) (z_f < c); sub: fk = carry(z_f + c) (>= 2^256); both via the halves
    half(b, zl, cl, c0, fb, !sub, false);
    half(b, zh, ch, fb, fk, !sub, false);
    half(b, zl, cl, c0, fb, !sub, false);
}
