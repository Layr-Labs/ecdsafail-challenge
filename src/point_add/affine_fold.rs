//! Exact CCX pair folding after the hold stack. Based on t1pd's v8
//! transport experiment. No symbolic hashes or clean-input assumptions.
//!
//! Defer the first CCX as x ^= v * F(x), F = (f.x + p)(g.x + q) over GF(2).
//! Both rows annihilate v. Each step proves G D = D' G. In the reverse
//! scan the same relation gives D G = G D' for involutions. Measurements
//! only commute on disjoint support, and are never reversed or replaced.
use crate::circuit::{Op, OperationType as K, QubitId, NO_BIT, NO_QUBIT};

const SPAN: usize = 256;

#[derive(Clone, Copy, Debug)]
struct Frame {
    f: u64,
    g: u64,
    v: u64,
    p: bool,
    q: bool,
}

fn bits(mut m: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if m == 0 {
            return None;
        }
        let i = m.trailing_zeros() as usize;
        m &= m - 1;
        Some(i)
    })
}

impl Frame {
    // With F=1 the linear forms f, g have values !p, !q. Return the
    // (constant) value of a row on this subspace, if one exists.
    fn fixed(self, row: u64) -> Option<bool> {
        if row == 0 {
            Some(false)
        } else if row == self.f {
            Some(!self.p)
        } else if row == self.g {
            Some(!self.q)
        } else if row == self.f ^ self.g {
            Some(self.p ^ self.q)
        } else {
            None
        }
    }

    fn cross(&mut self, kind: K, [a, b, t]: [u64; 3], plain: bool) -> bool {
        let data = self.f | self.g;
        match kind {
            K::X if data & t != 0 => {
                if !plain {
                    return false;
                }
                self.p ^= self.f & t != 0;
                self.q ^= self.g & t != 0;
            }
            K::CX if data & t != 0 || self.v & a != 0 => {
                if !plain {
                    return false;
                }
                if self.f & t != 0 {
                    self.f ^= a;
                }
                if self.g & t != 0 {
                    self.g ^= a;
                }
                if self.v & a != 0 {
                    self.v ^= t;
                }
            }
            K::Swap if (data | self.v) & (a | t) != 0 => {
                if !plain {
                    return false;
                }
                for row in [&mut self.f, &mut self.g, &mut self.v] {
                    if (*row & (a | t)).count_ones() == 1 {
                        *row ^= a | t;
                    }
                }
            }
            K::CCX => {
                if data & t != 0 {
                    if self.v & (a | b) != 0 {
                        return false;
                    }
                    // Flipping t changes F by the affine derivative H.
                    // On a=b=1, H must be constant. If zero we commute.
                    // Otherwise H is a, b, or 1+a+b (the rows are
                    // independent), so H*l = ab for l=b, a, a respectively.
                    // Conjugating by t ^= l thus has the same effect on F.
                    let ft = self.f & t != 0;
                    let gt = self.g & t != 0;
                    let h = (if ft { self.g } else { 0 }) ^ (if gt { self.f } else { 0 });
                    if h & !(a | b) != 0 {
                        return false;
                    }
                    let constant = (ft && self.q) ^ (gt && self.p) ^ (ft && gt);
                    if (h.count_ones() == 1) ^ constant {
                        if !plain {
                            return false;
                        }
                        let l = if h == a { b } else { a };
                        if ft {
                            self.f ^= l;
                        }
                        if gt {
                            self.g ^= l;
                        }
                    }
                    return true;
                }
                // F is invariant. The target difference on F=1 picks up
                // va*b + vb*a + va*vb. Transport only a constant difference.
                let va = self.v & a != 0;
                let vb = self.v & b != 0;
                if va || vb {
                    let row = (if va { b } else { 0 }) ^ (if vb { a } else { 0 });
                    let Some(delta) = self.fixed(row) else {
                        return false;
                    };
                    if delta ^ (va && vb) {
                        if !plain {
                            return false;
                        }
                        self.v ^= t;
                    }
                }
            }
            K::Z | K::CZ | K::CCZ => return self.v & (a | b | t) == 0,
            K::Hmr | K::R => return (data | self.v) & t == 0,
            K::X | K::CX | K::Swap | K::Neg | K::BitInvert | K::BitStore0 | K::BitStore1 => {}
            _ => return false,
        }
        true
    }

    // Factor D followed by CCX(a,b;t). In either accepted case the two
    // toggles commute and neither product depends on any output pivot.
    fn fuse(self, [a, b, t]: [u64; 3], wires: &[QubitId]) -> Option<Vec<Op>> {
        let Self { f, g, v, p, q } = self;
        let inside = |m: u64| m & !(a | b) == 0;
        let same = inside(f) && inside(g);
        if !same && (v != t || !(inside(f) || inside(g) || inside(f ^ g))) {
            return None;
        }
        let wire = |m: u64| wires[m.trailing_zeros() as usize];
        let cx = |c, d| Op {
            kind: K::CX,
            q_control1: c,
            q_target: d,
            ..Op::empty()
        };
        let ccx = |u, w, d| Op {
            kind: K::CCX,
            q_control1: wire(u),
            q_control2: wire(w),
            q_target: wire(d),
            ..Op::empty()
        };
        let mut out = Vec::new();
        let mut linear = (if q { f } else { 0 }) ^ (if p { g } else { 0 });
        let correct = |out: &mut Vec<Op>, dest, row| {
            for j in bits(row) {
                out.push(cx(wires[j], dest));
            }
            if p && q {
                out.push(Op {
                    kind: K::X,
                    q_target: dest,
                    ..Op::empty()
                });
            }
        };
        if same {
            // Independent rows spanning {a,b}: fg = ab + (f & g).x.
            for i in bits(v) {
                correct(&mut out, wires[i], linear ^ (f & g));
            }
            let dest = v ^ t;
            if dest != 0 {
                let d = wire(dest);
                for j in bits(dest & (dest - 1)) {
                    out.push(cx(d, wires[j]));
                }
                out.push(ccx(a, b, dest));
                for j in bits(dest & (dest - 1)) {
                    out.push(cx(d, wires[j]));
                }
            }
        } else {
            // Common factor h. For h=f+g use fg=h*f+f, and similarly for ab.
            let (h, k) = if inside(f) {
                (f, g)
            } else if inside(g) {
                (g, f)
            } else {
                linear ^= f;
                (f ^ g, f)
            };
            let l = if h == a {
                b
            } else if h == b {
                a
            } else {
                linear ^= a;
                a
            };
            let mut r = k ^ l;
            let u = h & h.wrapping_neg();
            if r & u != 0 {
                r ^= h;
                linear ^= h;
            } // h*h=h
            correct(&mut out, wire(t), linear);
            if r != 0 {
                // Compute h first: r does not read u. Undo in reverse order.
                let w = r & r.wrapping_neg();
                for j in bits(h ^ u) {
                    out.push(cx(wires[j], wire(u)));
                }
                for j in bits(r ^ w) {
                    out.push(cx(wires[j], wire(w)));
                }
                out.push(ccx(u, w, t));
                for j in bits(r ^ w) {
                    out.push(cx(wires[j], wire(w)));
                }
                for j in bits(h ^ u) {
                    out.push(cx(wires[j], wire(u)));
                }
            }
        }
        Some(out)
    }
}

// Assign a distinct bit to each physical wire in the current window.
// Running out of bits ends the search, never aliases two wires.
struct Window {
    index: Vec<u64>,
    wires: Vec<QubitId>,
}

impl Window {
    fn masks(&mut self, op: &Op) -> Option<[u64; 3]> {
        let mut m = [0; 3];
        for (slot, id) in m
            .iter_mut()
            .zip([op.q_control1, op.q_control2, op.q_target])
        {
            if id == NO_QUBIT {
                continue;
            }
            let idx = &mut self.index[id.0 as usize];
            if *idx == 0 {
                *idx = 1u64.checked_shl(self.wires.len() as u32)?;
                self.wires.push(id);
            }
            *slot = *idx;
        }
        Some(m)
    }

    fn seek<'a>(&mut self, mut ops: impl Iterator<Item = &'a Op>) -> Option<(usize, Vec<Op>)> {
        for id in self.wires.drain(..) {
            self.index[id.0 as usize] = 0;
        }
        let [f, g, v] = self.masks(ops.next()?)?;
        let mut frame = Frame {
            f,
            g,
            v,
            p: false,
            q: false,
        };
        for (offset, op) in ops.take(SPAN).enumerate() {
            let m = self.masks(op)?;
            let plain = op.c_condition == NO_BIT;
            if plain && op.kind == K::CCX {
                if let Some(out) = frame.fuse(m, &self.wires) {
                    return Some((offset + 1, out));
                }
            }
            if !frame.cross(op.kind, m, plain) {
                break;
            }
        }
        None
    }
}

struct Edit {
    lo: usize,
    hi: usize,
    replacement: Vec<Op>,
}

// Shift by the largest cumulative expansion. For each disjoint edit,
// the write ends before the next unread gate. copy_within also handles
// the reverse case where the intervening gap slides right by one.
fn rewrite(ops: &mut Vec<Op>, edits: Vec<Edit>, reverse: bool) {
    let mut slack = 0;
    let mut added: usize = 0;
    for (i, e) in edits.iter().enumerate() {
        added += e.replacement.len();
        slack = slack.max(added.saturating_sub(2 * (i + 1)));
    }
    let old = ops.len();
    ops.reserve_exact(slack);
    ops.resize(old + slack, Op::empty());
    if slack > 0 {
        ops.copy_within(0..old, slack);
    }
    let (mut read, mut write) = (slack, 0);
    for e in edits {
        let n = slack + e.lo - read;
        ops.copy_within(read..read + n, write);
        write += n;
        let mid = slack + e.lo + 1;
        let n = e.hi - e.lo - 1;
        let k = e.replacement.len();
        let (gap, rep) = if reverse {
            (write + k, write)
        } else {
            (write, write + n)
        };
        ops.copy_within(mid..mid + n, gap);
        ops[rep..rep + k].copy_from_slice(&e.replacement);
        write += n + k;
        read = slack + e.hi + 1;
    }
    ops.copy_within(read.., write);
    ops.truncate(write + old + slack - read);
}

fn sweep(ops: &mut Vec<Op>, width: usize, reverse: bool) -> usize {
    let start = std::time::Instant::now();
    let mut window = Window {
        index: vec![0; width],
        wires: Vec::with_capacity(64),
    };
    let mut edits = Vec::new();
    let mut saved = 0;
    // Protect one occurrence of the highest wire even on a stand-alone
    // fragment whose last use could otherwise disappear in a cancellation.
    let high = QubitId(width as u64 - 1);
    let touches = |op: &Op| [op.q_control1, op.q_control2, op.q_target].contains(&high);
    let anchor = ops.iter().position(touches);
    let mut depth = 0;
    let mut i = 0;
    let at = |i| if reverse { ops.len() - 1 - i } else { i };
    while i < ops.len() {
        let pos = at(i);
        let op = &ops[pos];
        match op.kind {
            K::PushCondition => depth += if reverse { -1 } else { 1 },
            K::PopCondition => depth += if reverse { 1 } else { -1 },
            K::CCX if depth == 0 && op.c_condition == NO_BIT => {
                if let Some((d, mut replacement)) = window.seek((i..ops.len()).map(|j| &ops[at(j)]))
                {
                    let end = at(i + d);
                    if (anchor != Some(pos) && anchor != Some(end))
                        || replacement.iter().any(touches)
                    {
                        if reverse {
                            replacement.reverse();
                        }
                        saved += 2 - replacement.iter().filter(|o| o.kind == K::CCX).count();
                        edits.push(Edit {
                            lo: pos.min(end),
                            hi: pos.max(end),
                            replacement,
                        });
                        i += d;
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    let before = ops.len();
    let pairs = edits.len();
    if reverse {
        edits.reverse();
    }
    if pairs != 0 {
        rewrite(ops, edits, reverse);
    }
    eprintln!(
        "AFFINE_FOLD reverse={reverse} pairs={pairs} saved={saved} ops={before}->{} wall={:.2}s",
        ops.len(),
        start.elapsed().as_secs_f64()
    );
    saved
}

pub(super) fn apply(ops: &mut Vec<Op>, width: usize) {
    run(ops, width, |_, _| {});
}

struct Replace(usize, Vec<Op>);

/// Sorted point edits, using at most the largest positive prefix expansion.
fn splice(ops: &mut Vec<Op>, edits: Vec<Replace>) {
    if edits.is_empty() {
        return;
    }
    let (mut extra, mut end) = (0, 0);
    for (i, Replace(_, gates)) in edits.iter().enumerate() {
        end += gates.len();
        extra = extra.max(end.saturating_sub(i + 1));
    }
    let old = ops.len();
    if extra > 0 {
        ops.reserve_exact(extra);
        ops.resize(old + extra, Op::empty());
        ops.copy_within(..old, extra);
    }
    let (mut src, mut dst) = (extra, 0);
    for Replace(pos, gates) in edits {
        let next = pos + extra;
        assert!(src <= next);
        ops.copy_within(src..next, dst);
        dst += next - src;
        ops[dst..dst + gates.len()].copy_from_slice(&gates);
        dst += gates.len();
        src = next + 1;
    }
    ops.copy_within(src.., dst);
    ops.truncate(dst + old + extra - src);
}

#[path = "cone.rs"]
mod cone;
#[path = "products.rs"]
mod products;

#[path = "phase_repair.rs"]
mod phase_repair;

#[path = "quads.rs"]
mod quads;
pub(super) fn phase2(ops: &mut Vec<Op>, width: usize, mut check: impl FnMut(&[Op], usize)) {
    let use_products = std::env::var("BW_PRODUCTS").map_or(true, |v| v != "0");
    if use_products {
        let cut = products::apply(ops);
        check(ops, cut);
    }
    let mut changed = false;
    let mut observe = |s: &[Op], cut: usize| {
        changed |= cut != 0;
        check(s, cut);
    };
    if std::env::var("BW_CONE").map_or(true, |v| v != "0") {
        let cut = cone::apply(ops, width);
        observe(ops, cut);
    }
    if std::env::var("BW_PHASE_REPAIR").map_or(true, |v| v != "0") {
        phase_repair::run(ops, width, &mut observe);
    }
    if std::env::var("BW_QUADS").map_or(true, |v| v != "0") {
        let cut = quads::apply(ops);
        observe(ops, cut);
    }
    // The cut and fold stages can replace opaque products by affine
    // expressions. Rebuild the value model once to expose their uses.
    if changed && use_products && std::env::var("BW_REVISIT_PRODUCTS").map_or(true, |v| v != "0") {
        let cut = products::apply(ops);
        check(ops, cut);
    }
    if std::env::var("BW_WIDE_NCT").map_or(true, |v| v != "0") {
        let cut = quads::wide(ops);
        check(ops, cut);
    }
}

#[path = "witness.rs"]
mod witness;

#[path = "measured_fold.rs"]
mod measured_fold;
pub(super) fn phase3(ops: &mut Vec<Op>, width: usize, mut check: impl FnMut(&[Op], usize)) {
    if std::env::var("BW_WITNESS").map_or(true, |v| v != "0") {
        let cut = witness::apply(ops, width);
        check(ops, cut);
    }
    if std::env::var("BW_AFFINE_CUT").map_or(true, |v| v != "0") {
        let cut = witness::affine_cut(ops, width);
        check(ops, cut);
    }
    if std::env::var("BW_DEEP_CUT").map_or(true, |v| v != "0") {
        let cut = witness::wide_cut(ops, width);
        check(ops, cut);
    }
    if std::env::var("BW_MEASURED_FOLD").map_or(true, |v| v != "0") {
        let cut = measured_fold::apply(ops);
        check(ops, cut);
    }
    if std::env::var("BW_PRODUCT_DIFFERENCE").map_or(true, |v| v != "0") {
        let cut = witness::difference(ops, width);
        check(ops, cut);
    }
    if std::env::var("BW_REOPEN").map_or(true, |v| v != "0") {
        phase_repair::run(ops, width, &mut check);
        let n = products::apply(ops);
        check(ops, n);
        let n = witness::apply(ops, width);
        check(ops, n);
    }
    if std::env::var("BW_BACKWARD").map_or(true, |v| v != "0") {
        let n = witness::backward(ops, width);
        check(ops, n);
    }
    if std::env::var("BW_FUTURE").map_or(true, |v| v != "0") {
        let n = witness::future(ops, width);
        check(ops, n);
    }
    if std::env::var("BW_DIAGRAM").map_or(true, |v| v != "0") {
        let n = witness::diagram(ops, width);
        check(ops, n);
    }
    if std::env::var("BW_AFFINE_SPAN").map_or(true, |v| v != "0") {
        let n = products::span(ops);
        check(ops, n);
    }
    if std::env::var("BW_GUARDED_SPAN").map_or(true, |v| v != "0") {
        let n = witness::guarded(ops, width);
        check(ops, n);
    }
    if std::env::var("BW_RESCAN_SPAN").map_or(true, |v| v != "0") {
        products::rescan(ops, &mut check);
    }
    if std::env::var("BW_PRODUCT_PLANES").map_or(true, |v| v != "0") {
        let n = products::planes(ops);
        check(ops, n);
    }
    if std::env::var("BW_PRODUCT_ALIASES").map_or(true, |v| v != "0") {
        let n = products::aliases(ops);
        check(ops, n);
    }
    // The wider parity passes remove nonlinear reads in long gaps. Sweep
    // the changed stream once in each direction and rebuild the local cuts.
    if std::env::var("BW_FINAL_REVISIT").map_or(true, |v| v != "0") {
        phase_repair::run(ops, width, &mut check);
        for pass in [
            witness::future,
            witness::apply,
            witness::backward,
            witness::affine_cut,
        ] {
            let n = pass(ops, width);
            check(ops, n);
        }
    }
}

pub(super) fn refine(ops: &mut Vec<Op>, width: usize, mut check: impl FnMut(&[Op], usize)) {
    products::intermediate(ops, &mut check);
    let n = witness::reordered(ops, width);
    check(ops, n);
    phase_repair::split(ops, width, check);
}

pub(super) fn nonlinear(ops: &mut Vec<Op>, width: usize, check: impl FnMut(&[Op], usize)) {
    phase_repair::split(ops, width, check);
}

pub(super) fn phase4(ops: &mut Vec<Op>, width: usize, check: impl FnMut(&[Op], usize)) {
    if std::env::var("BW_RESET_FOLD").map_or(true, |v| v != "0") {
        phase_repair::extended(ops, width, check);
    }
}

// Production subset for the standalone reader. The original in-builder
// stack and its opt-out variables remain unchanged.
#[allow(dead_code)]
pub(super) fn fast(ops: &mut Vec<Op>, width: usize, mut check: impl FnMut(&[Op], usize)) {
    if width < 3 {
        return;
    }
    for rev in [false, true] {
        let n = sweep(ops, width, rev);
        check(ops, n);
    }
    let n = cone::apply(ops, width);
    check(ops, n);
    phase_repair::run(ops, width, &mut check);
    for pass in [quads::apply, quads::wide, measured_fold::apply] {
        let n = pass(ops);
        check(ops, n);
    }
}

// Add three measured search stages to the low-memory fast profile.
// Each stage proves its own edits against the current input.
#[allow(dead_code)]
pub(super) fn balanced(ops: &mut Vec<Op>, width: usize, mut check: impl FnMut(&[Op], usize)) {
    fast(ops, width, &mut check);
    let n = products::apply(ops);
    check(ops, n);
    let n = witness::affine_cut(ops, width);
    check(ops, n);
    phase4(ops, width, check);
}

pub(super) fn run(ops: &mut Vec<Op>, width: usize, mut check: impl FnMut(&[Op], usize)) {
    if width < 3 {
        return;
    }
    // Later rounds expose nested pairs. Stop on a full quiet round and
    // bound scan time even for long chains of overlapping windows.
    for _ in 0..8 {
        let first = sweep(ops, width, false);
        check(ops, first);
        let second = sweep(ops, width, true);
        check(ops, second);
        if first + second == 0 {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{analyze_ops, BitId};
    use crate::sim::Simulator;
    use sha3::digest::XofReader;

    pub(super) fn run_frame(d: Frame, x: u64) -> u64 {
        let parity = |row: u64| (row & x).count_ones() % 2 != 0;
        if (parity(d.f) ^ d.p) && (parity(d.g) ^ d.q) {
            x ^ d.v
        } else {
            x
        }
    }

    fn run_gate(x: u64, k: K, [a, b, t]: [u64; 3]) -> u64 {
        match k {
            K::X => x ^ t,
            K::CX => {
                if x & a != 0 {
                    x ^ t
                } else {
                    x
                }
            }
            K::CCX => {
                if x & a != 0 && x & b != 0 {
                    x ^ t
                } else {
                    x
                }
            }
            K::Swap => {
                if (x & a != 0) != (x & t != 0) {
                    x ^ a ^ t
                } else {
                    x
                }
            }
            _ => panic!("unexpected gate"),
        }
    }

    #[test]
    fn exhaustive_four_wire_transport_and_synthesis() {
        let wires = [QubitId(0), QubitId(1), QubitId(2), QubitId(3)];
        let mut fused = 0;
        let mut crossings = 0;
        for f in 1u64..16 {
            for g in 1u64..16 {
                if f == g {
                    continue;
                }
                for v in 1u64..16 {
                    if (f & v).count_ones() % 2 != 0 || (g & v).count_ones() % 2 != 0 {
                        continue;
                    }
                    for pq in 0..4 {
                        let d = Frame {
                            f,
                            g,
                            v,
                            p: pq & 1 != 0,
                            q: pq & 2 != 0,
                        };
                        for a in [1, 2, 4, 8] {
                            for b in [1, 2, 4, 8] {
                                for t in [1, 2, 4, 8] {
                                    if a == b || a == t || b == t {
                                        continue;
                                    }
                                    let m = [a, b, t];
                                    for k in [K::X, K::CX, K::Swap, K::CCX] {
                                        for plain in [false, true] {
                                            let mut next = d;
                                            if !next.cross(k, m, plain) {
                                                continue;
                                            }
                                            crossings += 1;
                                            for x in 0..16 {
                                                assert_eq!(
                                                    run_gate(run_frame(d, x), k, m),
                                                    run_frame(next, run_gate(x, k, m))
                                                );
                                                if !plain {
                                                    assert_eq!(run_frame(d, x), run_frame(next, x));
                                                }
                                            }
                                        }
                                    }
                                    if let Some(out) = d.fuse(m, &wires) {
                                        fused += 1;
                                        assert!(
                                            out.iter().filter(|o| o.kind == K::CCX).count() <= 1
                                        );
                                        for op in &out {
                                            op.try_validate().unwrap();
                                        }
                                        let bit =
                                            |q: QubitId| if q == NO_QUBIT { 0 } else { 1 << q.0 };
                                        for x in 0..16 {
                                            let y = out.iter().fold(x, |s, o| {
                                                run_gate(
                                                    s,
                                                    o.kind,
                                                    [
                                                        bit(o.q_control1),
                                                        bit(o.q_control2),
                                                        bit(o.q_target),
                                                    ],
                                                )
                                            });
                                            assert_eq!(
                                                y,
                                                run_gate(run_frame(d, x), K::CCX, m),
                                                "{d:?} {m:?} {x} {out:?}"
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        eprintln!("four_wire accepted_crossings={crossings} accepted_fusions={fused}");
        assert!(crossings > 0 && fused > 0);
    }

    struct Tape(u64);
    impl XofReader for Tape {
        fn read(&mut self, buf: &mut [u8]) {
            buf.copy_from_slice(&self.0.to_le_bytes());
        }
    }
    pub(super) fn check(input: &[Op], out: &[Op]) {
        assert_eq!(analyze_ops(input.iter()), analyze_ops(out.iter()));
        for o in out {
            o.try_validate().unwrap();
        }
        for tape in [0, u64::MAX, 0x3456789abcdef012] {
            for flag in [0, u64::MAX] {
                let eval = |ops: &[Op]| {
                    let mut rng = Tape(tape);
                    let mut s = Simulator::new(6, 2, &mut rng);
                    s.bits[1] = flag;
                    for q in 0..6 {
                        for l in 0..64 {
                            s.qubits[q] |= ((l >> q) & 1u64) << l;
                        }
                    }
                    s.apply_iter(ops.iter());
                    (s.qubits, s.bits, s.phase)
                };
                assert_eq!(eval(input), eval(out));
            }
        }
    }
    fn cc(a: u64, b: u64, t: u64) -> Op {
        Op {
            kind: K::CCX,
            q_control1: QubitId(a),
            q_control2: QubitId(b),
            q_target: QubitId(t),
            ..Op::empty()
        }
    }
    fn cx(a: u64, t: u64) -> Op {
        Op {
            kind: K::CX,
            q_control1: QubitId(a),
            q_target: QubitId(t),
            ..Op::empty()
        }
    }
    fn hmr(t: u64) -> Op {
        Op {
            kind: K::Hmr,
            q_target: QubitId(t),
            c_target: BitId(0),
            ..Op::empty()
        }
    }

    #[test]
    fn paired_gadgets_both_directions_and_hmr() {
        let phase = Op {
            kind: K::CZ,
            c_condition: BitId(0),
            ..cx(0, 1)
        };
        // Nonlinear crossing: adding ab to c before c*a toggles d by ab too.
        let input = vec![
            cc(0, 1, 2),
            cc(2, 0, 3),
            hmr(5),
            phase,
            cc(0, 1, 3),
            cc(1, 2, 3),
            cx(4, 2),
            cc(0, 1, 3),
            cc(0, 1, 4),
            cc(1, 0, 4),
        ];
        for reverse in [false, true] {
            let mut base = input.clone();
            if reverse {
                base.reverse();
            }
            let mut out = base.clone();
            assert_eq!(sweep(&mut out, 6, reverse), 4);
            check(&base, &out);
        }
        let mut out = input.clone();
        apply(&mut out, 6);
        check(&input, &out);
    }

    // Exercise the five-wire NCT / Hmr / Hmr+feedforward alphabet used by
    // t13m and t13n. Search a real window with arbitrary dirty inputs.
    #[test]
    fn five_wire_mixed_windows() {
        let mut alphabet = Vec::new();
        let mut ends = Vec::new();
        for t in 0..5 {
            alphabet.push(vec![Op {
                kind: K::X,
                q_target: QubitId(t),
                ..Op::empty()
            }]);
            alphabet.push(vec![hmr(t)]);
            for a in 0..5 {
                if a == t {
                    continue;
                }
                alphabet.push(vec![cx(a, t)]);
                for b in a + 1..5 {
                    if b == t {
                        continue;
                    }
                    ends.push(cc(a, b, t));
                    alphabet.push(vec![cc(a, b, t)]);
                    alphabet.push(vec![
                        hmr(t),
                        Op {
                            kind: K::CZ,
                            c_condition: BitId(0),
                            ..cx(a, b)
                        },
                    ]);
                }
            }
        }
        assert_eq!((alphabet.len(), ends.len()), (90, 30));
        struct Outcomes(u8);
        impl XofReader for Outcomes {
            fn read(&mut self, buf: &mut [u8]) {
                buf.fill(if self.0 & 1 == 0 { 0 } else { 255 });
                self.0 >>= 1;
            }
        }
        let eval = |ops: &[Op], m| {
            let mut rng = Outcomes(m);
            let mut s = Simulator::new(5, 1, &mut rng);
            s.qubits
                .copy_from_slice(&[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000]);
            s.apply_iter(ops.iter());
            (s.qubits, s.bits, s.phase)
        };
        let mut w = Window {
            index: vec![0; 5],
            wires: vec![],
        };
        let mut accepted = 0;
        let mut with_hmr = 0;
        let mut base = vec![cc(0, 1, 4)];
        for a in &alphabet {
            for b in &alphabet {
                base.truncate(1);
                base.extend(a);
                base.extend(b);
                let measurements = base.iter().filter(|o| o.kind == K::Hmr).count();
                for &end in &ends {
                    base.push(end);
                    if let Some((hi, replacement)) = w.seek(base.iter()) {
                        // Count only pairs spanning the entire two-symbol gap.
                        if hi + 1 == base.len() {
                            let mut out = base.clone();
                            rewrite(
                                &mut out,
                                vec![Edit {
                                    lo: 0,
                                    hi,
                                    replacement,
                                }],
                                false,
                            );
                            for m in 0..(1 << measurements) {
                                assert_eq!(eval(&base, m), eval(&out, m), "{base:?} {out:?} {m}");
                            }
                            accepted += 1;
                            with_hmr += usize::from(measurements > 0);
                        }
                    }
                    base.pop();
                }
            }
        }
        eprintln!("five_wire windows=243000 accepted={accepted} with_hmr={with_hmr}");
        assert!(with_hmr > 0);
    }

    #[test]
    fn distant_affine_pair() {
        let mut base = vec![cx(0, 100), cc(2, 3, 4)];
        for i in 0..370 {
            base.push(cx(7 + i % 90, 6));
        }
        base.push(cc(2, 3, 4));
        for rev in [false, true] {
            let mut out = base.clone();
            assert_eq!(phase_repair::sweep(&mut out, 101, rev), 2);
            assert_eq!(
                out,
                base.iter()
                    .copied()
                    .filter(|o| o.kind != K::CCX)
                    .collect::<Vec<_>>()
            );
        }
    }
    #[test]
    fn repair_sandwich_with_reused_outcome() {
        let n = cc(0, 1, 2);
        let phase = Op {
            kind: K::CZ,
            c_condition: BitId(0),
            ..cx(2, 0)
        };
        let base = vec![hmr(5), n, hmr(3), phase, hmr(4), n];
        for reverse in [false, true] {
            let mut out = base.clone();
            assert_eq!(phase_repair::sweep(&mut out, 6, reverse), 2);
            assert_eq!(out[2], phase);
            assert_eq!(out[3].kind, K::CZ);
            assert_eq!(out[3].c_condition, BitId(0));
            check(&base, &out);
            let mut bad = base.clone();
            bad[3].q_target = QubitId(5);
            assert_eq!(phase_repair::sweep(&mut bad, 6, reverse), 0);
        }
    }

    #[test]
    fn nested_replay_matches_full_rescan() {
        let mut input = vec![cx(0, 5)];
        for _ in 0..3 {
            let left = [cc(0, 1, 2), cc(2, 3, 4), cc(4, 1, 3), cc(3, 0, 1)];
            input.extend(left);
            input.extend(left.into_iter().rev());
            input.extend(std::iter::repeat_n(cx(0, 5), 9000));
        }
        let mut full = input.clone();
        let mut incremental = input.clone();
        for _ in 0..256 {
            if phase_repair::sweep(&mut full, 6, false) + phase_repair::sweep(&mut full, 6, true)
                == 0
            {
                break;
            }
        }
        phase_repair::run(&mut incremental, 6, |s, _| check(&input, s));
        assert_eq!(incremental, full);
        assert!(incremental.iter().all(|o| o.kind != K::CCX));
    }

    #[test]
    fn reject_observed_differences_and_cross_scope_edits() {
        let gate = cc(0, 1, 2);
        let push = Op {
            kind: K::PushCondition,
            c_condition: BitId(1),
            ..Op::empty()
        };
        let pop = Op {
            kind: K::PopCondition,
            ..Op::empty()
        };
        let z = Op {
            kind: K::Z,
            q_target: QubitId(2),
            ..Op::empty()
        };
        let cond = Op {
            c_condition: BitId(1),
            ..cx(3, 1)
        };
        for mut base in [
            vec![gate, hmr(2), gate],
            vec![gate, hmr(1), gate],
            vec![gate, z, gate],
            vec![gate, cond, gate],
            vec![push, gate, gate, pop],
            vec![gate, push, pop, gate],
            vec![gate, cc(2, 3, 4), gate],
        ] {
            base.push(hmr(5));
            let mut out = base.clone();
            apply(&mut out, 6);
            assert_eq!(base, out);
        }
        let mut high = vec![gate, gate];
        apply(&mut high, 3);
        assert_eq!(high, [gate, gate]);
    }
}

#[cfg(test)]
#[path = "affine_fold_replay.rs"]
mod replay;
