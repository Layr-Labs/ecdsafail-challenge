//! Re-anchoring of the stream-bound edit tables (g1_equiv.txt, e1_rare.txt).
//!
//! The tables bind to the base stream with a hash of the whole stream. A local change of the circuit changes that
//! hash, but most of the stream stays the same, possibly at a shifted position. This module finds the runs of the base
//! stream that the new stream holds without a change (from the block hashes in base_blocks.txt), keeps the table rows
//! that are fully inside such a run, and drops the other rows.
//! A kept row is still exact only if the changed region gives the same state at its end. The draws check this.
//!
//! This file is not compiled (memory/phase-toffoli.md). To use it, declare `mod peak;` in mod.rs with a peak/mod.rs
//! that holds `pub(super) mod anchor;`, make `source_edits::mk` `pub(super)`, and call [`segments`] and [`run`] in
//! place of `source_edits::run` for g1_equiv.txt and e1_rare.txt. base_blocks.txt holds the blocks of the base stream.
use crate::circuit::{Op, OperationType as K};
use sha3::{Digest, Sha3_256};

/// The block size of the hashes, in ops.
const BLOCK: usize = 1 << 16;
/// The count of ops in the fingerprint at the start of a block.
const FP_OPS: usize = 16;
/// The search radius for a block that moved, in ops.
const RADIUS: usize = 1 << 21;

fn rec(o: &Op) -> [u64; 7] {
    [o.kind as u64, o.q_control2.0, o.q_control1.0, o.q_target.0, o.c_target.0, o.c_condition.0, o.r_target.0]
}

fn block_hash(ops: &[Op]) -> String {
    let mut hash = Sha3_256::new();
    for o in ops {
        for x in rec(o) {
            hash.update(x.to_le_bytes());
        }
    }
    format!("{:x}", hash.finalize())[..12].to_string()
}

fn op_mix(o: &Op) -> u64 {
    rec(o).iter().fold(0xcbf2_9ce4_8422_2325u64, |h, x| (h ^ x).wrapping_mul(0x0000_0100_0000_01b3).rotate_left(29))
}

fn fingerprint(mix: &[u64]) -> u64 {
    mix.iter().fold(0x9e37_79b9_7f4a_7c15u64, |h, x| (h ^ x).wrapping_mul(0xff51_afd7_ed55_8ccd).rotate_left(31))
}

/// The length of the stream without its 96-op X nonce tail.
fn body_len(v: &[Op]) -> usize {
    let body = v.len() - 96;
    assert!(v[body..].iter().all(|o| o.kind == K::X), "nonce tail");
    body
}

/// Prints the data of the blocks [from, to) of a stream (each block hash and the low 32 bits of its start
/// fingerprint), in the format of base_blocks.txt, as diagnostic lines that the bench profile keeps. Use it to make
/// base_blocks.txt again for a new base stream.
#[allow(dead_code)]
pub(crate) fn print_blocks(v: &[Op], from: usize, to: usize) {
    let body = body_len(v);
    let mix: Vec<u64> = v[..body].iter().map(op_mix).collect();
    let rows: Vec<String> = (from..to.min(body.div_ceil(BLOCK)))
        .map(|k| {
            let (lo, hi) = (k * BLOCK, ((k + 1) * BLOCK).min(body));
            format!("{}:{:08x}", block_hash(&v[lo..hi]), fingerprint(&mix[lo..(lo + FP_OPS).min(hi)]) as u32)
        })
        .collect();
    eprintln!("HEO_PHASE anchor_len body={body}");
    for (j, part) in rows.chunks(62).enumerate() {
        eprintln!("HEO_PHASE anchor_{j} h={}", part.join(","));
    }
}

/// A run of the base stream that the new stream holds without a change: base ops [lo, hi) are new ops
/// [lo + d, hi + d).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Seg {
    lo: usize,
    hi: usize,
    d: isize,
}

fn shift(x: usize, d: isize) -> usize {
    x.checked_add_signed(d).expect("segment shift")
}

/// Finds the unchanged runs of the base stream in the stream `v`. `data` has the format of base_blocks.txt.
pub(crate) fn segments(v: &[Op], data: &str) -> Vec<Seg> {
    let mut lines = data.lines();
    let base_body: usize = lines.next().unwrap().parse().unwrap();
    let blocks: Vec<(&str, u64, u64)> = lines
        .flat_map(|l| l.split(','))
        .filter(|b| !b.is_empty())
        .map(|b| {
            let (h, f) = b.split_once(':').expect("block row");
            (h, u64::from_str_radix(f, 16).unwrap(), if f.len() >= 16 { u64::MAX } else { (1u64 << (4 * f.len())) - 1 })
        })
        .collect();
    assert_eq!(blocks.len(), base_body.div_ceil(BLOCK), "block count");
    let body = body_len(v);
    let mix: Vec<u64> = v[..body].iter().map(op_mix).collect();
    let end_d = body as isize - base_body as isize;
    let mut segs: Vec<Seg> = Vec::new();
    let mut d = 0isize;
    for (k, &(h, f, mask)) in blocks.iter().enumerate() {
        let (lo, hi) = (k * BLOCK, ((k + 1) * BLOCK).min(base_body));
        let n = hi - lo;
        let fits = |p: isize| p >= 0 && p as usize + n <= body;
        let hit = |p: isize| fits(p) && block_hash(&v[p as usize..p as usize + n]) == h;
        let fp = |p: isize| fits(p) && fingerprint(&mix[p as usize..p as usize + FP_OPS.min(n)]) & mask == f;
        let start = lo as isize;
        let mut found = [d, end_d].into_iter().find(|&dd| hit(start + dd));
        if found.is_none() {
            found = (1..=RADIUS as isize)
                .flat_map(|r| [d - r, d + r])
                .chain([d])
                .find(|&dd| fp(start + dd) && hit(start + dd));
        }
        if let Some(dd) = found {
            d = dd;
            match segs.last_mut() {
                Some(s) if s.hi == lo && s.d == d => s.hi = hi,
                _ => segs.push(Seg { lo, hi, d }),
            }
        }
    }
    let kept: usize = segs.iter().map(|s| s.hi - s.lo).sum();
    eprintln!("HEO_PHASE anchor_match segments={} kept_ops={kept} base_body={base_body} body={body}", segs.len());
    let list: Vec<String> = segs.iter().map(|s| format!("{}-{}:{}", s.lo / BLOCK, s.hi.div_ceil(BLOCK), s.d)).collect();
    eprintln!("HEO_PHASE anchor_segs {}", list.join(","));
    segs
}

fn nums(l: &str) -> Vec<u64> {
    l.split_whitespace().map(|s| s.parse().unwrap()).collect()
}

fn is_tof(kind: u64) -> bool {
    kind == K::CCX as u64 || kind == K::CCZ as u64
}

/// One row of a context table: base index, the n expected ops and the z new ops (7 fields each).
struct Row {
    i: usize,
    n: usize,
    a: Vec<u64>,
    keep: Option<usize>,
}

impl Row {
    fn z(&self) -> usize {
        (self.a.len() - 3) / 7 - self.n
    }
    fn delta(&self) -> isize {
        self.z() as isize - self.n as isize
    }
}

/// Applies a context table (source_edits format) to `v`. Its header hash is replaced by `segs`: a row is kept only
/// when its expected ops are fully inside one segment, and each kept row still checks its expected ops.
/// Returns the edited stream and the segments of the edited stream, relative to the base stream with the full table.
pub(crate) fn run(v: Vec<Op>, table: &str, name: &str, segs: &[Seg]) -> (Vec<Op>, Vec<Seg>) {
    let mut lines = table.lines();
    lines.next().unwrap();
    let mut rows: Vec<Row> = lines
        .map(|l| {
            let a = nums(l);
            let (i, n) = (a[0] as usize, a[1] as usize);
            assert_eq!(a.len(), 3 + 7 * (n + a[2] as usize), "table row");
            Row { i, n, a, keep: None }
        })
        .collect();
    let inside = |r: &Row| segs.iter().find(|s| s.lo <= r.i && r.i + r.n <= s.hi);
    let (mut lost, mut dropped) = (0isize, 0usize);
    for r in rows.iter_mut() {
        match inside(r) {
            Some(s) => {
                let j = shift(r.i, s.d);
                for q in 0..r.n {
                    assert_eq!(rec(&v[j + q])[..], r.a[3 + 7 * q..3 + 7 * q + 7], "anchored row context");
                }
                r.keep = Some(j);
            }
            None => {
                dropped += 1;
                let tof = |f: &[u64]| f.chunks(7).filter(|c| is_tof(c[0])).count() as isize;
                lost += tof(&r.a[3..3 + 7 * r.n]) - tof(&r.a[3 + 7 * r.n..]);
            }
        }
    }
    eprintln!("HEO_PHASE anchor_{name} rows={} dropped={dropped} lost_toffoli={lost}", rows.len());
    // The new stream with the kept rows.
    let body = body_len(&v);
    let mut out = Vec::with_capacity(v.len() + 4096);
    let mut at = 0;
    for r in rows.iter().filter(|r| r.keep.is_some()) {
        let j = r.keep.unwrap();
        assert!(j >= at && j + r.n <= body, "kept rows are in order");
        out.extend_from_slice(&v[at..j]);
        out.extend(r.a[3 + 7 * r.n..].chunks(7).map(super::super::source_edits::mk));
        at = j + r.n;
    }
    out.extend_from_slice(&v[at..]);
    // The segments of the output: each segment loses the rows that cross its ends, and both of its ends move by the
    // length change of the rows before them (all rows in the base stream, the kept rows in the new stream).
    let cum = |x: usize, new: bool| -> isize {
        rows.iter()
            .filter(|r| if new { r.keep.is_some_and(|j| j + r.n <= x) } else { r.i + r.n <= x })
            .map(Row::delta)
            .sum()
    };
    let mut out_segs = Vec::new();
    for s in segs {
        let mut lo = s.lo;
        let mut hi = s.hi;
        for r in &rows {
            if r.i < lo && lo < r.i + r.n {
                lo = r.i + r.n;
            }
            if r.i < hi && hi < r.i + r.n {
                hi = r.i;
            }
        }
        if lo >= hi {
            continue;
        }
        let olo = shift(lo, cum(lo, false));
        let ohi = shift(hi, cum(hi, false));
        let nlo = shift(lo, s.d);
        let nlo = shift(nlo, cum(nlo, true));
        out_segs.push(Seg { lo: olo, hi: ohi, d: nlo as isize - olo as isize });
    }
    (out, out_segs)
}
