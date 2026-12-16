//! Build-time pass pipeline (build-638).  `build()` = the 638 builder unchanged (`build_slots::<R8>`), then exact
//! Toffoli-reducing passes chunk by chunk on the 8-byte rows, then a streaming conversion to the 56-byte `Op` list.
//!
//! Everything under `passes/` is copied byte for byte from the public compile passes (rotate / group / post, files
//! optimize.rs peephole.rs values.rs ladder.rs clean.rs group.rs rotate.rs post.rs); this file is the only glue:
//! chunk cuts, condition-scope padding, step loop, conversion.
//!
//! Change the recipe here (RECIPE, NONCE) and nowhere else.
use super::{nonce_row, op_to_row, row_to_op, Row, Slot, TAIL};
use crate::circuit::Op;

#[allow(dead_code, unused)] #[path = "passes/optimize.rs"] mod base;
#[allow(dead_code, unused)] #[path = "passes/values.rs"] mod values;
#[allow(dead_code, unused)] #[path = "passes/ladder.rs"] pub(crate) mod ladder;
#[allow(dead_code, unused)] #[path = "passes/post.rs"] mod post;
#[allow(dead_code, unused)] #[path = "passes/cleanup.rs"] mod cleanup;
#[allow(dead_code, unused)] #[path = "passes/pass.rs"] mod pass;
#[allow(dead_code, unused)] #[path = "passes/affine.rs"] mod affine;
#[allow(dead_code, unused)] #[path = "passes/abstriicher.rs"] mod abst;
#[allow(dead_code, unused)] #[path = "passes/schnaell.rs"] mod schn;
#[allow(dead_code, unused)] #[path = "passes/swaprelabel.rs"] mod swp;

/// Fiat-Shamir nonce of the FINAL circuit: the op list ends with 96 X gates, pair j on qubit (NONCE >> j) & 1.
/// (mod.rs keeps its own NONCE = 1 for the unmodified builder; the gates it appends are dropped and re-made from this.)
pub const NONCE: u64 = 6047937;

/// One step of the per-chunk pipeline.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Step {
    /// rotate, group, post (rpg of the ladder-port driver, padded with AUTOBAL rules), one run each
    Rgp,
    /// nasqret's record passes (passes/cleanup.rs, pass.rs, affine.rs): AND-uncompute -> X-measurement + conditioned phase fix, affine Toffoli sharing
    Ncomp,
    /// exact record-stream pass abstriicher, version 2 (passes/abstriicher.rs): cancellations and sandwiches, never creates Swap or CCZ
    Abst,
    /// schnaellstriicher's single-sweep record pass (passes/schnaell.rs), mode 5: cancellations and sandwiches, never creates Swap (kind 10) or CCZ (kind 14); fresh engine per chunk
    Schn,
    /// swap relabelling (passes/swaprelabel.rs): CX(x,y) CX(y,x) CX(x,y) deleted by lane relabelling, fix-up swaps before each scope pop (identity at the chunk end)
    Swp,
}
/// The recipe applied to every chunk, in order.
pub const RECIPE: &[Step] = &[Step::Rgp, Step::Ncomp, Step::Schn, Step::Swp];

/// chunk cut window (records): see `cuts`
pub const CUT_LO: usize = 20_000_000;
pub const CUT_HI: usize = 25_000_000;
/// lane count wired to `cuts::TARGET_WIDTH`, reserved classical bits for padding
const WIDTH: usize = super::cuts::TARGET_WIDTH;
const BLK: usize = 8192;
const PADBIT: u16 = 65533;
const N: u16 = u16::MAX;

/// 8-byte slot that normalises exactly like the real `Op` slot (row -> Op -> row), so the builder's peephole and
/// copy schedule see the same rows in both forms.
#[derive(Clone, Copy)]
pub struct R8(pub Row);
impl Slot for R8 {
    fn empty() -> Self { R8([0; 4]) }
    fn is_empty(&self) -> bool { self.0[0] == 0 }
    fn from_row(r: Row) -> Self { R8(op_to_row(&row_to_op(r))) }
    fn to_row(&self) -> Row { assert!(self.0[0] != 0, "empty slot read"); self.0 }
}

/// Chunk boundaries of the body (record indices, first 0, last body.len()).  Candidates are positions p where record
/// p-1 is a measurement (kind 12), or record p-1 is a pop (kind 16) and the condition depth is 0.  From the previous cut c
/// take the candidate in [c+LO, c+HI] with the smallest depth (earliest on ties); no candidate: plain cut at c+(LO+HI)/2.
pub fn cuts(body: &[R8]) -> Vec<usize> {
    cuts_by_row(body.len(), |i| body[i].0)
}

/// Safe chunk-boundary finder for plain `&[Row]` slices (identical logic to `cuts`).
pub fn cuts_rows(body: &[Row]) -> Vec<usize> {
    cuts_by_row(body.len(), |i| body[i])
}

fn cuts_by_row(nb: usize, row_at: impl Fn(usize) -> Row) -> Vec<usize> {
    let (mut depth, mut prev12, mut prev16) = (0i64, false, false);
    let mut cand: Vec<(usize, i64)> = Vec::new();
    for i in 0..nb {
        let r = row_at(i);
        if prev12 || (prev16 && depth == 0) { cand.push((i, depth)); }
        assert!(r[1] != 65533 && r[1] != 65534 && r[2] != 65533 && r[2] != 65534 && r[3] != 65533 && r[3] != 65534, "reserved bit in stream");
        if r[0] == 15 { depth += 1 } else if r[0] == 16 { depth -= 1 }
        prev12 = r[0] == 12; prev16 = r[0] == 16;
    }
    let mut cuts = vec![0usize];
    let mut c = 0usize;
    loop {
        if nb - c <= CUT_HI { break; }
        let mut best: Option<(i64, usize)> = None;
        for &(p, d) in &cand { if p >= c + CUT_LO && p <= c + CUT_HI && best.map_or(true, |b| d < b.0) { best = Some((d, p)); } }
        let p = match best { Some((_, p)) => p, None => c + (CUT_LO + CUT_HI) / 2 };
        cuts.push(p); c = p;
    }
    cuts.push(nb);
    cuts
}

/// pad open condition scopes (lead pushes on PADBIT, trailing pops); returns (padded rows, lead, trail)
fn pad(rows: Vec<Row>) -> (Vec<Row>, usize, usize) {
    let (mut d, mut mn) = (0i64, 0i64);
    for r in &rows { if r[0] == 15 { d += 1 } else if r[0] == 16 { d -= 1; mn = mn.min(d); } }
    let lead = (-mn) as usize; let end = (d + lead as i64) as usize;
    if lead > 0 { assert!(rows.iter().all(|r| !r[1..].contains(&PADBIT)), "padding bit occurs in chunk"); }
    let mut v: Vec<Row> = Vec::with_capacity(lead + rows.len() + end);
    v.extend(std::iter::repeat([15u16, PADBIT, N, N]).take(lead)); v.extend(rows);
    v.extend(std::iter::repeat([16u16, N, N, N]).take(end));
    (v, lead, end)
}
fn unpad(mut v: Vec<Row>, lead: usize, end: usize) -> Vec<Row> {
    for i in 0..lead { assert!(v[i] == [15, PADBIT, N, N]); }
    for i in 0..end { assert!(v[v.len() - 1 - i] == [16, N, N, N]); }
    v.truncate(v.len() - end); v.drain(..lead); v.shrink_to_fit(); v
}

fn rgp(rows: Vec<Row>, width: usize) -> Vec<Row> {
    if OPS_SKIP_RGP.load(std::sync::atomic::Ordering::Relaxed) {
        return rows;
    }
    let (mut rows, lead, end) = pad(rows);
    if ENABLE_LADDER.load(std::sync::atomic::Ordering::Relaxed) {
        let mut c = ladder::Ladder::new(width, BLK);
        let mut o = Vec::with_capacity(rows.len());
        for r in rows.drain(..) { c.push(r, &mut |r| o.push(r)); }
        c.finish(&mut |r| o.push(r));
        rows = o;
    }
    { let mut c = ladder::rotate::Rotation::new(width, BLK); let mut o = Vec::with_capacity(rows.len());
      for r in rows.drain(..) { c.push(r, &mut |r| o.push(r)); } c.finish(&mut |r| o.push(r)); rows = o; }
    { let mut c = ladder::group::Group::new(width, BLK); let mut o = Vec::with_capacity(rows.len());
      for r in rows.drain(..) { c.push(r, &mut |r| o.push(r)); } c.finish(&mut |r| o.push(r)); rows = o; }
    { let mut c = post::Post::new(); let mut o = Vec::with_capacity(rows.len());
      for r in rows.drain(..) { c.push(r, &mut |r| o.push(r)); } c.finish(&mut |r| o.push(r)); rows = o; }
    unpad(rows, lead, end)
}

/// classical bit used as scratch by the tracker's measurement triple (HMR, CZ on it, clear); the stream never uses it (`cuts` asserts 65533 / 65534 absent)
pub const NSCRATCH: u16 = 65534;
/// nasqret's Pass (2 optimize rounds + AND-uncompute tracker) and Affine over one chunk.  Chunk-start state: every lane is an UNKNOWN value
/// (declared through the tracker's own register rule), so no zero lane and no present product is assumed; only what the chunk itself proves is used.
fn ncomp(rows: Vec<Row>, width: usize) -> Vec<Row> {
    let (rows, lead, end) = pad(rows);
    let mut pass = pass::Pass::new(width, NSCRATCH, 2);
    for q in 0..width as u16 { pass.cleanup.push([2, 0, q, N], &mut |_| {}); }
    let mut affine = affine::Affine::new();
    let mut out: Vec<Row> = Vec::with_capacity(rows.len() + rows.len() / 64);
    for blk in rows.chunks(base::CHUNK) { pass.chunk(blk.to_vec(), |r| affine.push(r, |g| out.push(g))); }
    pass.finish();
    affine.flush(|g| out.push(g));
    unpad(out, lead, end)
}

/// schnaellstriicher's engine in place over one chunk: the engine never emits more rows than it has read.
/// Uses `mode = 15` (cancel + strict win-win sandwich + uncond-Swap + no-CCZ, `kk = 6`) so the immediately
/// following `Step::Swp` eliminates non-adjacent 3-CX swaps via relabelling with 0 surviving `Swap`s.
fn schn_step(mut rows: Vec<Row>) -> Vec<Row> {
    let allow_sw = ENABLE_UNCOND_SWAP.load(std::sync::atomic::Ordering::Relaxed);
    let mode = if allow_sw { 15u32 } else { 5u32 };
    let mut e = schn::Eng::new(1 << 22, mode, 6); let (mut w, mut bad) = (0usize, 0u64);
    for i in 0..rows.len() { let r = rows[i]; e.push(r, &mut |x: &Row, _| { assert!(w <= i, "in-place sweep overtook the reader"); if x[0] == 14 || (x[0] == 10 && (!allow_sw || x[3] != N)) { bad += 1; } rows[w] = *x; w += 1; }); }
    e.finish(&mut |x: &Row, _| { if x[0] == 14 || (x[0] == 10 && (!allow_sw || x[3] != N)) { bad += 1; } rows[w] = *x; w += 1; });
    assert!(bad == 0, "Swap / CCZ record produced");
    rows.truncate(w); rows
}

/// one chunk through the recipe at an explicit width cap
pub fn run_chunk_width(mut rows: Vec<Row>, recipe: &[Step], width: usize) -> Vec<Row> {
    for s in recipe { rows = match *s { Step::Rgp => rgp(rows, width), Step::Ncomp => ncomp(rows, width), Step::Abst => abst::abst(rows), Step::Schn => schn_step(rows), Step::Swp => swp::swp(rows) }; }
    rows.shrink_to_fit();
    rows
}

/// one chunk through the recipe
pub fn run_chunk(rows: Vec<Row>, recipe: &[Step]) -> Vec<Row> {
    run_chunk_width(rows, recipe, WIDTH)
}

/// builder (unchanged) -> body rows (the 96 nonce rows dropped) -> cuts -> chunks (input freed as split) -> passes on
/// `threads` workers; output chunks in fixed order, independent of the thread count.
pub fn pipeline_rows(recipe: &[Step], threads: usize, log: bool) -> Vec<Vec<Row>> {
    let t0 = std::time::Instant::now();
    let mut body: Vec<R8> = super::patch::prepped_body();
    if log { eprintln!("[{:?}] builder done: {} body rows", t0.elapsed(), body.len()); }
    let cut = cuts(&body);
    if log { eprintln!("[{:?}] {} chunks", t0.elapsed(), cut.len() - 1); }
    let nc = cut.len() - 1;
    let mut ins: Vec<std::sync::Mutex<Option<Vec<R8>>>> = Vec::with_capacity(nc);
    for _ in 0..nc { ins.push(std::sync::Mutex::new(None)); }
    for k in (1..nc).rev() { let c = body.split_off(cut[k]); body.shrink_to_fit(); *ins[k].lock().unwrap() = Some(c); }
    *ins[0].lock().unwrap() = Some(body);
    let outs: Vec<std::sync::Mutex<Option<Vec<Row>>>> = (0..nc).map(|_| std::sync::Mutex::new(None)).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || loop {
        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        if i >= nc { break; }
        let inp = ins[i].lock().unwrap().take().unwrap();
        let rows: Vec<Row> = inp.into_iter().map(|r| r.0).collect();
        let o = if crate::point_add::cuts::big4_replace_active() {
            let chunk_w = rows
                .iter()
                .filter_map(|&r| crate::point_add::cuts::row_max_qubit(r))
                .max()
                .map(|q| (q as usize + 1).min(WIDTH))
                .unwrap_or(WIDTH);
            run_chunk_width(rows, recipe, chunk_w)
        } else {
            run_chunk(rows, recipe)
        };
        *outs[i].lock().unwrap() = Some(o);
    };
    std::thread::scope(|sc| {
        // helpers: if the sandbox refuses a thread we simply stop spawning; the calling thread runs the same loop itself
        for _ in 1..threads.max(1).min(nc) {
            if std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, &work).is_err() { break; }
        }
        work();
    });
    if log { eprintln!("[{:?}] passes done", t0.elapsed()); }
    outs.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect()
}

/// the nonce rows of the final circuit
pub fn tail_rows() -> Vec<Row> { (0..TAIL).map(|i| nonce_row(i, NONCE)).collect() }

/// Row -> Op conversion of one chunk: the single place where rows become ops.
pub fn emit_chunk(ops: &mut Vec<Op>, rows: &[Row]) { ops.extend(rows.iter().map(|&r| row_to_op(r))); }

/// Production conversion.  `sel = None`: every chunk in order, then the 96 nonce rows (this is what `build_final` uses).
/// `sel = Some(list)` (test hook, ascending chunk indices; index chunks.len() = the nonce rows): the same Vec<Op> of the
/// full final capacity is allocated, but only the listed chunks are converted (through the same `emit_chunk`) and the rest
/// are dropped unconverted, so the returned Vec holds just the selected ops, contiguously.
pub fn convert_sel(chunks: Vec<Vec<Row>>, sel: Option<&[usize]>) -> Vec<Op> {
    let nc = chunks.len();
    let total: usize = chunks.iter().map(|c| c.len()).sum::<usize>() + TAIL;
    let mut ops: Vec<Op> = Vec::with_capacity(total);
    for (k, c) in chunks.into_iter().enumerate() {
        if sel.map_or(true, |l| l.contains(&k)) { emit_chunk(&mut ops, &c); }
        drop(c);
    }
    if sel.map_or(true, |l| l.contains(&nc)) { emit_chunk(&mut ops, &tail_rows()); }
    if sel.is_none() { assert!(ops.len() == total); }
    ops
}

/// The final op list: chunks converted one by one with the tree's own `row_to_op` (each chunk's rows freed as soon as
/// converted), nonce gates last.  The Vec is allocated once at its exact final size.
pub fn convert(chunks: Vec<Vec<Row>>) -> Vec<Op> { convert_sel(chunks, None) }

pub fn build_final() -> Vec<Op> {
    let (_report, _alg_stats) = crate::point_add::cuts_624_wire::build_624_prod_to_ops_writer();
    Vec::new()
}

// ---------------------------------------------------------------------------
// Piece-streaming, bounded-RSS, open-scope-preserving post_pass (`StreamPostPass`)
// Preserves the global `Patch(0)[23_347_006] PushCondition(b768)` -> `Patch(15)[104_465] PopCondition`
// scope across body chunks (`target_cut_depth == 1` inside body, `0` outside), flushes bounded
// parallel batches directly into the caller's sink, and enforces per-chunk width/depth/PADBIT guards.
// ---------------------------------------------------------------------------

#[inline]
fn canonicalize_row(r: Row) -> Row {
    match r[0] {
        1 | 15 => [r[0], r[1], N, N],
        2 | 18 | 3 | 4 | 5 | 6 | 7 | 12 => [r[0], r[1], r[2], N],
        8 | 9 | 13 => r,
        16 => [16, N, N, N],
        k => panic!("StreamPostPass: unsupported gate record kind {}", k),
    }
}

#[inline]
pub fn row_max_bit(r: Row) -> Option<u16> {
    match r[0] {
        3 | 4 | 5 => {
            let mut m = None;
            if r[1] != N { m = Some(r[1]); }
            if r[2] != N { m = Some(m.map_or(r[2], |x| x.max(r[2]))); }
            m
        }
        6 | 7 | 12 | 18 => (r[2] != N).then_some(r[2]),
        8 | 9 => (r[3] != N).then_some(r[3]),
        15 => (r[1] != N).then_some(r[1]),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct StreamPostConfig {
    pub recipe: &'static [Step],
    pub max_width: usize,
    pub cut_lo: usize,
    pub cut_hi: usize,
    pub threads: usize,
    pub run_pre_peephole: bool,
    pub tight_chunk_width: bool,
    pub log: bool,
}

impl Default for StreamPostConfig {
    fn default() -> Self {
        Self {
            recipe: RECIPE,
            max_width: 628,
            cut_lo: CUT_LO,
            cut_hi: CUT_HI,
            threads: 4,
            run_pre_peephole: true,
            tight_chunk_width: true,
            log: false,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StreamPostStats {
    pub raw_ops: usize,
    pub post_ops: usize,
    pub post_ccx: usize,
    pub post_hmr: usize,
    pub chunks: usize,
    pub max_q: u16,
    pub max_bit: u16,
    pub peak_depth: i64,
    pub min_body_depth: i64,
    pub body_chunks_at_depth1: usize,
    pub compact_628_chunks: usize,
    pub compact_628_max_q: u16,
}

struct PendingChunk {
    rows: Vec<Row>,
    entry_depth: i64,
    exit_depth: i64,
    width_cap: usize,
    is_body: bool,
}

struct FinishedChunk {
    rows: Vec<Row>,
    ccx: usize,
    hmr: usize,
    max_q: Option<u16>,
    max_bit: Option<u16>,
    width_cap: usize,
    body_depth1: bool,
}

pub struct StreamPostPass<F: FnMut(&[Row])> {
    cfg: StreamPostConfig,
    sink: F,
    cur: Vec<Row>,
    cur_entry_depth: i64,
    active_width_cap: usize,
    global_depth: i64,
    target_cut_depth: i64,
    in_body: bool,
    pending: Vec<PendingChunk>,
    stats: StreamPostStats,
    t0: std::time::Instant,
}

impl<F: FnMut(&[Row])> StreamPostPass<F> {
    pub fn new(cfg: StreamPostConfig, sink: F) -> Self {
        assert!(cfg.max_width >= 1 && cfg.max_width <= 649);
        assert!(cfg.cut_lo > 0 && cfg.cut_lo <= cfg.cut_hi);
        let init_cap = cfg.cut_lo.min(4_000_000);
        Self {
            active_width_cap: cfg.max_width,
            cfg,
            sink,
            cur: Vec::with_capacity(init_cap),
            cur_entry_depth: 0,
            global_depth: 0,
            target_cut_depth: 0,
            in_body: false,
            pending: Vec::new(),
            stats: StreamPostStats {
                min_body_depth: i64::MAX,
                ..StreamPostStats::default()
            },
            t0: std::time::Instant::now(),
        }
    }

    pub fn global_depth(&self) -> i64 {
        self.global_depth
    }

    /// Set the width cap for subsequent rows. If the cap changes while at `target_cut_depth`,
    /// flushes the current chunk cleanly so strict `<= 628 Q` chunks never merge with wider fallback slots.
    pub fn set_piece_width_cap(&mut self, cap: usize) {
        assert!(cap >= 1 && cap <= self.cfg.max_width, "piece width cap {} exceeds max_width {}", cap, self.cfg.max_width);
        if cap != self.active_width_cap && !self.cur.is_empty() && self.global_depth == self.target_cut_depth {
            self.queue_current_chunk();
        }
        self.active_width_cap = cap;
    }

    /// Transition from `Patch(0)` prefix into the main circuit body where `PushCondition(b768)`
    /// opened at `Patch(0)[23_347_006]` remains open (`global_depth == 1`).
    pub fn enter_body_scope(&mut self) {
        assert!(!self.in_body, "enter_body_scope called twice");
        assert_eq!(
            self.global_depth, 1,
            "enter_body_scope expected global_depth == 1 after Patch(0), got {}",
            self.global_depth
        );
        if !self.cur.is_empty() {
            self.queue_current_chunk();
        }
        self.in_body = true;
        self.target_cut_depth = 1;
        self.stats.min_body_depth = self.stats.min_body_depth.min(self.global_depth);
    }

    /// Transition from the main circuit body into `Patch(15)` finish (`global_depth == 1` -> `0` at row `104_465`).
    pub fn enter_finish_scope(&mut self) {
        assert!(self.in_body, "enter_finish_scope called outside body");
        assert_eq!(
            self.global_depth, 1,
            "enter_finish_scope expected global_depth == 1 before Patch(15), got {}",
            self.global_depth
        );
        if !self.cur.is_empty() {
            self.queue_current_chunk();
        }
        self.in_body = false;
        self.target_cut_depth = 0;
    }

    /// Explicitly flush the current chunk if non-empty (only allowed at `target_cut_depth`).
    pub fn flush_boundary(&mut self) {
        assert_eq!(
            self.global_depth, self.target_cut_depth,
            "flush_boundary called at depth {} != target_cut_depth {}",
            self.global_depth, self.target_cut_depth
        );
        if !self.cur.is_empty() {
            self.queue_current_chunk();
        }
    }

    #[inline]
    pub fn push_row(&mut self, raw: Row) {
        let r = canonicalize_row(raw);
        debug_assert!(
            r[1] != PADBIT && r[1] != NSCRATCH && r[2] != PADBIT && r[2] != NSCRATCH && r[3] != PADBIT && r[3] != NSCRATCH,
            "reserved bit 65533/65534 in raw stream: {:?}",
            r
        );
        if let Some(q) = crate::point_add::cuts::row_max_qubit(r) {
            assert!(
                (q as usize) < self.active_width_cap,
                "StreamPostPass: raw row {} touches q={} >= active_width_cap={} (row={:?})",
                self.stats.raw_ops, q, self.active_width_cap, r
            );
        }
        if r[0] == 15 {
            self.global_depth += 1;
            if self.global_depth > self.stats.peak_depth {
                self.stats.peak_depth = self.global_depth;
            }
        } else if r[0] == 16 {
            self.global_depth -= 1;
            assert!(
                self.global_depth >= 0,
                "StreamPostPass: negative global condition depth at raw op {}",
                self.stats.raw_ops
            );
            if self.in_body {
                assert!(
                    self.global_depth >= 1,
                    "StreamPostPass: body popped enclosing b768 scope at raw op {}!",
                    self.stats.raw_ops
                );
                if self.global_depth < self.stats.min_body_depth {
                    self.stats.min_body_depth = self.global_depth;
                }
            }
        }
        self.cur.push(r);
        self.stats.raw_ops += 1;

        if self.cur.len() >= self.cfg.cut_lo {
            let at_base = self.global_depth == self.target_cut_depth;
            let good_boundary = r[0] == 12 || (r[0] == 16 && at_base);
            if (at_base && good_boundary)
                || (self.cur.len() >= self.cfg.cut_hi && at_base)
                || (self.cur.len() >= self.cfg.cut_hi + 2_000_000)
            {
                self.queue_current_chunk();
            }
        }
    }

    pub fn push_slice(&mut self, rows: &[Row]) {
        for &r in rows {
            self.push_row(r);
        }
    }

    fn queue_current_chunk(&mut self) {
        let rows = std::mem::take(&mut self.cur);
        self.pending.push(PendingChunk {
            rows,
            entry_depth: self.cur_entry_depth,
            exit_depth: self.global_depth,
            width_cap: self.active_width_cap,
            is_body: self.in_body,
        });
        self.cur_entry_depth = self.global_depth;
        if self.pending.len() >= self.cfg.threads.max(1) {
            self.flush_pending_batch();
        }
    }

    fn process_one(pc: PendingChunk, cfg: StreamPostConfig) -> FinishedChunk {
        let mut rows = pc.rows;
        for &r in &rows {
            assert!(
                r[1] != PADBIT && r[1] != NSCRATCH && r[2] != PADBIT && r[2] != NSCRATCH && r[3] != PADBIT && r[3] != NSCRATCH,
                "StreamPostPass: reserved bit 65533/65534 in chunk"
            );
        }
        if cfg.run_pre_peephole && !rows.is_empty() {
            let ed = pc.entry_depth as usize;
            let n = rows.len();
            let m = crate::point_add::peephole_with_depth(&mut rows, n, ed);
            let m = crate::point_add::neg_controls_with_depth(&mut rows, m, ed);
            let m = crate::point_add::peephole_with_depth(&mut rows, m, ed);
            rows.truncate(m);
        }
        let chunk_w = if cfg.tight_chunk_width {
            rows.iter()
                .filter_map(|&r| crate::point_add::cuts::row_max_qubit(r))
                .max()
                .map(|q| (q as usize + 1).min(pc.width_cap))
                .unwrap_or(pc.width_cap)
                .max(1)
        } else {
            pc.width_cap
        };
        let out = run_chunk_width(rows, cfg.recipe, chunk_w);

        // Post-optimization invariant verification: zero PADBIT leakage, exact depth delta, width <= chunk_w.
        let mut d = pc.entry_depth;
        let mut ccx = 0usize;
        let mut hmr = 0usize;
        let mut max_q: Option<u16> = None;
        let mut max_bit: Option<u16> = None;
        for &r in &out {
            assert!(
                r[1] != PADBIT && r[2] != PADBIT && r[3] != PADBIT,
                "StreamPostPass: artificial PADBIT leaked into post-passed output: {:?}",
                r
            );
            if r[0] == 15 {
                d += 1;
            } else if r[0] == 16 {
                d -= 1;
                assert!(d >= 0, "StreamPostPass: post-passed output dipped below depth 0");
            } else if r[0] == 13 {
                ccx += 1;
            } else if r[0] == 12 {
                hmr += 1;
            }
            if let Some(q) = crate::point_add::cuts::row_max_qubit(r) {
                assert!(
                    (q as usize) < chunk_w,
                    "StreamPostPass: post-passed output q={} >= chunk_w={}",
                    q, chunk_w
                );
                max_q = Some(max_q.map_or(q, |m| m.max(q)));
            }
            if let Some(b) = row_max_bit(r) {
                max_bit = Some(max_bit.map_or(b, |m| m.max(b)));
            }
        }
        assert_eq!(
            d, pc.exit_depth,
            "StreamPostPass: chunk depth delta mutated ({} -> {}, expected {})",
            pc.entry_depth, d, pc.exit_depth
        );

        FinishedChunk {
            rows: out,
            ccx,
            hmr,
            max_q,
            max_bit,
            width_cap: pc.width_cap,
            body_depth1: pc.is_body && pc.entry_depth == 1 && pc.exit_depth == 1,
        }
    }

    fn flush_pending_batch(&mut self) {
        if self.pending.is_empty() {
            return;
        }
        let batch = std::mem::take(&mut self.pending);
        let nb = batch.len();
        let cfg = self.cfg;
        let finished: Vec<FinishedChunk> = if nb == 1 || cfg.threads <= 1 {
            batch.into_iter().map(|pc| Self::process_one(pc, cfg)).collect()
        } else {
            let ins: Vec<std::sync::Mutex<Option<PendingChunk>>> =
                batch.into_iter().map(|pc| std::sync::Mutex::new(Some(pc))).collect();
            let outs: Vec<std::sync::Mutex<Option<FinishedChunk>>> =
                (0..nb).map(|_| std::sync::Mutex::new(None)).collect();
            let next = std::sync::atomic::AtomicUsize::new(0);
            let work = || loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                if i >= nb { break; }
                let pc = ins[i].lock().unwrap().take().unwrap();
                let res = Self::process_one(pc, cfg);
                *outs[i].lock().unwrap() = Some(res);
            };
            std::thread::scope(|sc| {
                for _ in 1..cfg.threads.min(nb) {
                    if std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, &work).is_err() {
                        break;
                    }
                }
                work();
            });
            outs.into_iter().map(|m| m.into_inner().unwrap().unwrap()).collect()
        };

        for fc in finished {
            self.stats.chunks += 1;
            self.stats.post_ops += fc.rows.len();
            self.stats.post_ccx += fc.ccx;
            self.stats.post_hmr += fc.hmr;
            if let Some(q) = fc.max_q {
                self.stats.max_q = self.stats.max_q.max(q);
                if fc.width_cap <= 628 {
                    self.stats.compact_628_max_q = self.stats.compact_628_max_q.max(q);
                }
            }
            if fc.width_cap <= 628 {
                self.stats.compact_628_chunks += 1;
            }
            if fc.body_depth1 {
                self.stats.body_chunks_at_depth1 += 1;
            }
            if let Some(b) = fc.max_bit {
                self.stats.max_bit = self.stats.max_bit.max(b);
            }
            if self.cfg.log {
                eprintln!(
                    "  [{:6.1}s] StreamPost chunk {:3}: ops={:9} ccx={:9} hmr={:6} max_q={:?} cap={} body_d1={} cum_post={}",
                    self.t0.elapsed().as_secs_f64(),
                    self.stats.chunks - 1,
                    fc.rows.len(),
                    fc.ccx,
                    fc.hmr,
                    fc.max_q,
                    fc.width_cap,
                    fc.body_depth1,
                    self.stats.post_ops
                );
            }
            (self.sink)(&fc.rows);
            drop(fc);
        }
    }

    pub fn finish(mut self) -> StreamPostStats {
        if !self.cur.is_empty() {
            self.queue_current_chunk();
        }
        self.flush_pending_batch();
        assert!(!self.in_body, "StreamPostPass::finish called before enter_finish_scope()");
        assert_eq!(
            self.global_depth, 0,
            "StreamPostPass::finish: unclosed global condition scope (depth={})",
            self.global_depth
        );
        if self.stats.min_body_depth == i64::MAX {
            self.stats.min_body_depth = 0;
        }
        self.stats
    }
}

/// Optional exact `0`-lambda ops-only post-pass switches (default `false`; zero impact unless enabled).
pub static OPS_SKIP_RGP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
/// Enable `passes/ladder.rs::Ladder` dirty-ancilla MCX ladder fusion inside `rgp` (strict win-win, 0 Hmr).
pub static ENABLE_LADDER: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
/// Enable unconditional `Swap(10)` creation in `schn` (immediately eliminated by `swp`; strict win-win, 0 Hmr).
pub static ENABLE_UNCOND_SWAP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
/// Bitmask for `passes/clean.rs::Clean` in `RowAChainSink`: `0 = off`, `1 = c1`, `2 = c2`, `3 = both`.
pub static ENABLE_CLEAN_STAGE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);
/// Optional `Spin -> Coat` pre-pass before `TailSchnSwp` (fast linear scan; strict win-win).
pub static TAIL_SPIN_COAT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

pub fn set_pp_peep_allow_ctrlxx_half(enable: bool) {
    base::peephole::OPS_PEEP_ALLOW_CTRLXX_HALF.store(enable, std::sync::atomic::Ordering::Relaxed);
}

/// Configure all exact ops-only post-pass switches atomically.
pub fn set_pp_ops_flags(
    no_ncomp_hmr: bool,
    affine_opsafe: bool,
    no_fanout: bool,
    no_peep_expand: bool,
    group_opsafe: bool,
    no_join_merge: bool,
    skip_rgp: bool,
) {
    use std::sync::atomic::Ordering;
    cleanup::OPS_NO_NCOMP_HMR.store(no_ncomp_hmr, Ordering::Relaxed);
    affine::OPS_AFFINE_OPSAFE.store(affine_opsafe, Ordering::Relaxed);
    base::OPS_NO_FANOUT.store(no_fanout, Ordering::Relaxed);
    base::peephole::OPS_NO_PEEP_EXPAND.store(no_peep_expand, Ordering::Relaxed);
    ladder::group::OPS_GROUP_OPSAFE.store(group_opsafe, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(no_join_merge, Ordering::Relaxed);
    OPS_SKIP_RGP.store(skip_rgp, Ordering::Relaxed);
}

/// Convenience preset for verified `PP_OPS_CLEAN` (all 6 exact ops-safe flags enabled, `skip_rgp = false`).
/// Pair with `TailSchnSwpSink` (`kk = 12`, `chunk_cap = 16_000_000`) for verified `PP_OPS_TAIL`.
pub fn set_pp_ops_clean(enable: bool) {
    set_pp_ops_flags(enable, enable, enable, enable, enable, enable, false);
}

fn run_schn_then_swp(mut rows: Vec<Row>, mode: u32, kk: usize, allow_uncond_swap: bool) -> Vec<Row> {
    let mut e = schn::Eng::new(1 << 22, mode, kk);
    let (mut w, mut bad) = (0usize, 0u64);
    for i in 0..rows.len() {
        let r = rows[i];
        e.push(r, &mut |x: &Row, _| {
            assert!(w <= i, "tail schn overtook reader");
            if x[0] == 14 || (x[0] == 10 && (!allow_uncond_swap || x[3] != N)) {
                bad += 1;
            }
            rows[w] = *x;
            w += 1;
        });
    }
    e.finish(&mut |x: &Row, _| {
        if x[0] == 14 || (x[0] == 10 && (!allow_uncond_swap || x[3] != N)) {
            bad += 1;
        }
        rows[w] = *x;
        w += 1;
    });
    assert!(bad == 0, "tail schn produced forbidden Swap/CCZ");
    rows.truncate(w);
    let out = swp::swp(rows);
    debug_assert!(out.iter().all(|r| r[0] != 10 && r[0] != 14));
    out
}

/// Exact tail cancellation + sandwich + swap-relabel pass.
/// Scope-safe across arbitrary `PushCondition`/`PopCondition` nesting, preserves `OP=1/2` prefix rows,
/// and never increases `max_q`, `max_bit`, or `Hmr`.
pub fn run_tail_schn_swp(mut rows: Vec<Row>, kk: usize) -> Vec<Row> {
    if TAIL_SPIN_COAT.load(std::sync::atomic::Ordering::Relaxed) {
        let mut s_out = Vec::with_capacity(rows.len());
        let mut spin = crate::point_add::row_a_post::spin::Spin::new();
        spin.block(&rows, &mut s_out);
        drop(rows);
        let mut c_out = Vec::with_capacity(s_out.len());
        let mut coat = crate::point_add::row_a_post::coat::Coat::new();
        coat.block(&s_out, &mut c_out);
        rows = c_out;
    }
    let allow_sw = ENABLE_UNCOND_SWAP.load(std::sync::atomic::Ordering::Relaxed);
    let mode = if allow_sw { 15u32 } else { 5u32 };
    run_schn_then_swp(rows, mode, kk, allow_sw)
}

#[derive(Default, Debug, Clone, Copy)]
pub struct TailSchnSwpStats {
    pub in_rows: u64,
    pub out_rows: u64,
    pub out_ccx: u64,
    pub out_cx: u64,
    pub out_hmr: u64,
    pub max_q: u16,
    pub max_bit: u16,
    pub depth: i64,
    pub chunks: usize,
}

/// Bounded-memory streaming tail sink applying `run_tail_schn_swp(..., kk)` on `chunk_cap`-row blocks
/// downstream of `RowAChainSink` (`PP_OPS_TAIL` preset: `chunk_cap = 16_000_000`, `kk = 12`).
pub struct TailSchnSwpSink<F: FnMut(&[Row])> {
    buf: Vec<Row>,
    chunk_cap: usize,
    kk: usize,
    sink: F,
    stats: TailSchnSwpStats,
}

impl<F: FnMut(&[Row])> TailSchnSwpSink<F> {
    pub fn new(chunk_cap: usize, kk: usize, sink: F) -> Self {
        assert!(chunk_cap > 0);
        Self {
            buf: Vec::with_capacity(chunk_cap.min(4_000_000)),
            chunk_cap,
            kk,
            sink,
            stats: TailSchnSwpStats::default(),
        }
    }

    /// Standard verified `PP_OPS_TAIL` sink (`16M`-row chunks, `kk = 12`).
    pub fn new_default(sink: F) -> Self {
        Self::new(16_000_000, 12, sink)
    }

    fn flush_buf(&mut self) {
        if self.buf.is_empty() {
            return;
        }
        let chunk = std::mem::take(&mut self.buf);
        let out = run_tail_schn_swp(chunk, self.kk);
        self.stats.chunks += 1;
        self.stats.out_rows += out.len() as u64;
        for &r in &out {
            match r[0] {
                13 => self.stats.out_ccx += 1,
                8 => self.stats.out_cx += 1,
                12 => self.stats.out_hmr += 1,
                15 => self.stats.depth += 1,
                16 => self.stats.depth -= 1,
                _ => {}
            }
            if let Some(q) = crate::point_add::cuts::row_max_qubit(r) {
                if q > self.stats.max_q {
                    self.stats.max_q = q;
                }
            }
            if let Some(b) = row_max_bit(r) {
                if b > self.stats.max_bit {
                    self.stats.max_bit = b;
                }
            }
        }
        (self.sink)(&out);
    }

    pub fn push_slice(&mut self, rows: &[Row]) {
        self.stats.in_rows += rows.len() as u64;
        self.buf.extend_from_slice(rows);
        if self.buf.len() >= self.chunk_cap {
            self.flush_buf();
        }
    }

    pub fn finish(mut self) -> TailSchnSwpStats {
        self.flush_buf();
        self.stats
    }
}

/// Dedicated classical scratch bit for whole-circuit continuous AND-uncompute cleanup (`WholeCleanupSink`).
/// Strictly disjoint from `Cl[0..3]`, Walk/Scan MBU (`62550..=62551`), walkpair private bits (`62552..=63996`),
/// walkpair scratch bit (`63999`), Route-C / Big-4 (`64000..=65031`), `row_a_post` (`65500..=65501`, `65532`),
/// and `post_pass` (`65533..=65534`); cleared via `BitStore0` once at finish.
pub const WHOLE_CLEANUP_SCRATCH: u16 = 63_997;
pub const POST_FOLD_CLEANUP_SCRATCH: u16 = 65_502;

const WC_HISTORY: usize = 64;

#[derive(Copy, Clone, Eq, PartialEq)]
struct WcTerm(u64, u64);
const WC_ZERO: WcTerm = WcTerm(0, 0);
const WC_ONE: WcTerm = WcTerm(1, 1);

#[inline]
fn wc_product(a: u64, b: u64) -> WcTerm {
    if a == 0 || b == 0 {
        return WC_ZERO;
    }
    if a == b {
        return WcTerm(1, a);
    }
    WcTerm(a.min(b), a.max(b))
}

#[derive(Copy, Clone)]
struct WcChange {
    term: WcTerm,
    before: u64,
}

#[derive(Copy, Clone)]
struct WcWire {
    value: u64,
    history: [WcChange; WC_HISTORY],
    used: usize,
}

impl WcWire {
    const ZERO: Self = Self {
        value: 0,
        history: [WcChange { term: WC_ZERO, before: 0 }; WC_HISTORY],
        used: 0,
    };
}

struct WcFrame {
    number: u64,
    start: usize,
}

struct WcUndo {
    q: u16,
    mark: u64,
    prior: WcWire,
}

#[derive(Default, Debug, Clone, Copy)]
pub struct WholeCleanupStats {
    pub in_rows: u64,
    pub out_rows: u64,
    pub measurements: u64,
    pub eligible_depth1: u64,
    pub skipped_deep: u64,
    pub simpler_ccx: u64,
}

/// Exact whole-circuit continuous AND-uncompute cleanup sink (`O(N)` streaming, `< 2 MB` RAM).
/// Reads `OP = 2` input qubit declarations directly from the stream header (preserving `Wire::ZERO`
/// on all undeclared ancillas and across every chunk boundary), simplifies constant-0/1 `CCX` at 0 Hmr,
/// and replaces proven clean `CCX(a, b, c)` uncomputations at scope depth `<= 1` with exact
/// `Hmr(c, scratch) + CZ_c(a, b, scratch)` up to `max_measurements`, finishing with `BitStore0(scratch)`.
pub struct WholeCleanupSink<F: FnMut(&[Row])> {
    wires: Vec<WcWire>,
    next_id: u64,
    started: bool,
    frames: Vec<WcFrame>,
    next_frame: u64,
    marks: Vec<u64>,
    undos: Vec<WcUndo>,
    changed: Vec<u16>,
    scratch: u16,
    max_measurements: u64,
    out_buf: Vec<Row>,
    sink: F,
    stats: WholeCleanupStats,
}

impl<F: FnMut(&[Row])> WholeCleanupSink<F> {
    pub fn new(width: usize, scratch: u16, max_measurements: u64, sink: F) -> Self {
        assert!(scratch < N);
        Self {
            wires: vec![WcWire::ZERO; width],
            next_id: 2,
            started: false,
            frames: Vec::new(),
            next_frame: 0,
            marks: vec![0; width],
            undos: Vec::new(),
            changed: Vec::new(),
            scratch,
            max_measurements,
            out_buf: Vec::with_capacity(262_144),
            sink,
            stats: WholeCleanupStats::default(),
        }
    }

    #[inline]
    fn remember(&mut self, q: u16) {
        if let Some(frame) = self.frames.last() {
            let i = usize::from(q);
            if self.marks[i] != frame.number {
                self.undos.push(WcUndo { q, mark: self.marks[i], prior: self.wires[i] });
                self.marks[i] = frame.number;
            }
        }
    }

    #[inline]
    fn enter(&mut self) {
        self.next_frame += 1;
        self.frames.push(WcFrame { number: self.next_frame, start: self.undos.len() });
    }

    #[inline]
    fn leave(&mut self) {
        let start = self.frames.pop().expect("WholeCleanupSink: unmatched POP").start;
        while self.undos.len() > start {
            let undo = self.undos.pop().unwrap();
            let i = usize::from(undo.q);
            if self.wires[i].value != undo.prior.value {
                self.changed.push(undo.q);
            }
            self.wires[i] = undo.prior;
            self.marks[i] = undo.mark;
        }
        while let Some(q) = self.changed.pop() {
            self.unknown(q);
        }
    }

    #[inline]
    fn unknown(&mut self, q: u16) {
        self.remember(q);
        self.next_id += 1;
        let wire = &mut self.wires[usize::from(q)];
        wire.value = self.next_id;
        wire.used = 0;
    }

    #[inline]
    fn zero(&mut self, q: u16) {
        self.remember(q);
        let wire = &mut self.wires[usize::from(q)];
        wire.value = 0;
        wire.used = 0;
    }

    #[inline]
    fn toggle(&mut self, q: u16, term: WcTerm) -> bool {
        if term == WC_ZERO {
            return false;
        }
        self.remember(q);
        let wire = &mut self.wires[usize::from(q)];
        if wire.used != 0 && wire.history[wire.used - 1].term == term {
            wire.used -= 1;
            wire.value = wire.history[wire.used].before;
            return wire.value == 0 && term.0 > 1;
        }
        let before = wire.value;
        wire.value = if term.0 == 1 && before == 0 {
            term.1
        } else if term.0 == 1 && before == term.1 {
            0
        } else {
            self.next_id += 1;
            self.next_id
        };
        if wire.used == WC_HISTORY {
            wire.used = 0;
        }
        wire.history[wire.used] = WcChange { term, before };
        wire.used += 1;
        false
    }

    #[inline]
    fn push_one(&mut self, row: Row) {
        self.stats.in_rows += 1;
        let [k, a, b, c] = row;
        let scratch = self.scratch;
        let collision = match k {
            18 | 6 | 7 | 12 => b == scratch,
            3..=5 => a == scratch || b == scratch,
            8 | 9 => c == scratch,
            15 => a == scratch,
            _ => false,
        };
        assert!(!collision, "WholeCleanupSink: scratch bit {} already in use by {:?}", scratch, row);
        if matches!(k, 1 | 2 | 18) {
            assert!(!self.started, "WholeCleanupSink: late register declaration");
            if k == 2 {
                self.unknown(b);
            }
            self.out_buf.push(row);
            return;
        }
        self.started = true;
        match k {
            15 => self.enter(),
            16 => self.leave(),
            12 => self.zero(a),
            6 | 8 | 13 => {
                let target = match k { 6 => a, 8 => b, _ => c };
                let guarded = (k == 6 && b != N) || (k == 8 && c != N);
                if guarded {
                    self.unknown(target);
                } else {
                    let x = if k == 6 { 1 } else { self.wires[usize::from(a)].value };
                    let y = if k == 13 { self.wires[usize::from(b)].value } else { 1 };
                    let term = wc_product(x, y);
                    let clean_and = self.toggle(target, term);
                    if k == 13 {
                        if term == WC_ZERO {
                            self.stats.simpler_ccx += 1;
                            return;
                        }
                        if term.0 == 1 {
                            self.stats.simpler_ccx += 1;
                            if term == WC_ONE {
                                self.out_buf.push([6, c, N, N]);
                            } else {
                                self.out_buf.push([8, if x == 1 { b } else { a }, c, N]);
                            }
                            return;
                        }
                        if clean_and {
                            if self.frames.len() <= 1 {
                                self.stats.eligible_depth1 += 1;
                                if self.stats.measurements < self.max_measurements {
                                    self.stats.measurements += 1;
                                    self.out_buf.push([12, c, scratch, N]);
                                    self.out_buf.push([9, a, b, scratch]);
                                    return;
                                }
                            } else {
                                self.stats.skipped_deep += 1;
                            }
                        }
                    }
                }
            }
            3..=5 | 7 | 9 => {}
            _ => panic!("WholeCleanupSink: unsupported native gate {}", k),
        }
        self.out_buf.push(row);
    }

    pub fn push_slice(&mut self, rows: &[Row]) {
        for &r in rows {
            self.push_one(r);
            if self.out_buf.len() >= 262_140 {
                self.stats.out_rows += self.out_buf.len() as u64;
                (self.sink)(&self.out_buf);
                self.out_buf.clear();
            }
        }
    }

    pub fn finish(mut self) -> WholeCleanupStats {
        assert!(
            self.frames.is_empty() && self.undos.is_empty(),
            "WholeCleanupSink: unclosed condition scope at finish"
        );
        if self.stats.measurements > 0 {
            self.out_buf.push([4, self.scratch, N, N]);
        }
        if !self.out_buf.is_empty() {
            self.stats.out_rows += self.out_buf.len() as u64;
            (self.sink)(&self.out_buf);
            self.out_buf.clear();
        }
        self.stats
    }
}

#[derive(Default, Debug, Clone, Copy)]
pub struct WholeCleanupOpStats {
    pub in_ops: u64,
    pub out_ops: u64,
    pub out_ccx: u64,
    pub out_ccz: u64,
    pub out_hmr: u64,
    pub max_q: u16,
    pub max_bit: u16,
    pub depth: i64,
    pub measurements: u64,
    pub eligible_depth1: u64,
    pub skipped_deep: u64,
    pub simpler_ccx: u64,
    pub simpler_ccz: u64,
}

/// Post-fold continuous AND-uncompute & constant CCX/CCZ sink directly over `&Op`.
pub struct WholeCleanupOpSink<F: FnMut(&Op)> {
    wires: Vec<WcWire>,
    next_id: u64,
    started: bool,
    frames: Vec<WcFrame>,
    next_frame: u64,
    marks: Vec<u64>,
    undos: Vec<WcUndo>,
    changed: Vec<u16>,
    scratch: u16,
    max_measurements: u64,
    sink: F,
    pub stats: WholeCleanupOpStats,
}

impl<F: FnMut(&Op)> WholeCleanupOpSink<F> {
    pub fn new(width: usize, scratch: u16, max_measurements: u64, sink: F) -> Self {
        assert!(scratch < N);
        Self {
            wires: vec![WcWire::ZERO; width],
            next_id: 2,
            started: false,
            frames: Vec::new(),
            next_frame: 0,
            marks: vec![0; width],
            undos: Vec::new(),
            changed: Vec::new(),
            scratch,
            max_measurements,
            sink,
            stats: WholeCleanupOpStats::default(),
        }
    }

    #[inline]
    fn remember(&mut self, q: u16) {
        if let Some(frame) = self.frames.last() {
            let i = usize::from(q);
            if self.marks[i] != frame.number {
                self.undos.push(WcUndo { q, mark: self.marks[i], prior: self.wires[i] });
                self.marks[i] = frame.number;
            }
        }
    }

    #[inline]
    fn enter(&mut self) {
        self.next_frame += 1;
        self.frames.push(WcFrame { number: self.next_frame, start: self.undos.len() });
    }

    #[inline]
    fn leave(&mut self) {
        let start = self.frames.pop().expect("WholeCleanupOpSink: unmatched POP").start;
        while self.undos.len() > start {
            let undo = self.undos.pop().unwrap();
            let i = usize::from(undo.q);
            if self.wires[i].value != undo.prior.value {
                self.changed.push(undo.q);
            }
            self.wires[i] = undo.prior;
            self.marks[i] = undo.mark;
        }
        while let Some(q) = self.changed.pop() {
            self.unknown(q);
        }
    }

    #[inline]
    fn unknown(&mut self, q: u16) {
        self.remember(q);
        self.next_id += 1;
        let wire = &mut self.wires[usize::from(q)];
        wire.value = self.next_id;
        wire.used = 0;
    }

    #[inline]
    fn zero(&mut self, q: u16) {
        self.remember(q);
        let wire = &mut self.wires[usize::from(q)];
        wire.value = 0;
        wire.used = 0;
    }

    #[inline]
    fn toggle(&mut self, q: u16, term: WcTerm) -> bool {
        if term == WC_ZERO {
            return false;
        }
        self.remember(q);
        let wire = &mut self.wires[usize::from(q)];
        if wire.used != 0 && wire.history[wire.used - 1].term == term {
            wire.used -= 1;
            wire.value = wire.history[wire.used].before;
            return wire.value == 0 && term.0 > 1;
        }
        let before = wire.value;
        wire.value = if term.0 == 1 && before == 0 {
            term.1
        } else if term.0 == 1 && before == term.1 {
            0
        } else {
            self.next_id += 1;
            self.next_id
        };
        if wire.used == WC_HISTORY {
            wire.used = 0;
        }
        wire.history[wire.used] = WcChange { term, before };
        wire.used += 1;
        false
    }

    #[inline]
    fn emit(&mut self, op: &Op) {
        use crate::circuit::{OperationType, NO_BIT, NO_QUBIT};
        self.stats.out_ops += 1;
        match op.kind {
            OperationType::CCX => self.stats.out_ccx += 1,
            OperationType::CCZ => self.stats.out_ccz += 1,
            OperationType::Hmr => self.stats.out_hmr += 1,
            OperationType::PushCondition => self.stats.depth += 1,
            OperationType::PopCondition => self.stats.depth -= 1,
            _ => {}
        }
        if op.q_control2 != NO_QUBIT { self.stats.max_q = self.stats.max_q.max(op.q_control2.0 as u16); }
        if op.q_control1 != NO_QUBIT { self.stats.max_q = self.stats.max_q.max(op.q_control1.0 as u16); }
        if op.q_target != NO_QUBIT { self.stats.max_q = self.stats.max_q.max(op.q_target.0 as u16); }
        if op.c_target != NO_BIT { self.stats.max_bit = self.stats.max_bit.max(op.c_target.0 as u16); }
        if op.c_condition != NO_BIT { self.stats.max_bit = self.stats.max_bit.max(op.c_condition.0 as u16); }
        (self.sink)(op);
    }

    #[inline]
    pub fn push_op(&mut self, op: &Op) {
        use crate::circuit::{BitId, OperationType, NO_BIT, NO_QUBIT};
        self.stats.in_ops += 1;
        let scratch_bid = BitId(self.scratch as u64);
        assert!(op.c_target != scratch_bid && op.c_condition != scratch_bid, "WholeCleanupOpSink: scratch {} already in use!", self.scratch);
        if matches!(op.kind, OperationType::Register | OperationType::AppendToRegister) {
            assert!(!self.started, "WholeCleanupOpSink: late register declaration");
            if op.kind == OperationType::AppendToRegister && op.q_target != NO_QUBIT {
                self.unknown(op.q_target.0 as u16);
            }
            self.emit(op);
            return;
        }
        self.started = true;
        match op.kind {
            OperationType::PushCondition => self.enter(),
            OperationType::PopCondition => self.leave(),
            OperationType::Hmr | OperationType::R => {
                if op.c_condition != NO_BIT {
                    self.unknown(op.q_target.0 as u16);
                } else {
                    self.zero(op.q_target.0 as u16);
                }
            }
            OperationType::Swap => {
                self.unknown(op.q_control1.0 as u16);
                self.unknown(op.q_target.0 as u16);
            }
            OperationType::X | OperationType::CX | OperationType::CCX => {
                let target = op.q_target.0 as u16;
                if op.c_condition != NO_BIT {
                    self.unknown(target);
                } else {
                    let x = if op.kind == OperationType::X { 1 } else { self.wires[op.q_control1.0 as usize].value };
                    let y = if op.kind == OperationType::CCX { self.wires[op.q_control2.0 as usize].value } else { 1 };
                    let term = wc_product(x, y);
                    let clean_and = self.toggle(target, term);
                    if op.kind == OperationType::CCX {
                        if term == WC_ZERO {
                            self.stats.simpler_ccx += 1;
                            return;
                        }
                        if term.0 == 1 {
                            self.stats.simpler_ccx += 1;
                            let mut rep = Op::empty();
                            if term == WC_ONE {
                                rep.kind = OperationType::X;
                            } else {
                                rep.kind = OperationType::CX;
                                rep.q_control1 = if x == 1 { op.q_control2 } else { op.q_control1 };
                            }
                            rep.q_target = op.q_target;
                            self.emit(&rep);
                            return;
                        }
                        if clean_and {
                            if self.frames.len() <= 1 {
                                self.stats.eligible_depth1 += 1;
                                if self.stats.measurements < self.max_measurements {
                                    self.stats.measurements += 1;
                                    let mut hmr = Op::empty();
                                    hmr.kind = OperationType::Hmr;
                                    hmr.q_target = op.q_target;
                                    hmr.c_target = scratch_bid;
                                    self.emit(&hmr);
                                    let mut cz = Op::empty();
                                    cz.kind = OperationType::CZ;
                                    cz.q_control1 = op.q_control2;
                                    cz.q_target = op.q_control1;
                                    cz.c_condition = scratch_bid;
                                    self.emit(&cz);
                                    return;
                                }
                            } else {
                                self.stats.skipped_deep += 1;
                            }
                        }
                    }
                }
            }
            OperationType::CCZ => {
                let qs = [op.q_control2, op.q_control1, op.q_target];
                let vs = [
                    self.wires[qs[0].0 as usize].value,
                    self.wires[qs[1].0 as usize].value,
                    self.wires[qs[2].0 as usize].value,
                ];
                if vs[0] == 0 || vs[1] == 0 || vs[2] == 0 {
                    self.stats.simpler_ccz += 1;
                    return;
                }
                let mut rem = [NO_QUBIT; 3];
                let mut k = 0usize;
                for i in 0..3 {
                    if vs[i] != 1 { rem[k] = qs[i]; k += 1; }
                }
                if k < 3 {
                    self.stats.simpler_ccz += 1;
                    let mut rep = Op::empty();
                    rep.c_condition = op.c_condition;
                    match k {
                        2 => { rep.kind = OperationType::CZ; rep.q_control1 = rem[0]; rep.q_target = rem[1]; }
                        1 => { rep.kind = OperationType::Z; rep.q_target = rem[0]; }
                        _ => { rep.kind = OperationType::Neg; }
                    }
                    self.emit(&rep);
                    return;
                }
            }
            _ => {}
        }
        self.emit(op);
    }

    pub fn finish(mut self) -> WholeCleanupOpStats {
        use crate::circuit::{BitId, OperationType};
        assert!(self.frames.is_empty() && self.undos.is_empty(), "WholeCleanupOpSink: unclosed condition scope at finish");
        if self.stats.measurements > 0 {
            let mut bs = Op::empty();
            bs.kind = OperationType::BitStore0;
            bs.c_target = BitId(self.scratch as u64);
            self.emit(&bs);
        }
        self.stats
    }
}
