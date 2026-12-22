//! Builder: qubit pool, op emission and a small gate IR that can be emitted forward or inverted.
//!
//! Gates are always emitted through `g()`. While a recording is open, they go to the recording instead of the
//! op stream; `play(rec, inverse)` emits a recording forward or as its exact inverse. The only non-self-inverse
//! gates are the measurement-based AND pair: `AndC` (Toffoli into a fresh |0> target, 1 Toffoli) and `AndU`
//! (X-basis measurement of the target plus a classically conditioned CZ fix-up, 0 Toffoli). They invert into
//! each other.

use crate::circuit::{BitId, Op, OperationType, QubitId, RegisterId, NO_BIT, NO_QUBIT, NO_REG};
use std::collections::BTreeSet;
#[path="cancel_index.rs"]mod cancel_index;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum G {
    X(QubitId),
    Z(QubitId),
    Cx(QubitId, QubitId),
    Ccx(QubitId, QubitId, QubitId),
    Cz(QubitId, QubitId),
    Swap(QubitId, QubitId),
    /// t ^= a & b with t known to be |0> (compute).
    AndC(QubitId, QubitId, QubitId),
    /// t = a & b -> |0> by measurement (uncompute).
    AndU(QubitId, QubitId, QubitId),
    /// X conditioned on a classical bit.
    XIf(QubitId, BitId),
    /// Z conditioned on a classical bit.
    ZIf(QubitId, BitId),
    RowAdd(u32, bool),
    /// A pair encloses the consumers of a signed-map block carry.
    /// The two booleans select the closing end and inverse arithmetic.
    MapCarry(u32, bool, bool, BitId),
    /// Fresh-target `[a >= d]` predicate (false=compute unitary, true=MBU uncompute -> |0>).
    GeProbe(u32, bool),
    /// Clean word computation. In the paired traversal its erase can
    /// be deferred until the dual computation reproduces the word.
    FreshWord(u32, bool),
    /// One-use fold with measured forward sum and a reversible return.
    PhaseFold(u32, bool),
    /// Map row. Only an exposed traversal can allocate a mask range.
    MapSum(u32, bool, BitId),
    /// Fresh-target multi-controlled X (false=compute unitary, true=MBU uncompute -> |0>).
    TrialMcx(u32, bool),
    /// MBU-hybrid signed row block (false=forward mul block, true=direct inverse div block).
    SignedRowBlock(u32, bool),
    /// Directed erasure with a retained classical phase mask.
    DeferredErase(u32,bool),
    SignedBatch(u32,bool),
    /// s17 census marker (development only): an unconditioned Z with r_target = site id on a wire that must be |0>
    Mark(QubitId,u32),
}

// Local serialization uses the exact harness record framing. No gate is
// omitted or rewritten: the normal builder and this writer share raw().
struct Stream {
    out: zstd::stream::write::Encoder<'static, std::io::BufWriter<std::fs::File>>,
    count: u64,
}

#[cfg(test)]
mod exact_stream_test {
    use super::*;
    #[test]
    fn serializer_matches_unchanged_harness_bytes() {
        let mut b = B::new();
        let t = b.alloc_n(30);
        let s = b.alloc_n(30);
        let tail = b.alloc_n(40);
        let g = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let anc = b.alloc_n(39);
        let carries = b.alloc_n(9);
        b.declare_qubits(0, &t);
        let bits = b.declare_bits(2, 30);
        b.x_if(t[0], bits[0]);
        super::super::frogdrop::cadd_tail_and(&mut b, g, &t, &s, &tail, c0, h, &anc, &carries);
        b.swap(t[0], s[0]);
        b.z_if(t[0], bits[1]);
        let prefix = std::env::temp_dir().join(format!("lowq-exact-serializer-{}", std::process::id()));
        let flat = prefix.with_extension("flat.bin");
        let streaming = prefix.with_extension("stream.bin");
        assert!(!flat.exists() && !streaming.exists());
        crate::write_ops(&b.ops, &flat).unwrap();
        let mut writer = Stream::at(&streaming);
        for op in &b.ops { writer.push(op); }
        assert_eq!(writer.finish(), b.ops.len() as u64);
        assert_eq!(std::fs::read(&flat).unwrap(), std::fs::read(&streaming).unwrap());
        std::fs::remove_file(flat).unwrap();
        std::fs::remove_file(streaming).unwrap();
        eprintln!("EXACT_STREAM_SERIALIZER_PASS physical_ops={} all_fields=true trusted_write_ops=true", b.ops.len());
    }
}
impl Stream {
    fn new() -> Option<Self> {
        let path = std::env::var_os("LOWQ_EXACT_STREAM_PATH")?;
        Some(Self::at(std::path::Path::new(&path)))
    }
    fn at(path: &std::path::Path) -> Self {
        use std::io::Write;
        let mut out = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(path).unwrap());
        out.write_all(b"QECCOPSZ").unwrap();
        out.write_all(&0u64.to_le_bytes()).unwrap();
        let out = zstd::stream::write::Encoder::new(out, crate::zstd_level()).unwrap();
        Self { out, count: 0 }
    }
    fn push(&mut self, op: &Op) {
        use std::io::Write;
        let mut bytes = [0u8; 56];
        bytes[..4].copy_from_slice(&(op.kind as u32).to_le_bytes());
        for (i, v) in [op.q_control2.0, op.q_control1.0, op.q_target.0,
                       op.c_target.0, op.c_condition.0, op.r_target.0].iter().enumerate() {
            bytes[8 + 8*i..16 + 8*i].copy_from_slice(&v.to_le_bytes());
        }
        self.out.write_all(&bytes).unwrap();
        self.count += 1;
    }
    fn finish(self) -> u64 {
        use std::io::{Seek, SeekFrom, Write};
        let mut out = self.out.finish().unwrap();
        out.flush().unwrap();
        out.seek(SeekFrom::Start(8)).unwrap();
        out.write_all(&self.count.to_le_bytes()).unwrap();
        out.flush().unwrap();
        self.count
    }
}

#[derive(Clone)]
struct DeferredRow { row:super::row_add::Row,inverse:bool,masks:Vec<BitId> }
#[derive(Clone)]
struct ErasureBox { tag:u32, rec:Vec<G>, outputs:Vec<QubitId> }
#[derive(Clone)]
struct DeferredBox { tag:u32, outputs:Vec<QubitId>, key:[u8;32], masks:Vec<BitId> }

#[derive(Clone)]
struct MapCarry {
    target: Vec<QubitId>,
    source: Vec<QubitId>,
    incoming: QubitId,
    enable: Option<QubitId>,
    bank: Vec<QubitId>,
}

#[derive(Clone)]
struct GeProbeRec {
    a: Vec<QubitId>,
    d: Vec<QubitId>,
    out: QubitId,
    gate: Option<QubitId>,
    c0: QubitId,
    pool: Vec<QubitId>,
    dirty: Vec<QubitId>,
}

#[derive(Clone)]
struct TrialMcxRec {
    ctrl: Vec<QubitId>,
    out: QubitId,
    pool: Vec<QubitId>,
    dirty: Vec<QubitId>,
}

#[derive(Clone)]
struct SignedRowBlockRec {
    x: Vec<QubitId>,
    a: Vec<QubitId>,
    top: usize,
    k: usize,
    tail: usize,
    g: usize,
    c_mbu: usize,
    p: QubitId,
    tmp: QubitId,
    pool: Vec<QubitId>,
    dirty: Vec<QubitId>,
}

/// Staged product optimizations can be priced independently on the
/// same schedule in the local census.
#[derive(Clone, Copy)]
pub(super) struct ProductOptions {
    pub cofactor: bool,
    pub joint: bool,
    pub loans: bool,
    pub ordinary: bool,
}
impl Default for ProductOptions {
    fn default() -> Self {
        Self { cofactor: true, joint: true, loans: true, ordinary: true }
    }
}

pub struct B {
    pub ops: Vec<Op>,
    // exact peephole (knobs().peep): an X/CX/CCX equal to a pending earlier one with no intervening read of its target
    // or write of its controls cancels it; any other op flushes the window
    pending_ops: Vec<Op>, pending_dead: Vec<bool>, pending_positions: Vec<usize>, cancel_index: cancel_index::CancelIndex,
    pub peep: bool,
    stream: Option<Stream>,
    next_q: u64,
    free_q: BTreeSet<u64>,
    pub live: u64,
    pub peak: u64,
    bit: BitId,
    rec: Vec<Vec<G>>,
    pub tof: u64,
    pub(super) products: ProductOptions,
    pub(super) stage_words: bool,
    pub(super) staged_cmp_bits: usize,
    fresh_words: Vec<(Vec<G>, Vec<QubitId>)>,
    // Conditionally occupied output slots keyed by their producer.
    conditional_slots: std::collections::BTreeMap<u32, Vec<(QubitId, QubitId)>>,
    map_carries: Vec<MapCarry>,
    map_sums: Vec<super::pointadd_frogdrop::MapSum>,
    phase_folds: Vec<super::pointadd_frogdrop::PhaseFold>,
    ge_probes: Vec<GeProbeRec>,
    trial_mcxs: Vec<TrialMcxRec>,
    signed_row_blocks: Vec<SignedRowBlockRec>,
    /// Subset of emitted Toffolis inside a fresh, fair HMR condition.
    pub(super) map_conditional_tof: u64,
    pub peak_op: usize,
    pub allow_booth: bool,
    pub allow_rec_free: bool,
    next_bit: u64,
    rows: Vec<super::row_add::Row>,
    defer_mode:u8, defer_tape:Vec<DeferredRow>,
    erase_boxes:Vec<Option<ErasureBox>>,box_tape:Vec<DeferredBox>,
    pub signed_batch_enabled: bool,
    pub count_only: bool,
    /// Approximation choices of the last inverse column: the Step0
    /// predictor and the Step 1.1 trial. A regenerated column must repeat them.
    pub col_sig: (Vec<u64>, Vec<u64>),
    #[cfg(test)]
    pub ledger_sink: Option<Box<dyn FnMut(u32)>>,
    #[cfg(test)]
    pub op_sink: Option<Box<dyn FnMut(&Op)>>,
    signed_recipes:Vec<Option<super::signed_batch_frame::Recipe>>,
    signed_tape:Vec<super::signed_batch_frame::Masks>,
}

// count-only tally, our instrumentation, no gate changes
pub struct Tally { pub cur: usize, pub last: u64, pub sect: usize, pub t: [[u64; 40]; 8], pub marks: Vec<(usize, usize)> }
thread_local! { pub static TALLY: std::cell::RefCell<Tally> = std::cell::RefCell::new(Tally { cur: 0, last: 0, sect: 0, t: [[0; 40]; 8], marks: vec![] }); }

pub(super) fn diag_ledger_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("DIAG_LEDGER").map(|v| v != "0").unwrap_or(false))
}

struct DiagState {
    phase: u32,
    stack: Vec<u32>,
    prev_tof: u64,
    prev_cond: u64,
    totals: std::collections::BTreeMap<(u32, u32), (u64, u64)>,
}

thread_local! {
    static DIAG_STATE: std::cell::RefCell<DiagState> = std::cell::RefCell::new(DiagState {
        phase: 0,
        stack: Vec::new(),
        prev_tof: 0,
        prev_cond: 0,
        totals: std::collections::BTreeMap::new(),
    });
}

pub(super) fn diag_ledger_set_phase(phase: u32, tof: u64, cond: u64) {
    if !diag_ledger_on() { return; }
    DIAG_STATE.with(|s| {
        let mut s = s.borrow_mut();
        let st = s.stack.last().copied().unwrap_or(0);
        let dt = tof.saturating_sub(s.prev_tof);
        let dc = cond.saturating_sub(s.prev_cond);
        if dt > 0 || dc > 0 {
            let ph = s.phase;
            let e = s.totals.entry((ph, st)).or_insert((0, 0));
            e.0 += dt;
            e.1 += dc;
        }
        s.phase = phase;
        s.prev_tof = tof;
        s.prev_cond = cond;
    });
}

fn diag_ledger_tick(id: u32, tof: u64, cond: u64) {
    DIAG_STATE.with(|s| {
        let mut s = s.borrow_mut();
        let st = s.stack.last().copied().unwrap_or(0);
        let dt = tof.saturating_sub(s.prev_tof);
        let dc = cond.saturating_sub(s.prev_cond);
        if dt > 0 || dc > 0 {
            let ph = s.phase;
            let e = s.totals.entry((ph, st)).or_insert((0, 0));
            e.0 += dt;
            e.1 += dc;
        }
        if s.stack.last() == Some(&id) { s.stack.pop(); } else { s.stack.push(id); }
        s.prev_tof = tof;
        s.prev_cond = cond;
    });
}

pub(super) fn diag_ledger_dump(tof: u64, cond: u64) {
    if !diag_ledger_on() { return; }
    diag_ledger_set_phase(99, tof, cond);
    DIAG_STATE.with(|s| {
        let s = s.borrow();
        let mut grand_t = 0u64;
        let mut grand_c = 0u64;
        for (&(ph, st), &(dt, dc)) in &s.totals {
            grand_t += dt;
            grand_c += dc;
            eprintln!("DLEDGER phase={ph:2} stage={st:3} emit_T={dt:9} cond_T={dc:9} exp_T={:10.1}", dt as f64 - dc as f64 / 2.0);
        }
        eprintln!("DLEDGER GRAND emit_T={grand_t} cond_T={grand_c} exp_T={:.1}", grand_t as f64 - grand_c as f64 / 2.0);
    });
}
impl B {
    pub fn tag(&mut self, id: usize) {
        let d = self.rec.len();
        let (tof, pos) = (self.tof, if d == 1 { self.rec[0].len() } else { 0 });
        TALLY.with(|c| { let mut c = c.borrow_mut();
            if d == 0 { let (s, cu, l) = (c.sect, c.cur, c.last); c.t[s][cu] = c.t[s][cu].wrapping_add(tof.wrapping_sub(l)); c.last = tof; c.cur = id; }
            else if d == 1 { c.marks.push((pos, id)); } });
    }
    pub fn sect(&mut self, s: usize) { self.tag(0); TALLY.with(|c| c.borrow_mut().sect = s); }
    pub fn tag_clear(&mut self) { TALLY.with(|c| c.borrow_mut().marks.clear()); }
    pub fn play_tagged(&mut self, r: &[G]) {
        let marks = TALLY.with(|c| std::mem::take(&mut c.borrow_mut().marks));
        let mut bd: Vec<(usize, usize)> = vec![(0, 0)]; bd.extend(marks);
        for i in (0..bd.len()).rev() {
            let lo = bd[i].0; let hi = if i + 1 < bd.len() { bd[i + 1].0 } else { r.len() };
            self.tag(bd[i].1); self.play(&r[lo..hi], true);
        }
        self.tag(0);
    }
    pub fn tally_print(&mut self) {
        self.tag(0);
        TALLY.with(|c| { let c = c.borrow(); for s in 0..8 { for i in 0..40 { if c.t[s][i] != 0 { eprintln!("TALLY sect {} tag {} T {}", s, i, c.t[s][i]); } } } });
    }
}

impl B {
    pub fn new() -> Self {
        let mut b = B { ops: Vec::new(), pending_ops: Vec::new(), pending_dead: Vec::new(), pending_positions: Vec::new(),
                        cancel_index: cancel_index::CancelIndex::new(), peep: super::frogdrop_col::knobs().peep,
                        stream: Stream::new(), next_q: 0, free_q: BTreeSet::new(), live: 0, peak: 0, bit: NO_BIT,
                        rec: Vec::new(), tof: 0, products: ProductOptions::default(), stage_words: false, staged_cmp_bits: 28, fresh_words: Vec::new(), conditional_slots: Default::default(), map_carries: Vec::new(), map_sums: Vec::new(), phase_folds: Vec::new(), ge_probes: Vec::new(), trial_mcxs: Vec::new(), signed_row_blocks: Vec::new(), map_conditional_tof: 0, next_bit: 10_000, rows: Vec::new(), peak_op: 0, allow_booth: true, allow_rec_free: false, defer_mode:0, defer_tape:Vec::new(),erase_boxes:Vec::new(),box_tape:Vec::new(),signed_batch_enabled:true,count_only:false,col_sig:(Vec::new(),Vec::new()),#[cfg(test)] op_sink:None,#[cfg(test)] ledger_sink:None,signed_recipes:Vec::new(),signed_tape:Vec::new() };
        b.bit = BitId(0);
        b
    }

    pub fn finish_stream(&mut self) -> Option<u64> {
        self.flush_dependency();
        self.stream.take().map(Stream::finish)
    }

    // ---------------------------------------------------------------- qubits
    pub fn alloc(&mut self) -> QubitId {
        let id = if let Some(&q) = self.free_q.iter().next() {
            self.free_q.remove(&q);
            q
        } else {
            self.next_q += 1;
            self.next_q - 1
        };
        self.live += 1;
        if self.live > self.peak {
            self.peak = self.live;
            self.peak_op = self.ops.len();
        }
        QubitId(id)
    }
    pub fn alloc_n(&mut self, n: usize) -> Vec<QubitId> {
        (0..n).map(|_| self.alloc()).collect()
    }
    /// Release a qubit that is |0> on every shot.
    pub fn free(&mut self, q: QubitId) {
        assert!(self.rec.is_empty() || self.allow_rec_free, "free inside a recording");
        assert!(self.free_q.insert(q.0), "double free q{}", q.0);
        self.live -= 1;
    }
    pub fn free_n(&mut self, qs: &[QubitId]) {
        for &q in qs {
            self.free(q);
        }
    }
    pub fn width(&self) -> u64 {
        self.next_q
    }

    // ---------------------------------------------------------------- registers
    pub fn declare_qubits(&mut self, reg: u64, qs: &[QubitId]) {
        self.raw(Op { kind: OperationType::Register, r_target: RegisterId(reg), ..Op::empty() });
        for &q in qs {
            self.raw(Op { kind: OperationType::AppendToRegister, q_target: q, r_target: RegisterId(reg),
                          ..Op::empty() });
        }
    }
    pub fn declare_bits(&mut self, reg: u64, n: usize) -> Vec<BitId> {
        self.raw(Op { kind: OperationType::Register, r_target: RegisterId(reg), ..Op::empty() });
        let bs: Vec<BitId> = (0..n).map(|i| BitId(1 + reg * 1000 + i as u64)).collect();
        for &b in &bs {
            self.raw(Op { kind: OperationType::AppendToRegister, c_target: b, r_target: RegisterId(reg),
                          ..Op::empty() });
        }
        bs
    }

    // ---------------------------------------------------------------- emission
    fn raw(&mut self, op: Op) {
        if self.count_only && !self.peep { return; }
        debug_assert!({ op.validate(); true });
        let _ = NO_REG;
        if !self.peep { self.emit_direct(op); return; }
        if let Some(k) = dependency_key(&op) {
            if self.pending_positions.len() >= 262144 { self.flush_dependency(); }
            if let Some(old) = self.cancel_index.observe(k) {
                let pos = self.pending_positions[old]; assert!(!self.pending_dead[pos]); self.pending_dead[pos] = true;
                if k.0 == 2 { self.tof -= 2; }
            } else {
                self.pending_positions.push(self.pending_ops.len()); self.pending_ops.push(op); self.pending_dead.push(false);
            }
        } else { self.flush_dependency(); self.emit_direct(op); }
    }
    // A boundary travels with its neighbors through recording, adjoint
    // playback and dependency cancellation. It never enters the gate stream.
    pub(super) fn ledger(&mut self, id: u32) {
        if diag_ledger_on() {
            self.g(G::Mark(NO_QUBIT, id));
            return;
        }
        #[cfg(test)]
        if self.ledger_sink.is_some() { self.g(G::Mark(NO_QUBIT, id)); }
        #[cfg(not(test))]
        let _ = id;
    }
    fn emit_direct(&mut self, op: Op) {
        #[cfg(test)]
        if op.kind == OperationType::Z && op.q_target == NO_QUBIT {
            (self.ledger_sink.as_mut().unwrap())(op.r_target.0 as u32);
            return;
        }
        if self.count_only { return; }
        #[cfg(test)]
        if let Some(sink) = &mut self.op_sink { sink(&op); return; }
        if let Some(stream) = &mut self.stream { stream.push(&op); } else { self.ops.push(op); }
    }
    /// Emit every pending peephole op (call before reading `ops` or finishing the stream).
    pub fn flush_dependency(&mut self) {
        if self.pending_ops.is_empty() && self.pending_positions.is_empty() { return; }
        let ops = std::mem::take(&mut self.pending_ops); let dead = std::mem::take(&mut self.pending_dead);
        assert_eq!(ops.len(), dead.len());
        for (op, drop) in ops.into_iter().zip(dead) { if !drop { self.emit_direct(op); } }
        self.pending_positions.clear(); self.cancel_index.reset();
    }
    /// An X that the peephole never cancels (the Fiat-Shamir nonce pair).
    pub fn x_barrier(&mut self, t: QubitId) {
        assert!(self.rec.is_empty());
        self.flush_dependency();
        self.emit_direct(Op { kind: OperationType::X, q_target: t, q_control1: NO_QUBIT, q_control2: NO_QUBIT, ..Op::empty() });
    }
    fn emit(&mut self, g: G, inverse: bool) {
        let e = |kind, t: QubitId, c1: QubitId, c2: QubitId| Op { kind, q_target: t, q_control1: c1, q_control2: c2,
                                                             ..Op::empty() };
        match g {
            G::SignedBatch(id,inv) => {self.emit_signed_batch(id,inv^inverse);},
            G::Mark(NO_QUBIT, id) => {
                if diag_ledger_on() {
                    self.flush_dependency();
                    diag_ledger_tick(id, self.tof, self.map_conditional_tof);
                    return;
                }
                #[cfg(test)]
                {
                    let op = Op { kind: OperationType::Z, r_target: RegisterId(id as u64), ..Op::empty() };
                    if self.pending_ops.is_empty() { self.emit_direct(op); }
                    else { self.pending_ops.push(op); self.pending_dead.push(false); }
                }
            }
            G::Mark(t,id) => { super::devsw_c::count_mark(id); self.flush_dependency(); self.emit_direct(Op { kind: OperationType::Z, q_target: t, r_target: RegisterId(id as u64), ..Op::empty() }); },
            G::DeferredErase(id,inv) => {self.emit_erasure(id,inv^inverse);},
            G::MapSum(id, inv, first) => {
                let row = self.map_sums[id as usize].clone();
                row.emit(self, inv, first, inverse);
            }
            G::PhaseFold(id, inv) => {
                let fold = self.phase_folds[id as usize].clone();
                fold.emit(self, inv ^ inverse);
            }
            G::MapCarry(id, close, inv, mask) => self.emit_map_carry(id, close ^ inverse, inv ^ inverse, mask),
            G::FreshWord(id, inv) => {
                let tape = std::mem::take(&mut self.fresh_words[id as usize].0);
                self.play(&tape, inv ^ inverse);
                self.fresh_words[id as usize].0 = tape;
            }
            G::GeProbe(id, close) => self.emit_ge_probe(id, close ^ inverse),
            G::TrialMcx(id, close) => self.emit_trial_mcx(id, close ^ inverse),
            G::SignedRowBlock(id, inv) => self.emit_signed_row_block(id, inv ^ inverse),
            G::RowAdd(id, inv) => { let row=self.rows[id as usize].clone(); super::row_add::emit(self,&row,inv ^ inverse); },
            G::X(t) => self.raw(e(OperationType::X, t, NO_QUBIT, NO_QUBIT)),
            G::Z(t) => self.raw(e(OperationType::Z, t, NO_QUBIT, NO_QUBIT)),
            G::Cx(c, t) => self.raw(e(OperationType::CX, t, c, NO_QUBIT)),
            G::Cz(a, b) => self.raw(e(OperationType::CZ, b, a, NO_QUBIT)),
            G::Swap(a, b) => self.raw(e(OperationType::Swap, b, a, NO_QUBIT)),
            G::Ccx(a, b, t) => {
                self.tof += 1;
                self.raw(e(OperationType::CCX, t, a, b))
            }
            G::XIf(t, c) => self.raw(Op { kind: OperationType::X, q_target: t, c_condition: c, ..Op::empty() }),
            G::ZIf(t, c) => self.raw(Op { kind: OperationType::Z, q_target: t, c_condition: c, ..Op::empty() }),
            G::AndC(a, b, t) | G::AndU(a, b, t) => {
                let compute = matches!(g, G::AndC(..)) != inverse;
                if compute {
                    self.tof += 1;
                    self.raw(e(OperationType::CCX, t, a, b));
                } else {
                    let m = self.bit;
                    self.raw(Op { kind: OperationType::Hmr, q_target: t, c_target: m, ..Op::empty() });
                    self.raw(Op { kind: OperationType::CZ, q_target: b, q_control1: a, c_condition: m,
                                  ..Op::empty() });
                }
            }
        }
    }
    /// Emit one gate (or record it if a recording is open).
    pub fn g(&mut self, g: G) {
        if let Some(r) = self.rec.last_mut() {
            r.push(g);
        } else {
            self.emit(g, false);
        }
    }
    pub fn begin(&mut self) {
        self.rec.push(Vec::new());
    }
    pub fn end(&mut self) -> Vec<G> {
        self.rec.pop().expect("no recording")
    }
    /// Emit a recording forward or as its inverse (into the enclosing recording if one is open).
    pub fn play(&mut self, r: &[G], inverse: bool) {
        if inverse {
            for &g in r.iter().rev() {
                let gi = match g {
                    G::AndC(a, b, t) => G::AndU(a, b, t),
                    G::AndU(a, b, t) => G::AndC(a, b, t),
                    G::RowAdd(id, inv) => G::RowAdd(id, !inv),
                    G::MapCarry(id, close, inv, mask) => G::MapCarry(id, !close, !inv, mask),
                    G::MapSum(id, inv, mask) => G::MapSum(id, !inv, mask),
                    G::PhaseFold(id, inv) => G::PhaseFold(id, !inv),
                    G::FreshWord(id, inv) => G::FreshWord(id, !inv),
                    G::GeProbe(id, close) => G::GeProbe(id, !close),
                    G::TrialMcx(id, close) => G::TrialMcx(id, !close),
                    G::SignedRowBlock(id, inv) => G::SignedRowBlock(id, !inv),
                    G::DeferredErase(id,inv)=>G::DeferredErase(id,!inv),
                    G::SignedBatch(id,inv)=>G::SignedBatch(id,!inv),
                    other => other,
                };
                self.g(gi);
            }
        } else {
            for &g in r {
                self.g(g);
            }
        }
    }

    pub fn deferred_forward(&mut self) { assert!(self.rec.is_empty()&&self.defer_tape.is_empty()&&self.box_tape.is_empty()&&self.signed_tape.is_empty()); self.defer_mode=1; }
    pub fn deferred_suspend(&mut self) { assert!(self.rec.is_empty()&&self.defer_mode==1); self.defer_mode=0; }
    pub fn deferred_inverse(&mut self) { assert!(self.rec.is_empty()); self.defer_mode=2; }
    pub fn deferred_finish(&mut self) { assert!(self.rec.is_empty()&&self.defer_tape.is_empty()&&self.box_tape.is_empty()&&self.signed_tape.is_empty()&&self.signed_recipe_live()==0); self.defer_mode=0; }
    pub fn deferred_erasure(&mut self,tag:u32,rec:Vec<G>,outputs:Vec<QubitId>) {
        assert!(!outputs.is_empty());
        assert_eq!(outputs.iter().copied().collect::<std::collections::BTreeSet<_>>().len(),outputs.len());
        let id=self.erase_boxes.len()as u32;self.erase_boxes.push(Some(ErasureBox{tag,rec,outputs}));self.g(G::DeferredErase(id,false));
    }
    fn erasure_key(&self,bx:&ErasureBox)->[u8;32] {
        use sha3::Digest;let mut h=sha3::Keccak256::new();
        let put=|h:&mut sha3::Keccak256,n:u64|Digest::update(h,n.to_le_bytes());
        put(&mut h,bx.tag as u64);put(&mut h,bx.outputs.len()as u64);for q in &bx.outputs{put(&mut h,q.0);}
        for g in &bx.rec{let v:Vec<u64>=match *g {
            G::X(a)=>vec![1,a.0],G::Z(a)=>vec![12,a.0],G::Cx(a,t)=>vec![2,a.0,t.0],G::Ccx(a,c,t)=>vec![3,a.0,c.0,t.0],
            G::Cz(a,c)=>vec![4,a.0,c.0],G::Swap(a,c)=>vec![5,a.0,c.0],
            G::AndC(a,c,t)=>vec![6,a.0,c.0,t.0],G::AndU(a,c,t)=>vec![7,a.0,c.0,t.0],
            G::XIf(a,c)=>vec![8,a.0,c.0],G::ZIf(a,c)=>vec![9,a.0,c.0],
            G::MapSum(..) | G::PhaseFold(..) => panic!("phase fold inside deferred erasure"),
            G::MapCarry(..) => panic!("map carry inside deferred erasure"),
            G::FreshWord(..) => panic!("fresh word inside deferred erasure"),
            G::GeProbe(..) => panic!("ge probe inside deferred erasure"),
            G::TrialMcx(..) => panic!("trial mcx inside deferred erasure"),
            G::SignedRowBlock(..) => panic!("signed row block inside deferred erasure"),
            G::DeferredErase(..)=>panic!("nested whole-erasure recipe"),
            G::SignedBatch(..)=>panic!("deferred signed batch in whole-erasure oracle"),
            G::Mark(a,id)=>vec![11,a.0,id as u64],
            G::RowAdd(id,inv)=>{let r=&self.rows[id as usize];let mut v=vec![10,u64::from(inv),r.g.0,r.c0.0,r.h.0,r.chunk as u64,u64::from(r.signed_binary),u64::from(r.mux.is_some()),r.mux.map_or(0,|m|m.sigma.0)];
                for qv in [&r.t,&r.s,&r.tail,&r.bank,&r.dirty]{v.push(qv.len()as u64);v.extend(qv.iter().map(|q|q.0));}v}
        };put(&mut h,v.len()as u64);for n in v{put(&mut h,n);}}
        h.finalize().into()
    }
    pub fn deferred_tape_boxes(&self)->usize{self.box_tape.len()}
    pub fn deferred_recipe_live(&self)->usize{self.erase_boxes.iter().filter(|v|v.is_some()).count()}
    fn emit_erasure(&mut self,id:u32,inverse:bool) {
        assert!(self.rec.is_empty());let bx=if self.defer_mode==0 {self.erase_boxes[id as usize].as_ref().expect("missing replayable erasure recipe").clone()}else{self.erase_boxes[id as usize].take().expect("deferred erasure recipe physically consumed twice")};
        if self.defer_mode==1 {
            assert!(!inverse);let masks=self.fresh_bits(bx.outputs.len());
            for(&q,&m)in bx.outputs.iter().zip(&masks){self.hmr_to(q,m);}
            let key=self.erasure_key(&bx);self.box_tape.push(DeferredBox{tag:bx.tag,outputs:bx.outputs.clone(),key,masks});
        } else if self.defer_mode==2 {
            assert!(inverse);let old=self.box_tape.pop().expect("missing forward whole-erasure mask");
            assert_eq!(old.tag,bx.tag);assert_eq!(old.outputs,bx.outputs);assert_eq!(old.key,self.erasure_key(&bx),"whole-erasure physical recipe changed");assert_eq!(old.masks.len(),bx.outputs.len());assert!(old.masks.iter().all(|m|m.0>=10_000&&m.0<self.next_bit),"persistent erasure mask outside reserved classical domain");
            let mode=self.defer_mode;self.defer_mode=0;self.play(&bx.rec,true);self.defer_mode=mode;
            for(&q,&m)in bx.outputs.iter().zip(&old.masks){self.z_if(q,m);}
        } else {self.play(&bx.rec,inverse);}
    }
    pub fn deferred_row_enter(&mut self,row:&super::row_add::Row,inverse:bool,nf:usize)->Option<(bool,Vec<BitId>)> {
        if nf==0||self.defer_mode==0 { return None; }
        assert!(self.rec.is_empty());
        if self.defer_mode==1 {
            // Reserve existing scratch slots before obtaining fresh persistent bits.
            let _scratch_reservation=self.fresh_bits(2);
            let masks=self.fresh_bits(nf);
            self.defer_tape.push(DeferredRow{row:row.clone(),inverse,masks:masks.clone()});
            Some((true,masks))
        } else {
            let old=self.defer_tape.pop().expect("inverse row without forward occurrence");
            assert_eq!(old.row,*row,"physical row geometry does not match tape");
            assert_ne!(old.inverse,inverse,"direction did not reverse");
            assert_eq!(old.masks.len(),nf);
            Some((false,old.masks))
        }
    }
    pub fn deferred_tape_rows(&self)->usize { self.defer_tape.len() }
    pub fn wb_defer_mode(&self)->u8{self.defer_mode}
    pub(super)fn signed_batch_admitted(&self)->bool{self.allow_booth&&self.signed_batch_enabled&&self.defer_mode!=0}
    pub(super)fn signed_batch(&mut self,r:super::signed_batch_frame::Recipe){let id=self.signed_recipes.len()as u32;self.signed_recipes.push(Some(r));self.g(G::SignedBatch(id,false));}
    fn emit_signed_batch(&mut self,id:u32,direction:bool){assert!(self.rec.is_empty()&&self.defer_mode!=0);let r=self.signed_recipes[id as usize].take().expect("signed batch physical recipe reused");if self.defer_mode==1{let m=super::signed_batch_frame::forward(self,&r,direction);self.signed_tape.push(m);}else{assert_eq!(self.defer_mode,2);let m=self.signed_tape.pop().expect("signed I without exact F masks");super::signed_batch_frame::inverse(self,&r,direction,m);}}
    pub fn signed_batch_tape_len(&self)->usize{self.signed_tape.len()}
    pub(super)fn signed_recipe_live(&self)->usize{self.signed_recipes.iter().filter(|r|r.is_some()).count()}
    pub fn deferred_inverse_active(&self)->bool {self.defer_mode==2}
    /// classical bit ids in use (all are below this)
    pub fn bits_end(&self) -> u64 { self.next_bit + 2 }
    /// Ordinary word producers restore all inputs and borrowed scratch.
    /// Each output must be independent of the payload changed by T1/T2.
    /// For the private trial the same rule applies to the *whole* producer.
    /// Its individual steps may also change the two private remainders:
    /// these are measured separately before the pruned cleanup starts.
    pub(super) fn end_fresh_word(&mut self, out: &[QubitId]) -> Vec<G> {
        if !self.stage_words { return self.end_carry_pair(); }
        let tape = self.end();
        let id = self.fresh_words.len() as u32;
        self.fresh_words.push((tape, out.to_vec()));
        vec![G::FreshWord(id, false)]
    }

    /// A selected slot is clean before the producer. Off its arm
    /// the same wire is data and must survive the measurement.
    pub(super) fn end_split_word(
        &mut self, out: &[QubitId], slots: &[(QubitId, QubitId)],
    ) -> Vec<G> {
        assert!(self.stage_words && !out.is_empty());
        let id = self.fresh_words.len() as u32;
        self.conditional_slots.insert(id, slots.to_vec());
        self.end_fresh_word(out)
    }

    /// At a trial boundary the remainders have already been measured.
    /// Keep their original opening on the dual traversal. Only the
    /// unconsumed low bits still need a mask at this later location.
    pub(super) fn close_after_trial(&mut self, producer: &[G], low: &[QubitId]) {
        self.begin();
        self.play(producer, false);
        let remaining = self.end_fresh_word(low);
        self.play(&remaining, true);
    }

    /// Outward cleanup of a private division needs only the digit.
    /// The dual executes the whole division and corrects the digit at
    /// once. A subtraction without a digit can be dropped completely
    /// in the outward cleanup because its destination was measured.
    pub(super) fn end_trial_step(&mut self, outputs: &[QubitId]) {
        let step = self.end_fresh_word(outputs);
        self.play(&step, false);
    }

    /// Test noninterference with a changed loan at the logical gate
    /// boundary. A macro's explicit dirty scratch is restored and never
    /// contributes to its outputs. Ordinary operands, including clean
    /// work and every input of a measured predicate, must be disjoint.
    fn avoids_loan(&self, g: G, loan: &[bool]) -> bool {
        let ok = |q: QubitId| !loan[q.0 as usize];
        let all = |v: &[QubitId]| v.iter().copied().all(ok);
        match g {
            G::X(t) | G::Z(t) | G::XIf(t, _) | G::ZIf(t, _) => ok(t),
            G::Cx(a, t) | G::Cz(a, t) | G::Swap(a, t) => ok(a) && ok(t),
            G::Ccx(a, b, t) | G::AndC(a, b, t) | G::AndU(a, b, t) => ok(a) && ok(b) && ok(t),
            G::MapCarry(id, ..) => {
                let c = &self.map_carries[id as usize];
                ok(c.incoming) && c.enable.is_none_or(ok) && all(&c.target) && all(&c.source) && all(&c.bank)
            }
            G::GeProbe(id, _) => {
                let p = &self.ge_probes[id as usize];
                ok(p.out) && ok(p.c0) && p.gate.is_none_or(ok) && all(&p.a) && all(&p.d) && all(&p.pool)
            }
            G::TrialMcx(id, _) => {
                let p = &self.trial_mcxs[id as usize];
                ok(p.out) && all(&p.ctrl) && all(&p.pool)
            }
            G::SignedRowBlock(id, _) => {
                let r = &self.signed_row_blocks[id as usize];
                ok(r.p) && ok(r.tmp) && all(&r.x) && all(&r.a) && all(&r.pool)
            }
            G::RowAdd(id, _) => {
                let r = &self.rows[id as usize];
                ok(r.g) && ok(r.c0) && ok(r.h) && r.mux.is_none_or(|m| ok(m.sigma))
                    && all(&r.s) && all(&r.t) && all(&r.tail) && all(&r.bank)
            }
            // By the end_fresh_word contract, this opaque subroutine
            // changes only its outputs, independently of the loan.
            G::FreshWord(id, _) => all(&self.fresh_words[id as usize].1)
                && self.conditional_slots.get(&id).is_none_or(|slots| slots.iter().all(|&(g,q)| ok(g) && ok(q))),
            _ => false,
        }
    }

    /// Pair a recorded computation with its exact adjoint around a
    /// diagonal phase. For full pairing all inputs, including dirty
    /// scratch, must match. With words_only, changed scratch is allowed
    /// only for independently reconstructed word outputs.
    /// Each fresh predicate gets a separate measurement even when
    /// the same column appears more than once in the tape.
    pub(super) fn play_staged_pair(&mut self, words_only: bool) -> (Vec<G>, Vec<BitId>, bool) {
        self.play_product_pair(words_only, &[])
    }

    pub(super) fn play_product_pair(&mut self, words_only: bool, changed: &[QubitId])
        -> (Vec<G>, Vec<BitId>, bool)
    {
        // A producer can itself contain a compute, a read-only use,
        // and an expensive cleanup. Expose that cleanup to this pair,
        // but keep a whole-word eraser opaque. Its dual has no partner
        // for any additional measurements inside it.
        if super::lehmer_pl::staged_v4() {
            let outer = self.end();
            let mut loan = vec![false; self.next_q as usize];
            for q in changed { loan[q.0 as usize] = true; }
            self.begin();
            for g in outer {
                if let G::FreshWord(id, false) = g {
                    let tape = &self.fresh_words[id as usize].0;
                    if tape.iter().any(|g| matches!(g, G::FreshWord(_, true))) {
                        for pos in 0..tape.len() {
                            let nested = self.fresh_words[id as usize].0[pos];
                            self.expose_producer(nested, &loan);
                        }
                        continue;
                    }
                }
                self.expose_producer(g, &loan);
            }
        }
        let mut gates = if words_only { self.end() } else { self.end_carry_pair() };
        // A column and its inverse can both occur before the product.
        // Bind masks per occurrence, only after opaque words are settled.
        for g in &mut gates {
            if let G::MapSum(id, _, first) = g {
                assert_eq!(*first, NO_BIT);
                *first = BitId(self.next_bit);
                self.next_bit += self.map_sums[*id as usize].width() as u64 - 1;
            }
        }
        assert!(!self.is_recording());
        let mut masks = Vec::new();
        for &g in &gates {
            if let G::FreshWord(id, true) = g {
                let out = self.fresh_words[id as usize].1.clone();
                let bits = self.fresh_bits(out.len());
                for (&q, &m) in out.iter().zip(&bits) { self.hmr_to(q, m); }
                masks.extend(bits);
                if let Some(slots) = self.conditional_slots.get(&id).cloned() {
                    // The first measurement has returned out[0] to zero.
                    // Swap the selected bit into it and leave the other
                    // arms exactly as they were.
                    for (gate, q) in slots {
                        self.cswap(gate, q, out[0]);
                        let mask = self.fresh_bits(1)[0];
                        self.hmr_to(out[0], mask);
                        masks.push(mask);
                    }
                }
            } else if let Some(q) = self.closed_predicate(g).filter(|_| !words_only) {
                let mask = BitId(self.next_bit);
                self.next_bit += 1;
                self.hmr_to(q, mask);
                masks.push(mask);
            } else {
                self.emit(g, false);
            }
        }
        if std::env::var_os("LEHMER_PROF").is_some() { eprintln!("STAGED paired predicates={}", masks.len()); }
        (gates, masks, words_only)
    }

    // V4 already pairs the outer predicates. A newly exposed producer
    // must be disjoint from the changing payload at every ordinary gate.
    // Keep the entire inverse opaque so a whole-word erasure remains
    // paired with exactly one complete reconstruction.
    fn expose_producer(&mut self, g: G, loan: &[bool]) {
        if self.products.loans {
            if let G::FreshWord(id, false) = g {
                let tape = &self.fresh_words[id as usize].0;
                if tape.iter().all(|&op| self.avoids_loan(op, loan)) {
                    self.rec.last_mut().unwrap().extend_from_slice(tape);
                    return;
                }
            }
        }
        self.g(g);
    }

    fn closed_predicate(&self, g: G) -> Option<QubitId> {
        match g {
            G::GeProbe(id, true) => Some(self.ge_probes[id as usize].out),
            G::TrialMcx(id, true) => Some(self.trial_mcxs[id as usize].out),
            _ => None,
        }
    }

    pub(super) fn undo_staged_pair(&mut self, (gates, mut masks, words_only): (Vec<G>, Vec<BitId>, bool)) {
        assert!(!self.is_recording());
        if masks.is_empty() && !gates.iter().any(|g| matches!(g, G::MapSum(..))) {
            self.play(&gates, true);
            return;
        }
        for &g in gates.iter().rev() {
            self.emit(g, true);
            if let G::FreshWord(id, true) = g {
                let out = self.fresh_words[id as usize].1.clone();
                if let Some(slots) = self.conditional_slots.get(&id).cloned() {
                    for (gate, q) in slots.into_iter().rev() {
                        self.raw(Op { kind: OperationType::CZ, q_target: q, q_control1: gate,
                            c_condition: masks.pop().unwrap(), ..Op::empty() });
                    }
                }
                for q in out.into_iter().rev() { self.z_if(q, masks.pop().unwrap()); }
            } else if let Some(q) = self.closed_predicate(g).filter(|_| !words_only) {
                self.z_if(q, masks.pop().unwrap());
            }
        }
        assert!(masks.is_empty());
    }

    pub(super) fn map_sum(&mut self, row: super::pointadd_frogdrop::MapSum) {
        let id = self.map_sums.len() as u32;
        self.map_sums.push(row);
        self.g(G::MapSum(id, false, NO_BIT));
    }

    pub(super) fn phase_fold(&mut self, fold: super::pointadd_frogdrop::PhaseFold) {
        assert!(self.is_recording());
        let id = self.phase_folds.len() as u32;
        self.phase_folds.push(fold);
        self.g(G::PhaseFold(id, false));
    }

    pub(super) fn open_map_carry(
        &mut self, target: &[QubitId], source: &[QubitId], incoming: QubitId,
        enable: Option<QubitId>, bank: &[QubitId],
    ) -> u32 {
        let id = self.map_carries.len() as u32;
        self.map_carries.push(MapCarry {
            target: target.to_vec(), source: source.to_vec(), incoming, enable, bank: bank.to_vec(),
        });
        self.g(G::MapCarry(id, false, false, NO_BIT));
        id
    }

    pub(super) fn close_map_carry(&mut self, id: u32) {
        self.g(G::MapCarry(id, true, false, NO_BIT));
    }

    /// End a compute / read-only use / uncompute recording. Each close
    /// saves a private measurement until the matching inverse open. This
    /// requires the very same recording on both sides, with all its live
    /// inputs and outputs unchanged by the intervening copy.
    pub(super) fn end_carry_pair(&mut self) -> Vec<G> {
        let mut gates = self.end();
        for gate in &mut gates {
            if let G::MapCarry(_, true, _, mask) = gate {
                if *mask == NO_BIT {
                    *mask = BitId(self.next_bit);
                    self.next_bit += 1;
                }
            }
        }
        gates
    }

    fn emit_map_carry(&mut self, id: u32, close: bool, inverse: bool, mask: BitId) {
        let block = self.map_carries[id as usize].clone();
        let MapCarry { target, source, incoming, enable, bank } = &block;
        let (&flag, work) = bank.split_first().unwrap();
        // When disabled, leave the target untouched. The carry of the
        // hypothetical addition still exists and needs its phase repair.
        let complement = |b: &mut B| {
            for &q in target {
                if let Some(g) = enable { b.cx(*g, q); } else { b.x(q); }
            }
        };
        if !close {
            // Complement only enabled lanes for inverse subtraction.
            if inverse { complement(self); }
            if let Some(g) = enable {
                super::row_add::block(self, *g, target, source, *incoming, Some(flag), work);
            } else {
                super::row_add::signed_block(self, target, source, *incoming, Some(flag), work);
            }
            if inverse { complement(self); }
            // Reverse borrow is the forward carry, including on disabled
            // lanes where both operations evaluate the same virtual sum.
            if mask != NO_BIT { self.z_if(flag, mask); }
        } else if mask != NO_BIT {
            self.hmr_to(flag, mask);
        } else {
            // Sum carry = [post < source + incoming]. For a subtraction,
            // borrow = [post + source + incoming >= 2^n]. The comparator
            // restores its operands and the HMR mask is distinct from AndU.
            self.row_measure(flag);
            self.row_condition(true);
            if !inverse { complement(self); }
            let start = self.tof;
            super::row_add::cmp_phase(self, target, source, *incoming, work);
            self.map_conditional_tof += self.tof - start;
            if !inverse { complement(self); }
            self.row_condition(false);
        }
    }

    pub fn row_add(&mut self,row:super::row_add::Row){let id=self.rows.len()as u32;self.rows.push(row);self.g(G::RowAdd(id,false));}
    pub(super) fn record_ge_probe(
        &mut self, a: &[QubitId], d: &[QubitId], out: QubitId, gate: Option<QubitId>,
        c0: QubitId, pool: &[QubitId], dirty: &[QubitId],
    ) {
        let id = self.ge_probes.len() as u32;
        self.ge_probes.push(GeProbeRec {
            a: a.to_vec(), d: d.to_vec(), out, gate, c0, pool: pool.to_vec(), dirty: dirty.to_vec(),
        });
        self.g(G::GeProbe(id, false));
    }
    fn emit_ge_probe(&mut self, id: u32, close: bool) {
        let rec = self.ge_probes[id as usize].clone();
        if !close {
            super::lehmer_inv::ge_probe_pool(self, &rec.a, &rec.d, rec.out, rec.gate, rec.c0, &rec.pool, &rec.dirty);
        } else {
            super::lehmer_inv::ge_probe_pool_mbu_uncomp(self, &rec.a, &rec.d, rec.out, rec.gate, rec.c0, &rec.pool, &rec.dirty);
        }
    }
    pub(super) fn record_trial_mcx(
        &mut self, ctrl: &[QubitId], out: QubitId, pool: &[QubitId], dirty: &[QubitId],
    ) {
        let id = self.trial_mcxs.len() as u32;
        self.trial_mcxs.push(TrialMcxRec {
            ctrl: ctrl.to_vec(), out, pool: pool.to_vec(), dirty: dirty.to_vec(),
        });
        self.g(G::TrialMcx(id, false));
    }
    fn emit_trial_mcx(&mut self, id: u32, close: bool) {
        let rec = self.trial_mcxs[id as usize].clone();
        if !close {
            super::lehmer_inv::trial_mcx(self, &rec.ctrl, rec.out, &rec.pool, &rec.dirty);
        } else {
            super::lehmer_inv::trial_mcx_mbu_uncomp(self, &rec.ctrl, rec.out, &rec.pool, &rec.dirty);
        }
    }
    pub(super) fn record_signed_row_block(
        &mut self, x: &[QubitId], a: &[QubitId], top: usize, k: usize, tail: usize, g: usize,
        c_mbu: usize, p: QubitId, tmp: QubitId, pool: &[QubitId], dirty: &[QubitId],
    ) {
        let id = self.signed_row_blocks.len() as u32;
        self.signed_row_blocks.push(SignedRowBlockRec {
            x: x.to_vec(), a: a.to_vec(), top, k, tail, g, c_mbu, p, tmp, pool: pool.to_vec(), dirty: dirty.to_vec(),
        });
        self.g(G::SignedRowBlock(id, false));
    }
    fn emit_signed_row_block(&mut self, id: u32, inverse: bool) {
        let rec = self.signed_row_blocks[id as usize].clone();
        super::lehmer_inv::emit_signed_row_block_mbu(
            self, &rec.x, &rec.a, rec.top, rec.k, rec.tail, rec.g, rec.c_mbu,
            rec.p, rec.tmp, &rec.pool, &rec.dirty, inverse,
        );
    }
    pub fn row_measure(&mut self,q:QubitId){self.raw(Op{kind:OperationType::Hmr,q_target:q,c_target:BitId(self.next_bit),..Op::empty()});}
    pub fn row_condition(&mut self,push:bool){self.raw(Op{kind:if push{OperationType::PushCondition}else{OperationType::PopCondition},c_condition:if push{BitId(self.next_bit)}else{NO_BIT},..Op::empty()});}
    // Slot0 keeps the enclosing boundary mask. Slot1 is reserved for nested
    // source-copy HMR; AndU's bit0 is separate from both row slots.
    pub fn row_measure_slot(&mut self,q:QubitId,slot:u64){assert!(slot<2);self.raw(Op{kind:OperationType::Hmr,q_target:q,c_target:BitId(self.next_bit+slot),..Op::empty()});}
    pub fn row_condition_slot(&mut self,push:bool,slot:u64){assert!(slot<2);self.raw(Op{kind:if push{OperationType::PushCondition}else{OperationType::PopCondition},c_condition:if push{BitId(self.next_bit+slot)}else{NO_BIT},..Op::empty()});}
    // ---------------------------------------------------------------- gate helpers
    pub fn x(&mut self, t: QubitId) {
        self.g(G::X(t));
    }
    pub fn z(&mut self, t: QubitId) {
        self.g(G::Z(t));
    }
    pub fn cx(&mut self, c: QubitId, t: QubitId) {
        self.g(G::Cx(c, t));
    }
    pub fn ccx(&mut self, a: QubitId, b: QubitId, t: QubitId) {
        self.g(G::Ccx(a, b, t));
    }
    pub fn cz(&mut self, a: QubitId, b: QubitId) {
        self.g(G::Cz(a, b));
    }
    pub fn swap(&mut self, a: QubitId, b: QubitId) {
        self.g(G::Swap(a, b));
    }
    /// census marker (see G::Mark); only emitted when devsw_c::mark() is on
    pub fn mark(&mut self, t: QubitId, id: u32) { if super::devsw_c::mark() { self.g(G::Mark(t, id)); } }
    pub fn and_c(&mut self, a: QubitId, b: QubitId, t: QubitId) {
        self.g(G::AndC(a, b, t));
    }
    pub fn and_u(&mut self, a: QubitId, b: QubitId, t: QubitId) {
        self.g(G::AndU(a, b, t));
    }
    pub fn x_if(&mut self, t: QubitId, c: BitId) {
        self.g(G::XIf(t, c));
    }
    pub fn z_if(&mut self, t: QubitId, c: BitId) {
        self.g(G::ZIf(t, c));
    }
    pub(super) fn is_recording(&self) -> bool { !self.rec.is_empty() }
    /// X-basis measurement of q into classical bit c (q -> |0>). Not invertible; never inside a recording.
    pub fn hmr_to(&mut self, q: QubitId, c: BitId) {
        assert!(self.rec.is_empty());
        self.raw(Op { kind: OperationType::Hmr, q_target: q, c_condition: NO_BIT, c_target: c, ..Op::empty() });
    }
    /// Take a specific free qubit back out of the pool.
    pub fn acquire(&mut self, q: QubitId) {
        assert!(self.free_q.remove(&q.0), "acquire of a busy qubit q{}", q.0);
        self.live += 1;
        if self.live > self.peak {
            self.peak = self.live;
            self.peak_op = self.ops.len();
        }
    }
    pub fn fresh_bits(&mut self, n: usize) -> Vec<BitId> {
        let v: Vec<BitId> = (0..n).map(|i| BitId(self.next_bit + i as u64)).collect();
        self.next_bit += n as u64;
        v
    }
    /// Emit a recording controlled on `c`: every gate gets the extra control, except AND compute/uncompute pairs
    /// (their target is clean on both sides whatever happens in between). `tmp` = clean helper not in `r`.
    pub fn play_ctrl(&mut self, r: &[G], c: QubitId, tmp: QubitId) {
        for &g in r {
            match g {
                G::RowAdd(id,inv) => {
                    let mut row=self.rows[id as usize].clone();
                    assert!(!row.signed_binary,"outer-control replay must use allow_booth=false fallback");
                    assert!(!row.bank.contains(&tmp)&&!row.t.contains(&tmp)&&!row.s.contains(&tmp)&&!row.tail.contains(&tmp)&&tmp!=row.c0&&tmp!=row.h&&row.mux.is_none_or(|m|m.sigma!=tmp));
                    let oldg=row.g;self.and_c(c,oldg,tmp);row.g=tmp;
                    let newid=self.rows.len()as u32;self.rows.push(row);self.g(G::RowAdd(newid,inv));
                    self.and_u(c,oldg,tmp);
                },
                G::X(t) => self.cx(c, t),
                G::Cx(a, t) => self.ccx(c, a, t),
                G::Ccx(a, b2, t) => {
                    self.and_c(c, a, tmp);
                    self.ccx(tmp, b2, t);
                    self.and_u(c, a, tmp);
                }
                G::Swap(a, b2) => self.cswap(c, a, b2),
                G::AndC(..) | G::AndU(..) | G::Mark(..) => self.g(g),
                other => panic!("play_ctrl: unsupported gate {:?}", other),
            }
        }
    }
    /// play_ctrl with the AND pairs controlled too (AND compute and uncompute both become controlled Toffolis):
    /// exact identity on control-0 shots whatever the recording's AND nesting.
    pub fn play_ctrl_full(&mut self, r: &[G], c: QubitId, tmp: QubitId) {
        for &g in r {
            match g {
                G::RowAdd(id,inv) => {
                    let mut row=self.rows[id as usize].clone();
                    assert!(!row.signed_binary,"outer-control replay must use allow_booth=false fallback");
                    assert!(!row.bank.contains(&tmp)&&!row.t.contains(&tmp)&&!row.s.contains(&tmp)&&!row.tail.contains(&tmp)&&tmp!=row.c0&&tmp!=row.h&&row.mux.is_none_or(|m|m.sigma!=tmp));
                    let oldg=row.g;self.and_c(c,oldg,tmp);row.g=tmp;
                    let newid=self.rows.len()as u32;self.rows.push(row);self.g(G::RowAdd(newid,inv));
                    self.and_u(c,oldg,tmp);
                },
                G::X(t) => self.cx(c, t),
                G::Cx(a, t) => self.ccx(c, a, t),
                G::Ccx(a, b2, t) | G::AndC(a, b2, t) | G::AndU(a, b2, t) => {
                    self.and_c(c, a, tmp);
                    self.ccx(tmp, b2, t);
                    self.and_u(c, a, tmp);
                }
                G::Swap(a, b2) => self.cswap(c, a, b2),
                G::Mark(..) => self.g(g),
                other => panic!("play_ctrl_full: unsupported gate {:?}", other),
            }
        }
    }
    /// Controlled swap (Fredkin), 1 Toffoli.
    pub fn cswap(&mut self, c: QubitId, a: QubitId, b: QubitId) {
        self.cx(b, a);
        self.ccx(c, a, b);
        self.cx(b, a);
    }
}

fn dependency_key(o: &Op) -> Option<(u8, u64, u64, u64)> {
    if o.c_condition != NO_BIT || o.c_target != NO_BIT || o.r_target != NO_REG { return None; }
    match o.kind {
        OperationType::X => Some((0, o.q_target.0, NO_QUBIT.0, NO_QUBIT.0)),
        OperationType::CX => Some((1, o.q_target.0, o.q_control1.0, NO_QUBIT.0)),
        OperationType::CCX => Some((2, o.q_target.0, o.q_control1.0.min(o.q_control2.0), o.q_control1.0.max(o.q_control2.0))),
        _ => None,
    }
}
