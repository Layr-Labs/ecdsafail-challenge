//! Zero-dependency reversible-IR peephole optimizer. This file is also the complete
//! single-file export: no crate-local imports, generated includes, or dependencies.
//!
//! All physical qubit IDs in 0..max_qubits must already exist. Borrowing does not
//! allocate a wire. No initial zero state is assumed. Inactive operand fields must
//! be NO_ID for a unitary to be rewritten; annotated/malformed operations are fences.
//! Metadata, classical operations, Push/Pop and R/Hmr are copied field-for-field.
//! A condition change also flushes the windows. Use window=256 for Phase 4.
use std::collections::{BTreeSet, VecDeque};

pub const NO_ID: u64 = u64::MAX;

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpKind {
    Neg=0, Register=1, AppendToRegister=2, BitInvert=3, BitStore0=4,
    BitStore1=5, X=6, Z=7, CX=8, CZ=9, Swap=10, R=11, Hmr=12,
    CCX=13, CCZ=14, PushCondition=15, PopCondition=16, DebugPrint=17,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamOp {
    pub kind: u8,
    pub q_control2: u64,
    pub q_control1: u64,
    pub q_target: u64,
    pub c_target: u64,
    pub c_condition: u64,
    pub r_target: u64,
}
impl StreamOp {
    pub const fn new(kind: OpKind) -> Self {
        Self { kind:kind as u8, q_control2:NO_ID, q_control1:NO_ID,
            q_target:NO_ID, c_target:NO_ID, c_condition:NO_ID, r_target:NO_ID }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PeepStats {
    pub input_ops: usize,
    pub output_ops: usize,
    pub input_ccx: usize,
    pub output_ccx: usize,
    pub fence_ops: usize,
    pub uniform_blocks: usize,
    pub cancelled_pairs: usize,
    pub phase_rewrites: usize,
    pub swap_rewrites: usize,
    pub product_fusions: usize,
    pub dirty_groups: usize,
    pub dirty_ccx_saved: usize,
    pub peak_pending_ops: usize,
    pub effective_window: usize,
}

fn unitary_kind(kind:u8) -> bool { matches!(kind,0|6|7|8|9|10|13|14) }
fn wire_count(kind:u8) -> usize {
    match kind {0=>0,6|7=>1,8|9|10=>2,13|14=>3,_=>0}
}
fn wires(g:StreamOp) -> [u64;3] {
    match wire_count(g.kind) {
        1=>[g.q_target,NO_ID,NO_ID],
        2=>[g.q_control1,g.q_target,NO_ID],
        3=>[g.q_control2,g.q_control1,g.q_target],
        _=>[NO_ID;3],
    }
}
fn eligible(g:StreamOp,max_qubits:usize) -> bool {
    if !unitary_kind(g.kind) || g.c_target!=NO_ID || g.r_target!=NO_ID { return false; }
    let count=wire_count(g.kind);
    if count<3 && g.q_control2!=NO_ID || count<2 && g.q_control1!=NO_ID || count==0 && g.q_target!=NO_ID { return false; }
    let ids=wires(g);
    for i in 0..count {
        if ids[i]==NO_ID || (ids[i] as u128)>=max_qubits as u128 { return false; }
        if ids[..i].contains(&ids[i]) { return false; }
    }
    true
}
fn reads(g:StreamOp,w:u64)->bool {
    match g.kind {
        7=>g.q_target==w,
        8=>g.q_control1==w,
        9|10=>g.q_control1==w || g.q_target==w,
        13=>g.q_control1==w || g.q_control2==w,
        14=>wires(g).contains(&w),
        _=>false,
    }
}
fn writes(g:StreamOp)->[u64;2] {
    match g.kind {6|8|13=>[g.q_target,NO_ID],10=>[g.q_control1,g.q_target],_=>[NO_ID;2]}
}
fn commute(a:StreamOp,b:StreamOp)->bool {
    a.c_condition==b.c_condition
        && !writes(a).iter().any(|&w|w!=NO_ID && reads(b,w))
        && !writes(b).iter().any(|&w|w!=NO_ID && reads(a,w))
}
fn same(a:StreamOp,b:StreamOp)->bool {
    if a.kind!=b.kind || a.c_condition!=b.c_condition { return false; }
    match a.kind {
        0=>true,
        6|7|8=>a.q_target==b.q_target && a.q_control1==b.q_control1,
        9|10|14=>{let mut x=wires(a);let mut y=wires(b);x.sort_unstable();y.sort_unstable();x==y},
        13=>a.q_target==b.q_target &&
            (a.q_control1==b.q_control1 && a.q_control2==b.q_control2 ||
             a.q_control1==b.q_control2 && a.q_control2==b.q_control1),
        _=>false,
    }
}
fn make(kind:OpKind,c2:u64,c1:u64,t:u64,condition:u64)->StreamOp {
    StreamOp {q_control2:c2,q_control1:c1,q_target:t,c_condition:condition,..StreamOp::new(kind)}
}
fn phase_product(mut ids:Vec<u64>,condition:u64)->Option<StreamOp> {
    ids.sort_unstable();ids.dedup(); // Boolean x*x=x, not XOR cancellation.
    Some(match ids.as_slice() {
        []=>make(OpKind::Neg,NO_ID,NO_ID,NO_ID,condition),
        [a]=>make(OpKind::Z,NO_ID,NO_ID,*a,condition),
        [a,b]=>make(OpKind::CZ,NO_ID,*a,*b,condition),
        [a,b,c]=>make(OpKind::CCZ,*a,*b,*c,condition),
        _=>return None,
    })
}
fn shared(a:StreamOp,b:StreamOp)->bool {
    a.kind==13 && b.kind==13 &&
        (a.q_control1==b.q_control1 && a.q_control2==b.q_control2 ||
         a.q_control1==b.q_control2 && a.q_control2==b.q_control1)
}

struct Engine {
    local:VecDeque<StreamOp>,
    products:VecDeque<StreamOp>,
    output:Vec<StreamOp>,
    max_qubits:usize,
    window:usize,
    stats:PeepStats,
}
impl Engine {
    fn peak(&mut self) {
        self.stats.peak_pending_ops=self.stats.peak_pending_ops.max(self.local.len()+self.products.len());
    }
    fn emit(&mut self,g:StreamOp) {
        self.stats.output_ccx+=usize::from(g.kind==13);
        self.output.push(g);
    }
    fn product_step(&mut self) {
        let first=self.products[0];
        if first.kind==13 {
            let mut selected=Vec::new();
            let mut crossed=Vec::new();
            for (i,&g) in self.products.iter().enumerate() {
                if writes(g).iter().any(|&w|w!=NO_ID && (w==first.q_control1 || w==first.q_control2)) { break; }
                if shared(first,g) {
                    if crossed.iter().any(|&h|!commute(g,h)) { break; }
                    selected.push(i);
                } else { crossed.push(g); }
            }
            if selected.len()>=3 {
                let last=*selected.last().unwrap();
                let used:BTreeSet<_>=self.products.iter().take(last+1)
                    .flat_map(|&g|wires(g)).filter(|&w|w!=NO_ID).collect();
                // The first gap is at most used.len(); no allocation proportional to
                // max_qubits, and no scanning an enormous sparse ID range.
                let candidate=(0..self.max_qubits.min(used.len().saturating_add(1)))
                    .map(|w|w as u64).find(|w|!used.contains(w));
                if let Some(d)=candidate {
                    let targets:Vec<_>=selected.iter().map(|&i|self.products[i].q_target).collect();
                    let compute=make(OpKind::CCX,first.q_control2,first.q_control1,d,first.c_condition);
                    self.emit(compute);
                    for &t in &targets {self.emit(make(OpKind::CX,NO_ID,d,t,first.c_condition));}
                    self.emit(compute);
                    for &t in &targets {self.emit(make(OpKind::CX,NO_ID,d,t,first.c_condition));}
                    let mut selected=selected.into_iter().peekable();
                    for i in 0..=last {
                        let g=self.products.pop_front().unwrap();
                        if selected.peek()==Some(&i) {selected.next();} else {self.emit(g);}
                    }
                    self.stats.dirty_groups+=1;
                    self.stats.dirty_ccx_saved+=targets.len()-2;
                    return;
                }
            }
        }
        let g=self.products.pop_front().unwrap();
        self.emit(g);
    }
    fn product_push(&mut self,g:StreamOp) {
        self.products.push_back(g);self.peak();
        while self.products.len()>self.window {self.product_step();}
    }
    fn local_push(&mut self,g:StreamOp) {
        // All supported unitary opcodes are exact involutions, including Neg.
        for i in (0..self.local.len()).rev() {
            let h=self.local[i];
            if same(h,g) {self.local.remove(i);self.stats.cancelled_pairs+=1;return;}
            if !commute(h,g) {break;}
        }
        self.local.push_back(g);self.peak();
        loop {
            let n=self.local.len();
            if n<3 {break;}
            let (a,b,c)=(self.local[n-3],self.local[n-2],self.local[n-1]);
            if !same(a,c) {break;}
            if a.kind==10 {
                // S U S = U with the swapped wire labels, including phase gates.
                let rename=|w|if w==a.q_control1 {a.q_target} else if w==a.q_target {a.q_control1} else {w};
                let mut mapped=b;
                mapped.q_control2=rename(mapped.q_control2);
                mapped.q_control1=rename(mapped.q_control1);
                mapped.q_target=rename(mapped.q_target);
                self.local.truncate(n-3);self.local.push_back(mapped);
                self.stats.swap_rewrites+=1;continue;
            }
            if a.kind==13 && b.kind==8 && b.q_control1==a.q_target
                && b.q_target!=a.q_control1 && b.q_target!=a.q_control2 {
                self.local.truncate(n-3);self.local.push_back(b);
                self.local.push_back(make(OpKind::CCX,a.q_control2,a.q_control1,b.q_target,a.c_condition));
                self.stats.product_fusions+=1;continue;
            }
            if matches!(a.kind,6|8|13) && matches!(b.kind,7|9|14) {
                let ids:Vec<_>=wires(b).into_iter().filter(|&w|w!=NO_ID).collect();
                if ids.contains(&a.q_target) {
                    let mut correction:Vec<_>=ids.into_iter().filter(|&w|w!=a.q_target).collect();
                    if a.kind==8 || a.kind==13 {correction.push(a.q_control1);}
                    if a.kind==13 {correction.push(a.q_control2);}
                    if let Some(extra)=phase_product(correction,a.c_condition) {
                        self.local.truncate(n-3);self.local.push_back(b);self.local.push_back(extra);
                        self.stats.phase_rewrites+=1;continue;
                    }
                }
            }
            break;
        }
        while self.local.len()>self.window {
            let g=self.local.pop_front().unwrap();self.product_push(g);
        }
    }
    fn flush(&mut self) {
        while let Some(g)=self.local.pop_front() {self.product_push(g);}
        while !self.products.is_empty() {self.product_step();}
    }
}

/// Optimize eligible unitaries in bounded, uniform-c_condition windows.
///
/// Classical IDs must refer to existing bits under the supplied interpreter contract.
/// IDs 0..max_qubits are the caller's already-existing physical wire set. All
/// may be arbitrarily dirty. Window 0 is identity mode; 256 is the Phase 4 choice.
/// Unsupported operations, malformed quantum operands, and annotations are fences.
/// PushCondition/PopCondition nesting is never interpreted, repaired, or changed.
/// R/Hmr are never deleted, inserted or reordered, preserving their RNG draw order.
/// The returned Vec is required by this API; only the internal pending work is
/// window-bounded. No global optimality or overall gate-count decrease is promised.
pub fn optimize_stream(ops:&[StreamOp],max_qubits:usize,window:usize)->(Vec<StreamOp>,PeepStats) {
    let stats=PeepStats {
        input_ops:ops.len(),input_ccx:ops.iter().filter(|g|g.kind==13).count(),
        effective_window:window.min(ops.len()),..PeepStats::default()
    };
    if window==0 {
        return (ops.to_vec(),PeepStats{output_ops:ops.len(),output_ccx:stats.input_ccx,..stats});
    }
    let mut e=Engine {local:VecDeque::new(),products:VecDeque::new(),output:Vec::with_capacity(ops.len()),
        max_qubits,window:window.min(ops.len().max(1)),stats};
    let mut condition=None;
    for &g in ops {
        if !eligible(g,max_qubits) {
            e.flush();e.emit(g);e.stats.fence_ops+=1;condition=None;
        } else {
            if condition!=Some(g.c_condition) {
                e.flush();condition=Some(g.c_condition);e.stats.uniform_blocks+=1;
            }
            e.local_push(g);
        }
    }
    e.flush();e.stats.output_ops=e.output.len();
    (e.output,e.stats)
}
