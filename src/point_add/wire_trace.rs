// Pure in-memory donor capture for rule-based `dec3_pack`.
// Zero `std::env`, zero `std::fs`, zero trace files written.
use std::collections::BTreeSet;
use std::io::Write;

struct NullSink;
impl Write for NullSink {
    #[inline]
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        Ok(buf.len())
    }
    #[inline]
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

struct WireAudit {
    scopes: NullSink,
    seq: u64,
    st: Value,
    /// Active `(q, lo)` pairs in insertion order (matches Python dict semantics in `make_donors_viol.py`).
    vfree_active: Vec<(u32, u32)>,
    vfree_donors: Vec<super::dec3_pack::ExtraVfree>,
    rpad_donors: Vec<super::dec3_pack::ExtraRpad>,
}

impl WireAudit {
    fn new() -> Self {
        Self {
            scopes: NullSink,
            seq: 0,
            st: Value::Bool(false),
            vfree_active: Vec::with_capacity(32),
            vfree_donors: Vec::with_capacity(1024),
            rpad_donors: Vec::with_capacity(1024),
        }
    }
    #[inline]
    fn layout(&mut self, _op: u64, _s: SymbolId, _e: &LayoutEntry, _add: bool) {}
}

impl FastSink {
    #[inline]
    fn audit_q(&self, v: &Value) -> Option<u64> {
        unpack_wire(v).ok().and_then(|(s, i)| self.resolve_q(s, i).ok())
    }
    #[inline]
    fn audit_peak(&mut self) {}
}

impl Vm {
    #[inline]
    fn audit_origin(&mut self, _v: Value) {}

    fn wire_state(&mut self, args: &[Value]) -> Result<Value, String> {
        let s = self.fast_sink.as_mut().unwrap();
        let Value::Str(tag) = &args[0] else {
            return Err("mark".into());
        };
        match tag.as_str() {
            "st" => {
                s.audit.st = args[1].clone();
            }
            "payload" => {
                let ph = s
                    .phase_stack
                    .iter()
                    .map(|f| f.name.as_str())
                    .collect::<Vec<_>>()
                    .join("/");
                let ref_t: Option<u16> =
                    if ph.contains("/lf-fwd-fused/tick-") || ph.contains("/lf-rev-fused/tick-") {
                        ph.rsplit_once("tick-").and_then(|(_, n)| n.parse::<u16>().ok())
                    } else if ph.contains("/lf-fwd-pay-pre/tick-") {
                        Some(1)
                    } else if ph.contains("/lf-rev-pay-pre/tick-") {
                        Some(290)
                    } else {
                        None
                    };
                if let Some(rt) = ref_t {
                    if let Some((ew0, ew1, v0, v1)) = super::dec3_pack::rpad_viol_for_tick(rt) {
                        let op_lo = s.count as u32;
                        let mut q0 = Vec::with_capacity(5);
                        let mut q1 = Vec::with_capacity(5);
                        let mut r0_w = 0usize;
                        let mut r1_w = 0usize;
                        if let Value::Vec(st) = &s.audit.st {
                            let sb = st.borrow();
                            for (ri, wi, dst, wdst) in [
                                (0usize, 2usize, &mut q0, &mut r0_w),
                                (1usize, 11usize, &mut q1, &mut r1_w),
                            ] {
                                if let (Value::Vec(rv), Value::Int(w)) = (&sb[ri], &sb[wi]) {
                                    let w = *w as usize;
                                    *wdst = w;
                                    let rb = rv.borrow();
                                    for p in 0..5 {
                                        if w > p {
                                            if let Some(q) = s.audit_q(&rb[w - 1 - p]) {
                                                dst.push(q as u32);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let rpad_ok = r0_w >= ew0 as usize && r1_w >= ew1 as usize;
                        if !rpad_ok {
                            // pad schedule narrower than the frozen 2M-walk table: its viol counts
                            // do not apply, so contribute no lossy RPAD donors at this tick.
                            eprintln!("[rpad-skip] {ph} (ref_t={rt}): actual=({r0_w},{r1_w}) vs table=({ew0},{ew1})");
                        }
                        let d0 = r0_w.saturating_sub(ew0 as usize);
                        let d1 = r1_w.saturating_sub(ew1 as usize);
                        let mut cands = Vec::with_capacity(8);
                        for p in 1..q0.len().min(5) {
                            let vv = if p <= d0 { v0[0] / 4 } else { v0[p - 1 - d0] };
                            if rpad_ok && vv <= super::dec3_pack::RPAD_MAX_VIOL && q0[p] != q0[0] {
                                cands.push(super::dec3_pack::ExtraRpad {
                                    lo: op_lo,
                                    hi: 0,
                                    dq: q0[p],
                                    aq: q0[0],
                                    viol: vv,
                                });
                            }
                        }
                        for p in 1..q1.len().min(5) {
                            let vv = if p <= d1 { v1[0] / 4 } else { v1[p - 1 - d1] };
                            if rpad_ok && vv <= super::dec3_pack::RPAD_MAX_VIOL && q1[p] != q1[0] {
                                cands.push(super::dec3_pack::ExtraRpad {
                                    lo: op_lo,
                                    hi: 0,
                                    dq: q1[p],
                                    aq: q1[0],
                                    viol: vv,
                                });
                            }
                        }
                        cands.sort_by_key(|c| c.viol);
                        s.audit.rpad_donors.extend(cands);
                    }
                }
            }
            "loan+" | "loan-" => {}
            "vfree" => {
                let op = s.count as u32;
                let mut cur = BTreeSet::<u32>::new();
                let mut free = args[1].clone();
                while let Value::Pair(p) = free {
                    let (v, next) = p.borrow().clone();
                    if let Some(q) = s.audit_q(&v) {
                        cur.insert(q as u32);
                    }
                    free = next;
                }
                let mut keep = Vec::with_capacity(s.audit.vfree_active.len());
                for (q, lo) in s.audit.vfree_active.drain(..) {
                    if !cur.contains(&q) {
                        if op > lo {
                            s.audit
                                .vfree_donors
                                .push(super::dec3_pack::ExtraVfree { lo, hi: op, q });
                        }
                    } else {
                        keep.push((q, lo));
                    }
                }
                s.audit.vfree_active = keep;
                for q in cur {
                    if !s.audit.vfree_active.iter().any(|&(aq, _)| aq == q) {
                        s.audit.vfree_active.push((q, op));
                    }
                }
            }
            _ => return Err("unknown marker".into()),
        }
        Ok(Value::Void)
    }

    pub(super) fn take_pack_donors(
        &mut self,
    ) -> (
        Vec<super::dec3_pack::ExtraVfree>,
        Vec<super::dec3_pack::ExtraRpad>,
    ) {
        let s = self.fast_sink.as_mut().unwrap();
        for (q, lo) in s.audit.vfree_active.drain(..) {
            s.audit
                .vfree_donors
                .push(super::dec3_pack::ExtraVfree { lo, hi: 0, q });
        }
        (
            std::mem::take(&mut s.audit.vfree_donors),
            std::mem::take(&mut s.audit.rpad_donors),
        )
    }
}
