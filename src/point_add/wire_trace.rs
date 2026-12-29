// Pure in-memory donor capture for rule-based `dec3_pack`.
// Zero `std::env`, zero `std::fs`, zero `RwLock`, zero trace files written.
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
    /// Active `(q, lo)` pairs in insertion order.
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
            rpad_donors: Vec::with_capacity(2048),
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
                let side_idx: usize = if ph.contains("leapfrog-mul") { 1 } else { 0 };
                let tick_idx: Option<usize> =
                    if ph.contains("/lf-fwd-fused/tick-") || ph.contains("/lf-rev-fused/tick-") {
                        ph.rsplit_once("tick-").and_then(|(_, n)| n.parse::<usize>().ok())
                    } else if ph.contains("/lf-fwd-pay-pre/tick-") {
                        Some(1)
                    } else if ph.contains("/lf-rev-pay-pre/tick-") {
                        Some(23)
                    } else {
                        None
                    };
                if let Some(ti) = tick_idx {
                    if let Some((max_b0, tail0, max_b1, tail1)) =
                        super::dec3_pack::rpad_3m_for_tick(side_idx, ti)
                    {
                        let op_lo = s.count as u32;
                        let max_p: usize = 12;
                        let mut q0 = Vec::with_capacity(max_p + 1);
                        let mut q1 = Vec::with_capacity(max_p + 1);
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
                                    for p in 0..=max_p {
                                        if w > p {
                                            if let Some(q) = s.audit_q(&rb[w - 1 - p]) {
                                                dst.push(q as u32);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let mut cands: Vec<(u32, usize, super::dec3_pack::ExtraRpad)> =
                            Vec::with_capacity(32);
                        for (qs, w, max_b, tail) in [
                            (&q0, r0_w, max_b0 as usize, tail0),
                            (&q1, r1_w, max_b1 as usize, tail1),
                        ] {
                            if w == 0 || qs.len() <= 1 {
                                continue;
                            }
                            for p in 1..qs.len() {
                                let b = w.saturating_sub(p);
                                if b < 2 {
                                    continue;
                                }
                                let vv_opt = if b >= max_b {
                                    Some(0u32)
                                } else {
                                    tail.iter()
                                        .find(|&&(tb, _)| tb as usize == b)
                                        .map(|&(_, v)| v as u32)
                                };
                                if let Some(vv) = vv_opt {
                                    if qs[p] != qs[0] {
                                        let margin = b.saturating_sub(max_b);
                                        cands.push((
                                            vv,
                                            margin,
                                            super::dec3_pack::ExtraRpad {
                                                lo: op_lo,
                                                hi: 0,
                                                dq: qs[p],
                                                aq: qs[0],
                                                viol: vv,
                                            },
                                        ));
                                    }
                                }
                            }
                        }
                        cands.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
                        s.audit.rpad_donors.extend(cands.into_iter().map(|x| x.2));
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
