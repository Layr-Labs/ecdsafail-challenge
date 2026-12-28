// Independent final stage. Original wire values are tracked on the INPUT of this stage.
// Each transaction retires before the next one starts.

pub static TX_NO_FENCE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub static OPS_NO_TX_PAIR_EXPAND: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub static DEV_NO_TX_EXPAND_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
pub static TX_COMP_CLEAR: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub static TX_LIVE_CLEAR: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub static TX_SAME_TARGET_LOAN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub static TX_LOAN_MAX_DEPTH: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);
pub static TX_DAG_EQUAL: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub static TX_SWAP_CLEAR: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

const TX_H: usize = 1 << 19;

#[derive(Default, Clone, Copy)]
struct Use {
    p: u32,
    t: u16,
    gen: u16,
    v: u64,
}
pub struct Transfer {
    pub zeros: [u64; 10],
    reads: [usize; W],
    pub early: u64,
    pub late: u64,
    pub both_read: u64,
    pub linked: u64,
    pub max_pairs: u64,
    use_of: Vec<Use>,
    gen: u16,
    last: [usize; W],
    written: [usize; W],
    last_ccx_pos: [usize; W],
    last_ccx_k: [usize; W],
    fence: usize,
    pub pairs: u64,
    pub same_cancel: u64,
    pub loans: u64,
    pub same_loans: u64,
    pub clears: u64,
    pub dag_clears: u64,
    pub comp_clears: u64,
    pub live_clears: u64,
    pub swap_clears: u64,
    pub comp_swap_clears: u64,
    pub rejects: u64,
    pub cap: u64,
    pub loan_cap: u64,
    pub clears_first: bool,
    pub no_fence: bool,
    pub allow_comp_clear: bool,
    pub allow_live_clear: bool,
    pub allow_swap_clear: bool,
    pub allow_same_target_loan: bool,
    pub loan_max_depth: usize,
    pub bits: u16,
    pub max_width: usize,
}
impl Transfer {
    pub fn new_stub() -> Self {
        Self {
            zeros: [u64::MAX; 10],
            reads: [0; W],
            early: 0,
            late: 0,
            both_read: 0,
            linked: 0,
            max_pairs: 0,
            use_of: Vec::new(),
            gen: 1,
            last: [0; W],
            written: [0; W],
            last_ccx_pos: [0; W],
            last_ccx_k: [0; W],
            fence: 0,
            pairs: 0,
            same_cancel: 0,
            loans: 0,
            same_loans: 0,
            clears: 0,
            dag_clears: 0,
            comp_clears: 0,
            live_clears: 0,
            swap_clears: 0,
            comp_swap_clears: 0,
            rejects: 0,
            cap: 0,
            loan_cap: 0,
            clears_first: true,
            no_fence: false,
            allow_comp_clear: false,
            allow_live_clear: false,
            allow_swap_clear: false,
            allow_same_target_loan: false,
            loan_max_depth: 1,
            bits: 65532,
            max_width: 627,
        }
    }
    pub fn new() -> Self {
        Self {
            zeros: [u64::MAX; 10],
            reads: [0; W],
            early: 0,
            late: 0,
            both_read: 0,
            linked: 0,
            max_pairs: u64::MAX,
            use_of: vec![Use::default(); TX_H],
            gen: 1,
            last: [0; W],
            written: [0; W],
            last_ccx_pos: [0; W],
            last_ccx_k: [0; W],
            fence: 0,
            pairs: 0,
            same_cancel: 0,
            loans: 0,
            same_loans: 0,
            clears: 0,
            dag_clears: 0,
            comp_clears: 0,
            live_clears: 0,
            swap_clears: 0,
            comp_swap_clears: 0,
            rejects: 0,
            cap: 0,
            loan_cap: super::ROW_A_LOAN_CAP.load(std::sync::atomic::Ordering::Relaxed),
            clears_first: super::ROW_A_CLEARS_FIRST.load(std::sync::atomic::Ordering::Relaxed),
            no_fence: TX_NO_FENCE.load(std::sync::atomic::Ordering::Relaxed),
            allow_comp_clear: TX_COMP_CLEAR.load(std::sync::atomic::Ordering::Relaxed),
            allow_live_clear: TX_LIVE_CLEAR.load(std::sync::atomic::Ordering::Relaxed),
            allow_swap_clear: TX_SWAP_CLEAR.load(std::sync::atomic::Ordering::Relaxed),
            allow_same_target_loan: TX_SAME_TARGET_LOAN.load(std::sync::atomic::Ordering::Relaxed),
            loan_max_depth: TX_LOAN_MAX_DEPTH.load(std::sync::atomic::Ordering::Relaxed),
            bits: 65532,
            max_width: 627,
        }
    }
    fn reset(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.use_of.fill(Use::default());
            self.gen = 1;
        }
        self.last.fill(0);
        self.reads.fill(0);
        self.written.fill(0);
        self.last_ccx_pos.fill(0);
        self.fence = 0
    }
    fn simple(&mut self, r: Row, pos: usize) {
        let [kind, x, y, _] = r;
        let i = x as usize;
        let j = y as usize;
        match kind {
            6 | 12 => {
                if kind == 12 {
                    self.reads[i] = pos;
                }
                self.last[i] = pos;
                self.written[i] = pos;
            }
            7 => {
                self.last[i] = pos;
                self.reads[i] = pos;
            }
            8 => {
                self.reads[i] = pos;
                self.last[i] = pos;
                self.last[j] = pos;
                self.written[j] = pos;
            }
            9 => {
                self.reads[i] = pos;
                self.reads[j] = pos;
                self.last[i] = pos;
                self.last[j] = pos;
            }
            15 | 16 => self.fence = pos,
            1..=5 | 18 => (),
            _ => panic!("row kind {kind}"),
        }
    }
    fn emit_clear(&mut self, a: u16, b: u16, c: u16, out: &mut Vec<Row>) {
        let p_hmr = out.len() + 1;
        out.push([12, c, self.bits, N]);
        let p_cz = out.len() + 1;
        out.push([9, a, b, self.bits]);
        if self.no_fence {
            let (i, j, t) = (a as usize, b as usize, c as usize);
            self.reads[t] = p_hmr;
            self.last[t] = p_hmr;
            self.written[t] = p_hmr;
            self.reads[i] = p_cz;
            self.reads[j] = p_cz;
            self.last[i] = p_cz;
            self.last[j] = p_cz;
        } else {
            self.fence = out.len();
        }
        self.clears += 1;
    }
    fn emit_comp_clear(&mut self, a: u16, b: u16, c: u16, out: &mut Vec<Row>) {
        out.push([6, c, N, N]);
        let p_hmr = out.len() + 1;
        out.push([12, c, self.bits, N]);
        let p_cz = out.len() + 1;
        out.push([9, a, b, self.bits]);
        let p_x2 = out.len() + 1;
        out.push([6, c, N, N]);
        if self.no_fence {
            let (i, j, t) = (a as usize, b as usize, c as usize);
            self.reads[t] = p_hmr;
            self.last[t] = p_x2;
            self.written[t] = p_x2;
            self.reads[i] = p_cz;
            self.reads[j] = p_cz;
            self.last[i] = p_cz;
            self.last[j] = p_cz;
        } else {
            self.fence = out.len();
        }
        self.comp_clears += 1;
    }
    fn emit_live_clear(&mut self, w: u16, a: u16, b: u16, c: u16, out: &mut Vec<Row>) {
        out.push([8, w, c, N]);
        let p_hmr = out.len() + 1;
        out.push([12, c, self.bits, N]);
        let p_cz = out.len() + 1;
        out.push([9, a, b, self.bits]);
        let p_cx2 = out.len() + 1;
        out.push([8, w, c, N]);
        if self.no_fence {
            let (wu, i, j, t) = (w as usize, a as usize, b as usize, c as usize);
            self.reads[wu] = p_cx2;
            self.last[wu] = p_cx2;
            self.reads[t] = p_hmr;
            self.last[t] = p_cx2;
            self.written[t] = p_cx2;
            self.reads[i] = self.reads[i].max(p_cz);
            self.reads[j] = self.reads[j].max(p_cz);
            self.last[i] = self.last[i].max(p_cz);
            self.last[j] = self.last[j].max(p_cz);
        } else {
            self.fence = out.len();
        }
        self.live_clears += 1;
    }
    #[inline]
    pub fn total_hmr(&self) -> u64 {
        self.clears + self.loans + self.comp_clears + self.live_clears + self.swap_clears + self.comp_swap_clears
    }
    /// Exact 0-CCX MBU swap-clear for `CCX(x, y, c); ...; CX(c, x)` clearing `x` to `|0>` (`!comp`) or `|1>` (`comp`).
    /// Valid iff `c` and `x` were untouched since `p` (`last[c] == p && last[x] == p`), `y` was not written since `p`,
    /// and no scope change occurred (`p > fence`).
    fn try_swap_clear(
        &mut self,
        src_u16: u16,
        dst_u16: u16,
        comp: bool,
        depth: usize,
        out: &mut Vec<Row>,
    ) -> bool {
        if !self.allow_swap_clear || depth > self.loan_max_depth || self.total_hmr() >= self.cap {
            return false;
        }
        if comp && self.loans + self.comp_clears + self.live_clears + self.comp_swap_clears >= self.loan_cap {
            return false;
        }
        let c = src_u16 as usize;
        let x = dst_u16 as usize;
        if c == x {
            return false;
        }
        let p = self.last[c];
        if p <= self.fence || p == 0 || p > out.len() || self.last[x] != p {
            return false;
        }
        let prev = out[p - 1];
        if prev[0] != 13 || prev[3] != src_u16 {
            return false;
        }
        let y_u16 = if prev[1] == dst_u16 && prev[2] != dst_u16 {
            prev[2]
        } else if prev[2] == dst_u16 && prev[1] != dst_u16 {
            prev[1]
        } else {
            return false;
        };
        let y = y_u16 as usize;
        if y == c || self.written[y] >= p {
            return false;
        }
        out[p - 1] = [0; 4];
        if self.last_ccx_pos[c] == p {
            let k = self.last_ccx_k[c];
            if self.use_of[k].gen == self.gen && self.use_of[k].p as usize == p {
                self.use_of[k].gen = 0;
            }
        }
        if !comp {
            // c_before == x & !y -> CX(c,x); CX(x,c); Hmr(x->m); CZ(c,y,m) maps |x,y,x&!y> -> |0,y,x>
            out.push([8, src_u16, dst_u16, N]);
            let p_cx2 = out.len() + 1;
            out.push([8, dst_u16, src_u16, N]);
            let p_hmr = out.len() + 1;
            out.push([12, dst_u16, self.bits, N]);
            let p_cz = out.len() + 1;
            out.push([9, src_u16, y_u16, self.bits]);
            if self.no_fence {
                self.reads[x] = p_hmr;
                self.last[x] = p_hmr;
                self.written[x] = p_hmr;
                self.reads[c] = p_cz;
                self.last[c] = p_cz;
                self.written[c] = p_cx2;
                self.reads[y] = p_cz;
                self.last[y] = p_cz;
            } else {
                self.fence = out.len();
            }
            self.swap_clears += 1;
        } else {
            // c_before == !(x & !y) -> CX(c,x); X(x); CX(x,c); Hmr(x->m); Z(y,m); CZ(c,y,m); X(x) maps |x,y,!(x&!y)> -> |1,y,!x>
            out.push([8, src_u16, dst_u16, N]);
            out.push([6, dst_u16, N, N]);
            let p_cx2 = out.len() + 1;
            out.push([8, dst_u16, src_u16, N]);
            let p_hmr = out.len() + 1;
            out.push([12, dst_u16, self.bits, N]);
            out.push([7, y_u16, self.bits, N]);
            let p_cz = out.len() + 1;
            out.push([9, src_u16, y_u16, self.bits]);
            let p_x2 = out.len() + 1;
            out.push([6, dst_u16, N, N]);
            if self.no_fence {
                self.reads[x] = p_hmr;
                self.last[x] = p_x2;
                self.written[x] = p_x2;
                self.reads[c] = p_cz;
                self.last[c] = p_cz;
                self.written[c] = p_cx2;
                self.reads[y] = p_cz;
                self.last[y] = p_cz;
            } else {
                self.fence = out.len();
            }
            self.comp_swap_clears += 1;
        }
        true
    }
    fn ccx(
        &mut self,
        r: Row,
        v: V,
        vals: &[V; W],
        live_xor_w: Option<usize>,
        dag_eq: u8,
        depth: usize,
        out: &mut Vec<Row>,
    ) {
        let [_, a, b, c] = r;
        let t = c as usize;
        let i = a as usize;
        let j = b as usize;
        let is_clear = vals[t] == v || dag_eq == 1;
        let is_comp_clear = (v >= 2 && vals[t] == (v ^ 1)) || dag_eq == 2;
        let k = (v as usize >> 1) & (TX_H - 1);
        let Use { p: p32, t: u16_t, gen, v: d } = self.use_of[k];
        let p = p32 as usize;
        let u = u16_t as usize;
        let here = out.len() + 1;
        if gen == self.gen
            && p > self.fence
            && d == v
            && self.pairs + self.total_hmr() < self.max_pairs
        {
            let old = out[p - 1];
            let no_tx_expand = OPS_NO_TX_PAIR_EXPAND.load(std::sync::atomic::Ordering::Relaxed);
            let tx_brk = DEV_NO_TX_EXPAND_BREAK.load(std::sync::atomic::Ordering::Relaxed);
            if u != t {
                if no_tx_expand {
                    if tx_brk == 1 {
                        out[p - 1] = [0; 4];
                        self.use_of[k].gen = 0;
                        return;
                    }
                } else {
                // Shift the first toggle to the second site when the first target
                // was never observed after the first gate. Arbitrary intervening
                // target-only XOR updates commute, but Z and Hmr count as reads.
                if self.reads[u] < p && u != i && u != j {
                    out[p - 1] = [0; 4];
                    let cx = [8, c, u as u16, N];
                    out.extend([cx, r, cx]);
                    self.late += 1;
                    self.pairs += 1;
                    self.use_of[k].gen = 0;
                    let end = out.len();
                    self.reads[i] = end;
                    self.reads[j] = end;
                    self.reads[t] = end;
                    self.last[i] = end;
                    self.last[j] = end;
                    self.last[t] = end;
                    self.last[u] = end;
                    self.written[t] = end;
                    self.written[u] = end;
                    return;
                }
                // Or shift the second toggle back to the first site, where the old
                // operands are guaranteed distinct from the second target by reads[t].
                if self.reads[t] < p {
                    let cx = [8, u as u16, c, N];
                    out[p - 1] = cx;
                    out[p] = old;
                    out[p + 1] = cx;
                    self.early += 1;
                    self.pairs += 1;
                    self.use_of[k].gen = 0;
                    self.reads[u] = self.reads[u].max(p);
                    self.last[u] = self.last[u].max(p);
                    self.last[t] = self.last[t].max(p);
                    self.written[t] = self.written[t].max(p);
                    return;
                }
                if self.reads[u] > p && self.reads[t] > p {
                    self.both_read += 1
                }
                if self.reads[t] == p || u == i || u == j {
                    self.linked += 1
                }
                }
            } else if self.reads[t] < p && t != i && t != j {
                // Same target `u == t`, never observed between `p` and `here`: exact 0-Hmr cancellation (`-2` CCX)!
                out[p - 1] = [0; 4];
                self.same_cancel += 1;
                self.pairs += 1;
                self.use_of[k].gen = 0;
                return;
            }
            if u != t || self.allow_same_target_loan {
                // Clears-first (`1.0 op/CCX`) before loans (`3.0 ops/CCX`): if this gate itself clears `t`, never waste a 3-op loan on it!
                if self.clears_first && is_clear && depth <= self.loan_max_depth && self.total_hmr() < self.cap {
                    if dag_eq == 1 && vals[t] != v {
                        self.dag_clears += 1;
                    }
                    self.emit_clear(a, b, c, out);
                    return;
                }
                if depth <= self.loan_max_depth && self.total_hmr() < self.cap && self.loans < self.loan_cap {
                    // Optimal nested-interval register allocation: choose the free clean `|0>` ancilla `h`
                    // with the LARGEST `self.last[h]` strictly `< p`, saving long-idle ancillas for outer spans!
                    let choices = self.zeros;
                    let mut best_h = usize::MAX;
                    let mut best_last = 0usize;
                    for z in 0..10 {
                        let mut word = choices[z];
                        while word != 0 {
                            let h = word.trailing_zeros() as usize + 64 * z;
                            word &= word - 1;
                            if h >= self.max_width
                                || h == i
                                || h == j
                                || h == t
                                || h == old[1] as usize
                                || h == old[2] as usize
                                || h == old[3] as usize
                                || vals[h] != 0
                                || self.last[h] >= p
                            {
                                continue;
                            }
                            if best_h == usize::MAX || self.last[h] > best_last {
                                best_h = h;
                                best_last = self.last[h];
                            }
                        }
                    }
                    if best_h != usize::MAX {
                        let h = best_h;
                        let slot = h as u16;
                        out[p - 1] = [13, old[1], old[2], slot];
                        out[p] = [8, slot, old[3], N];
                        let p_cx = out.len() + 1;
                        out.push([8, slot, c, N]);
                        let p_hmr = out.len() + 1;
                        out.push([12, slot, self.bits, N]);
                        let p_cz = out.len() + 1;
                        out.push([9, a, b, self.bits]);
                        self.loans += 1;
                        if u == t {
                            self.same_loans += 1;
                        }
                        self.use_of[k].gen = 0;
                        if self.no_fence {
                            self.reads[h] = p_hmr;
                            self.last[h] = p_hmr;
                            self.written[h] = p_hmr;
                            self.last[t] = p_cx;
                            self.written[t] = p_cx;
                            self.reads[i] = p_cz;
                            self.reads[j] = p_cz;
                            self.last[i] = p_cz;
                            self.last[j] = p_cz;
                        } else {
                            self.fence = out.len();
                        }
                        return;
                    }
                    self.rejects += 1;
                }
            }
        }
        if is_clear && depth <= self.loan_max_depth && self.total_hmr() < self.cap {
            if dag_eq == 1 && vals[t] != v {
                self.dag_clears += 1;
            }
            self.emit_clear(a, b, c, out);
            return;
        }
        if self.allow_comp_clear && is_comp_clear && depth <= self.loan_max_depth && self.total_hmr() < self.cap && self.loans + self.comp_clears + self.live_clears < self.loan_cap {
            self.emit_comp_clear(a, b, c, out);
            return;
        }
        if self.allow_live_clear && v >= 2 && depth <= self.loan_max_depth && self.total_hmr() < self.cap && self.loans + self.comp_clears + self.live_clears < self.loan_cap {
            if let Some(w) = live_xor_w {
                self.emit_live_clear(w as u16, a, b, c, out);
                return;
            }
        }
        self.use_of[k] = Use { p: here as u32, t: t as u16, gen: self.gen, v };
        self.last_ccx_pos[t] = here;
        self.last_ccx_k[t] = k;
        self.reads[i] = here;
        self.reads[j] = here;
        self.last[i] = here;
        self.last[j] = here;
        self.last[t] = here;
        self.written[t] = here;
        out.push(r);
        out.extend([[0; 4]; 2]);
    }
}
