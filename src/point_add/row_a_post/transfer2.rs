// Independent final stage. Original wire values are tracked on the INPUT of this stage.
// Each transaction retires before the next one starts.

#[derive(Default, Clone, Copy)]
struct Use {
    p: usize,
    t: usize,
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
    last: [usize; W],
    written: [usize; W],
    fence: usize,
    pub pairs: u64,
    pub loans: u64,
    pub clears: u64,
    pub rejects: u64,
    pub cap: u64,
    pub loan_cap: u64,
    pub clears_first: bool,
    pub bits: u16,
    pub max_width: usize,
}
impl Transfer {
    pub fn new() -> Self {
        Self {
            zeros: [u64::MAX; 10],
            reads: [0; W],
            early: 0,
            late: 0,
            both_read: 0,
            linked: 0,
            max_pairs: 10_000_000,
            use_of: vec![Use::default(); 1 << 18],
            last: [0; W],
            written: [0; W],
            fence: 0,
            pairs: 0,
            loans: 0,
            clears: 0,
            rejects: 0,
            cap: 0,
            loan_cap: super::ROW_A_LOAN_CAP.load(std::sync::atomic::Ordering::Relaxed),
            clears_first: super::ROW_A_CLEARS_FIRST.load(std::sync::atomic::Ordering::Relaxed),
            bits: 65532,
            max_width: 627,
        }
    }
    fn reset(&mut self) {
        self.use_of.fill(Use::default());
        self.last.fill(0);
        self.reads.fill(0);
        self.written.fill(0);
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
    fn ccx(&mut self, r: Row, v: V, vals: &[V; W], out: &mut Vec<Row>) {
        let [_, a, b, c] = r;
        let t = c as usize;
        let i = a as usize;
        let j = b as usize;
        let k = (v as usize >> 1) & ((1 << 18) - 1);
        let Use { p, t: u, v: d } = self.use_of[k];
        let here = out.len() + 1;
        if p > self.fence
            && d == v
            && u != t
            && self.pairs + self.loans + self.clears < self.max_pairs
        {
            let old = out[p - 1];
            // Shift the first toggle to the second site when the first target
            // was never observed after the first gate. Arbitrary intervening
            // target-only XOR updates commute, but Z and Hmr count as reads.
            if self.reads[u] < p && u != i && u != j {
                out[p - 1] = [0; 4];
                let cx = [8, c, u as u16, N];
                out.extend([cx, r, cx]);
                self.late += 1;
                self.pairs += 1;
                self.use_of[k] = Use::default();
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
                self.use_of[k] = Use::default();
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
            // Clears-first (`1.0 op/CCX`) before loans (`3.0 ops/CCX`): if this gate itself clears `t`, never waste a 3-op loan on it!
            if self.clears_first && vals[t] == v && self.clears + self.loans < self.cap {
                out.push([12, c, self.bits, N]);
                out.push([9, a, b, self.bits]);
                self.fence = out.len();
                self.clears += 1;
                return;
            }
            if self.clears + self.loans < self.cap && self.loans < self.loan_cap {
                let mut choices = self.zeros;
                for z in 0..10 {
                    let mut word = choices[z];
                    while word != 0 {
                        let h = word.trailing_zeros() as usize + 64 * z;
                        word &= word - 1;
                        if h >= self.max_width
                            || h == i
                            || h == j
                            || h == t
                            || vals[h] != 0
                            || self.last[h] >= p
                        {
                            continue;
                        }
                        let slot = h as u16;
                        out[p - 1] = [13, old[1], old[2], slot];
                        out[p] = [8, slot, old[3], N];
                        out.push([8, slot, c, N]);
                        out.push([12, slot, self.bits, N]);
                        out.push([9, a, b, self.bits]);
                        self.loans += 1;
                        self.fence = out.len();
                        return;
                    }
                }
                self.rejects += 1;
            }
        }
        if vals[t] == v && self.clears + self.loans < self.cap {
            out.push([12, c, self.bits, N]);
            out.push([9, a, b, self.bits]);
            self.fence = out.len();
            self.clears += 1;
            return;
        }
        self.use_of[k] = Use { p: here, t, v };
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
