// Exact row sink for our physical NCT stream. A value is an interned Boolean
// expression, bit 0 marks complement. Cache misses only lose opportunities.
// The caller passes the actual declared input qubits, and bypasses the tail.
pub type Row = [u16; 4];
type V = u64;
const N: u16 = u16::MAX;
const W: usize = 633;
const H: usize = 1 << 18;
#[derive(Default, Clone, Copy)]
struct Triple(V, V, V);
fn slot(a: V, b: V) -> usize {
    ((a.wrapping_mul(0x9e3779b97f4a7c15) ^ b.wrapping_mul(0xe19b01aa9d42c633)) >> 46) as usize
}
fn order(a: V, b: V) -> (V, V) {
    (a.min(b), a.max(b))
}
#[derive(Default, Debug, Clone, Copy)]
pub struct Stats {
    pub in_rows: u64,
    pub out_rows: u64,
    pub ccx: u64,
    pub after: u64,
    pub ccx_false: u64,
    pub ccx_unary: u64,
    pub ccx_live: u64,
    pub cx_false: u64,
    pub cx_one: u64,
    pub pairs: [u64; 3],
    pub merge: u64,
    pub hmr: u64,
}
#[derive(Clone, Copy, Default)]
struct Pending {
    pos: usize,
    delta: V,
}
include!("transfer2.rs");
pub struct Reduce {
    pub tx: Transfer,
    vals: [V; W],
    next: V,
    product: Vec<Triple>,
    decomposition: Vec<Triple>,
    sum: Vec<Triple>,
    live: Vec<[usize; 2]>,
    touched: [usize; W],
    saved: Vec<(usize, usize, V)>,
    frame: Vec<usize>,
    pending: [[Pending; 8]; W],
    used: [usize; W],
    pub stats: Stats,
    pub mode: usize,
    pub clears: usize,
    pub bit: u16,
}
impl Reduce {
    pub fn new(inputs: &[usize]) -> Self {
        let mut s = Self {
            tx: Transfer::new(),
            vals: [0; W],
            next: 0,
            product: vec![Triple::default(); H],
            decomposition: vec![Triple::default(); H],
            sum: vec![Triple::default(); H],
            live: vec![[0, 0]; H],
            touched: [0; W],
            saved: vec![],
            frame: vec![],
            pending: [[Pending::default(); 8]; W],
            used: [0; W],
            stats: Stats::default(),
            mode: 3,
            clears: 0,
            bit: 65532,
        };
        for &w in inputs {
            let v = s.fresh();
            s.set(w, v);
        }
        s
    }
    fn fresh(&mut self) -> V {
        self.next = self.next.checked_add(2).unwrap();
        self.next
    }
    fn set(&mut self, w: usize, v: V) {
        let level = self.frame.len();
        if self.touched[w] < level {
            self.saved.push((w, self.touched[w], self.vals[w]));
            self.touched[w] = level;
        }
        self.vals[w] = v;
        if self.mode == 5 {
            let m = 1u64 << (w % 64);
            if v == 0 {
                self.tx.zeros[w / 64] |= m
            } else {
                self.tx.zeros[w / 64] &= !m
            }
        }
        let idx = v as usize & (H - 1);
        if self.live[idx][0] != w {
            self.live[idx][1] = self.live[idx][0];
            self.live[idx][0] = w;
        }
    }
    fn pop(&mut self) {
        let base = self.frame.pop().unwrap();
        let end = self.saved.len();
        // A change in a sub-scope is also a possible change in the parent.
        // Reuse the lower part of this frame as the enclosing undo log.
        let mut keep = base;
        for j in base..end {
            let (w, prev, old) = self.saved[j];
            self.touched[w] = prev;
            if old != self.vals[w] {
                if prev < self.frame.len() {
                    self.saved[keep] = (w, prev, old);
                    keep += 1;
                    self.touched[w] = self.frame.len();
                }
                self.vals[w] = self.fresh();
                if self.mode == 5 {
                    self.tx.zeros[w / 64] &= !(1u64 << (w % 64));
                }
            }
        }
        self.saved.truncate(keep);
    }
    fn xor_put(&mut self, x: V, y: V, z: V) {
        let (a, b) = order(x & !1, y & !1);
        self.sum[slot(a, b)] = Triple(a, b, z ^ ((x ^ y) & 1));
    }
    fn xor_known(&self, x: V, y: V) -> Option<V> {
        let (a, b) = order(x & !1, y & !1);
        let sign = (x ^ y) & 1;
        if a == 0 {
            return Some(b ^ sign);
        }
        if a == b {
            return Some(sign);
        }
        let Triple(i, j, k) = self.sum[slot(a, b)];
        (a == i && b == j).then_some(k ^ sign)
    }
    // If p=a&b, then p^a is exactly a&!b, and p^b is !a&b.
    fn record_product(&mut self, x: V, y: V, z: V) {
        let (a, b) = order(x, y);
        self.product[slot(a, b)] = Triple(a, b, z);
        self.decomposition[(z as usize >> 1) & (H - 1)] = Triple(a, b, z);
    }
    fn factor(&self, z: V) -> Option<(V, V)> {
        if z < 2 {
            return None;
        }
        let Triple(a, b, v) = self.decomposition[(z as usize >> 1) & (H - 1)];
        (v == z).then_some((a, b))
    }
    fn product_at(&self, x: V, y: V) -> Option<V> {
        let (a, b) = order(x, y);
        let Triple(i, j, v) = self.product[slot(a, b)];
        (a == i && b == j && a >= 2).then_some(v)
    }
    fn xor(&mut self, x: V, y: V) -> V {
        if let Some(z) = self.xor_known(x, y) {
            return z;
        }
        let z = self.fresh();
        for (p, v) in [(x, y), (y, x)] {
            if let Some((a, b)) = self.factor(p) {
                if a == v {
                    self.record_product(a, b ^ 1, z);
                    break;
                }
                if b == v {
                    self.record_product(a ^ 1, b, z);
                    break;
                }
            }
        }
        self.xor_put(x, y, z);
        self.xor_put(y, z, x);
        self.xor_put(x, z, y);
        z
    }
    fn and(&mut self, x: V, y: V) -> V {
        let (a, b) = order(x, y);
        if a == 0 || a ^ b == 1 {
            return 0;
        }
        if a == 1 || a == b {
            return b;
        }
        let i = slot(a, b);
        let Triple(l, r, z) = self.product[i];
        if l == a && r == b {
            return z;
        }
        for (p, v) in [(x, y), (y, x)] {
            if let Some((l, r)) = self.factor(p) {
                if l == v || r == v {
                    return p;
                }
                if (l ^ v) == 1 || (r ^ v) == 1 {
                    return 0;
                }
            }
            if let Some((l, r)) = self.factor(p ^ 1) {
                if (l ^ v) == 1 || (r ^ v) == 1 {
                    return v;
                }
            }
        }
        // x & y = x & !(x ^ y). If x and the product already exist,
        // cache the equality on the current branch.
        if let Some(d) = self.xor_known(x, y) {
            if let Some(v) = self
                .product_at(x, d ^ 1)
                .or_else(|| self.product_at(y, d ^ 1))
            {
                self.record_product(a, b, v);
                return v;
            }
        }
        let z = self.fresh();
        for (l, r) in [(a, b), (b, a)] {
            if let Some(w) = self.product_at(l, r ^ 1) {
                self.xor_put(z, w, l);
                self.xor_put(z, l, w);
                self.xor_put(w, l, z);
            }
        }
        self.record_product(a, b, z);
        z
    }
    fn find_live(&self, d: V, t: usize) -> Option<usize> {
        let [w0, w1] = self.live[d as usize & (H - 1)];
        if w0 != t && self.vals[w0] == d {
            Some(w0)
        } else if w1 != t && self.vals[w1] == d {
            Some(w1)
        } else {
            None
        }
    }
    fn linear(&self, d: V, t: usize) -> Option<Row> {
        if d == 1 {
            return Some([6, t as u16, N, N]);
        }
        self.find_live(d, t).map(|w| [8, w as u16, t as u16, N])
    }
    fn fence(&mut self) {
        self.used.fill(0);
    }
    pub fn block(&mut self, src: &[Row], out: &mut Vec<Row>) {
        out.clear();
        self.fence();
        if self.mode == 5 {
            self.tx.reset();
        }
        self.stats.in_rows += src.len() as u64;
        for &r in src {
            let [kind, a, b, c] = r;
            if self.mode == 5 && kind != 13 {
                self.tx.simple(r, out.len() + 1);
            }
            let i = a as usize;
            let j = b as usize;
            let (t, d, mut gate) = match kind {
                1 | 2 | 18 => {
                    out.push(r);
                    continue;
                }
                3..=5 => {
                    out.push(r);
                    continue;
                }
                15 => {
                    self.fence();
                    self.frame.push(self.saved.len());
                    out.push(r);
                    continue;
                }
                16 => {
                    self.fence();
                    self.pop();
                    out.push(r);
                    continue;
                }
                7 => {
                    if self.mode != 5 && self.vals[i] == 0 {
                        continue;
                    }
                    self.used[i] = 0;
                    out.push(r);
                    continue;
                }
                9 => {
                    if self.mode != 5 {
                        let x = self.vals[i];
                        let y = self.vals[j];
                        if x == 0 || y == 0 || (x ^ y) == 1 {
                            continue;
                        }
                        if x == 1 {
                            self.used[j] = 0;
                            out.push([7, b, c, N]);
                            continue;
                        }
                        if y == 1 || x == y {
                            self.used[i] = 0;
                            out.push([7, a, c, N]);
                            continue;
                        }
                    }
                    self.used[i] = 0;
                    self.used[j] = 0;
                    out.push(r);
                    continue;
                }
                12 => {
                    self.used[i] = 0;
                    self.set(i, 0);
                    self.stats.hmr += 1;
                    out.push(r);
                    continue;
                }
                6 if b == N => (i, 1, r),
                6 => {
                    self.used[i] = 0;
                    let v = self.fresh();
                    self.set(i, v);
                    out.push(r);
                    continue;
                }
                8 => {
                    let x = self.vals[i];
                    if (2..=4).contains(&self.mode) && x == 0 {
                        self.stats.cx_false += 1;
                        continue;
                    }
                    if c != N {
                        self.used[i] = 0;
                        self.used[j] = 0;
                        let v = self.fresh();
                        self.set(j, v);
                        out.push(r);
                        continue;
                    }
                    if (2..=4).contains(&self.mode) && x == 1 {
                        self.stats.cx_one += 1;
                        (j, 1, [6, b, N, N])
                    } else {
                        (j, x, r)
                    }
                }
                13 if self.mode == 5 => {
                    let value = self.and(self.vals[i], self.vals[j]);
                    self.tx.ccx(r, value, &self.vals, out);
                    let next = self.xor(self.vals[c as usize], value);
                    self.set(c as usize, next);
                    continue;
                }
                13 => {
                    self.stats.ccx += 1;
                    let x = self.vals[i];
                    let y = self.vals[j];
                    let v = self.and(x, y);
                    if v == 0 {
                        self.stats.ccx_false += 1;
                        continue;
                    }
                    let g = if v == 1 {
                        self.stats.ccx_unary += 1;
                        [6, c, N, N]
                    } else if v == x || v == y {
                        self.stats.ccx_unary += 1;
                        [8, if v == x { a } else { b }, c, N]
                    } else if self.mode == 1 {
                        r
                    } else if let Some(g) = self.linear(v, c as usize) {
                        self.stats.ccx_live += 1;
                        g
                    } else {
                        r
                    };
                    (c as usize, v, g)
                }
                _ => panic!("unsupported input {:?}", r),
            };
            // Pending entries toggle t, no intervening operation observes t,
            // and run on the very same mask. Their effects combine by XOR.
            if self.mode >= 4 && gate[0] == 13 && self.vals[t] == d {
                self.used[t] = 0;
                self.used[gate[1] as usize] = 0;
                self.used[gate[2] as usize] = 0;
                self.set(t, 0);
                self.clears += 1;
                out.push([12, t as u16, self.bit, N]);
                out.push([9, gate[1], gate[2], self.bit]);
                continue;
            }
            if self.mode < 3 || self.mode == 5 {
                let next = self.xor(self.vals[t], d);
                self.set(t, next);
                self.stats.after += u64::from(gate[0] == 13);
                out.push(gate);
                continue;
            }
            let d_orig = d;
            let mut d_cur = d_orig;
            let mut omit = false;
            'pend: loop {
                for k in (0..self.used[t]).rev() {
                    let Pending { pos, delta } = self.pending[t][k];
                    if d_cur == delta {
                        let old = out[pos][0];
                        out[pos][0] = 0;
                        self.stats.after -= u64::from(old == 13);
                        self.used[t] -= 1;
                        self.pending[t][k] = self.pending[t][self.used[t]];
                        self.stats.pairs[usize::from(old == 13) + usize::from(gate[0] == 13)] += 1;
                        omit = true;
                        break 'pend;
                    }
                    if let Some(v) = self.xor_known(d_cur, delta) {
                        if let Some(row) = self.linear(v, t) {
                            let old = out[pos][0];
                            out[pos][0] = 0;
                            self.stats.after -= u64::from(old == 13);
                            self.used[t] -= 1;
                            self.pending[t][k] = self.pending[t][self.used[t]];
                            self.stats.merge += 1;
                            gate = row;
                            d_cur = v;
                            continue 'pend;
                        }
                        if (out[pos][0] == 13 || gate[0] == 13) && v >= 2 {
                            if let Some(w) = self.find_live(v ^ 1, t) {
                                let old = out[pos][0];
                                out[pos][0] = 0;
                                self.stats.after -= u64::from(old == 13);
                                self.used[t] -= 1;
                                self.pending[t][k] = self.pending[t][self.used[t]];
                                self.stats.merge += 1;
                                self.used[w] = 0;
                                let cx_row = [8, w as u16, t as u16, N];
                                if self.used[t] < 8 {
                                    self.pending[t][self.used[t]] = Pending {
                                        pos: out.len(),
                                        delta: self.vals[w],
                                    };
                                    self.used[t] += 1;
                                }
                                out.push(cx_row);
                                gate = [6, t as u16, N, N];
                                d_cur = 1;
                                continue 'pend;
                            }
                        }
                    }
                }
                break;
            }
            let comp_w = if !omit && gate[0] == 13 && d_cur >= 2 {
                self.find_live(d_cur ^ 1, t)
            } else {
                None
            };
            let next = self.xor(self.vals[t], d_orig);
            self.set(t, next);
            if omit {
                continue;
            }
            if let Some(w) = comp_w {
                self.stats.ccx_live += 1;
                self.used[w] = 0;
                let mut x_cancelled = false;
                for k in (0..self.used[t]).rev() {
                    if self.pending[t][k].delta == 1 {
                        out[self.pending[t][k].pos][0] = 0;
                        self.used[t] -= 1;
                        self.pending[t][k] = self.pending[t][self.used[t]];
                        x_cancelled = true;
                        break;
                    }
                }
                let cx_row = [8, w as u16, t as u16, N];
                if self.used[t] < 8 {
                    self.pending[t][self.used[t]] = Pending {
                        pos: out.len(),
                        delta: self.vals[w],
                    };
                    self.used[t] += 1;
                }
                out.push(cx_row);
                if !x_cancelled {
                    if self.used[t] < 8 {
                        self.pending[t][self.used[t]] = Pending {
                            pos: out.len(),
                            delta: 1,
                        };
                        self.used[t] += 1;
                    }
                    out.push([6, t as u16, N, N]);
                }
                continue;
            }
            if gate[0] != 6 {
                self.used[gate[1] as usize] = 0;
            }
            if gate[0] == 13 {
                self.used[gate[2] as usize] = 0;
                self.stats.after += 1;
            }
            if self.used[t] < 8 {
                let delta = match gate[0] {
                    6 => 1,
                    8 => self.vals[gate[1] as usize],
                    _ => d_cur,
                };
                self.pending[t][self.used[t]] = Pending {
                    pos: out.len(),
                    delta,
                };
                self.used[t] += 1;
            }
            out.push(gate);
        }
        out.retain(|r| r[0] != 0);
        self.stats.out_rows += out.len() as u64;
    }
    pub fn finish(&self) {
        assert!(self.frame.is_empty() && self.saved.is_empty());
    }
}
