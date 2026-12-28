// Exact row sink for our physical NCT stream. A value is an interned Boolean
// expression, bit 0 marks complement. Cache misses only lose opportunities.
// The caller passes the actual declared input qubits, and bypasses the tail.
pub type Row = [u16; 4];
type V = u64;
const N: u16 = u16::MAX;
const W: usize = 633;
const H: usize = 1 << 19;
const HB: usize = 1 << 18;
#[derive(Default, Clone, Copy)]
struct Triple(V, V, V);
#[inline]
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
    product: Vec<[Triple; 4]>,
    decomposition: Vec<Triple>,
    sum: Vec<[Triple; 4]>,
    sum_decomp: Vec<Triple>,
    live: Vec<[u16; 2]>,
    ever_zero: [bool; W],
    dag_equal_on: bool,
    touched: [usize; W],
    saved: Vec<(usize, usize, V)>,
    frame: Vec<usize>,
    bit_vals: Vec<V>,
    bit_touched: Vec<usize>,
    saved_bits: Vec<(usize, usize, V)>,
    bit_frame: Vec<usize>,
    pending: [[Pending; 8]; W],
    used: [usize; W],
    pub stats: Stats,
    pub mode: usize,
    pub clears: usize,
    pub bit: u16,
}
impl Reduce {
    pub fn new_empty() -> Self {
        Self {
            tx: Transfer::new_stub(),
            vals: [0; W],
            next: 0,
            product: Vec::new(),
            decomposition: Vec::new(),
            sum: Vec::new(),
            sum_decomp: Vec::new(),
            live: Vec::new(),
            ever_zero: [true; W],
            dag_equal_on: false,
            touched: [0; W],
            saved: Vec::new(),
            frame: Vec::new(),
            bit_vals: Vec::new(),
            bit_touched: Vec::new(),
            saved_bits: Vec::new(),
            bit_frame: Vec::new(),
            pending: [[Pending::default(); 8]; W],
            used: [0; W],
            stats: Stats::default(),
            mode: 0,
            clears: 0,
            bit: 65532,
        }
    }
    pub fn new(inputs: &[usize]) -> Self {
        Self::new_with_mode(inputs, 3)
    }
    pub fn new_with_mode(inputs: &[usize], mode: usize) -> Self {
        let dag_equal_on = mode >= 4 && TX_DAG_EQUAL.load(std::sync::atomic::Ordering::Relaxed);
        let mut s = Self {
            tx: if mode == 5 { Transfer::new() } else { Transfer::new_stub() },
            vals: [0; W],
            next: 0,
            product: vec![[Triple::default(); 4]; HB],
            decomposition: vec![Triple::default(); H],
            sum: vec![[Triple::default(); 4]; HB],
            sum_decomp: if dag_equal_on { vec![Triple::default(); H] } else { Vec::new() },
            live: vec![[0, 0]; H],
            ever_zero: [true; W],
            dag_equal_on,
            touched: [0; W],
            saved: vec![],
            frame: vec![],
            bit_vals: vec![u64::MAX; 65_536],
            bit_touched: vec![0; 65_536],
            saved_bits: vec![],
            bit_frame: vec![],
            pending: [[Pending::default(); 8]; W],
            used: [0; W],
            stats: Stats::default(),
            mode,
            clears: 0,
            bit: 65532,
        };
        for &w in inputs {
            let v = s.fresh();
            s.set(w, v);
            s.ever_zero[w] = false;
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
        let m = 1u64 << (w % 64);
        if v == 0 {
            self.ever_zero[w] = true;
            self.tx.zeros[w / 64] |= m;
        } else {
            self.tx.zeros[w / 64] &= !m;
        }
        let idx = v as usize & (H - 1);
        let wu = w as u16;
        if self.live[idx][0] != wu {
            self.live[idx][1] = self.live[idx][0];
            self.live[idx][0] = wu;
        }
    }
    #[inline]
    fn bit_get(&mut self, b: usize) -> V {
        let v = self.bit_vals[b];
        if v == u64::MAX {
            let f = self.fresh();
            self.bit_vals[b] = f;
            f
        } else {
            v
        }
    }
    #[inline]
    fn bit_set(&mut self, b: usize, v: V) {
        let level = self.frame.len();
        if self.bit_touched[b] < level {
            let old = self.bit_get(b);
            self.saved_bits.push((b, self.bit_touched[b], old));
            self.bit_touched[b] = level;
        }
        self.bit_vals[b] = v;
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
                self.tx.zeros[w / 64] &= !(1u64 << (w % 64));
            }
        }
        self.saved.truncate(keep);
        let bbase = self.bit_frame.pop().unwrap();
        let bend = self.saved_bits.len();
        let mut bkeep = bbase;
        for j in bbase..bend {
            let (b, prev, old) = self.saved_bits[j];
            self.bit_touched[b] = prev;
            if old != self.bit_vals[b] {
                if prev < self.frame.len() {
                    self.saved_bits[bkeep] = (b, prev, old);
                    bkeep += 1;
                    self.bit_touched[b] = self.frame.len();
                }
                self.bit_vals[b] = self.fresh();
            }
        }
        self.saved_bits.truncate(bkeep);
    }
    #[inline]
    fn xor_put(&mut self, x: V, y: V, z: V) {
        let (a, b) = order(x & !1, y & !1);
        let val = z ^ ((x ^ y) & 1);
        let buck = &mut self.sum[slot(a, b)];
        for e in buck.iter_mut() {
            if e.0 == a && e.1 == b {
                e.2 = val;
                return;
            }
        }
        buck[3] = buck[2];
        buck[2] = buck[1];
        buck[1] = buck[0];
        buck[0] = Triple(a, b, val);
    }
    #[inline]
    fn xor_known(&self, x: V, y: V) -> Option<V> {
        let (a, b) = order(x & !1, y & !1);
        let sign = (x ^ y) & 1;
        if a == 0 {
            return Some(b ^ sign);
        }
        if a == b {
            return Some(sign);
        }
        let buck = &self.sum[slot(a, b)];
        for &Triple(i, j, k) in buck.iter() {
            if a == i && b == j {
                return Some(k ^ sign);
            }
        }
        None
    }
    // If p=a&b, then p^a is exactly a&!b, and p^b is !a&b.
    #[inline]
    fn record_product(&mut self, x: V, y: V, z: V) {
        let (a, b) = order(x, y);
        let buck = &mut self.product[slot(a, b)];
        let mut found = false;
        for e in buck.iter_mut() {
            if e.0 == a && e.1 == b {
                e.2 = z;
                found = true;
                break;
            }
        }
        if !found {
            buck[3] = buck[2];
            buck[2] = buck[1];
            buck[1] = buck[0];
            buck[0] = Triple(a, b, z);
        }
        self.decomposition[(z as usize >> 1) & (H - 1)] = Triple(a, b, z);
    }
    fn factor(&self, z: V) -> Option<(V, V)> {
        if z < 2 {
            return None;
        }
        let Triple(a, b, v) = self.decomposition[(z as usize >> 1) & (H - 1)];
        (v == z).then_some((a, b))
    }
    #[inline]
    fn product_at(&self, x: V, y: V) -> Option<V> {
        let (a, b) = order(x, y);
        if a < 2 {
            return None;
        }
        let buck = &self.product[slot(a, b)];
        for &Triple(i, j, v) in buck.iter() {
            if a == i && b == j {
                return Some(v);
            }
        }
        None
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
        if self.dag_equal_on {
            self.sum_decomp[(z as usize >> 1) & (H - 1)] = Triple(x, y, z);
        }
        self.xor_put(x, y, z);
        self.xor_put(y, z, x);
        self.xor_put(x, z, y);
        z
    }
    pub fn val_of(&self, w: usize) -> u64 {
        self.vals[w]
    }
    fn eval_dag_node(
        &self,
        v: V,
        min_expand: V,
        leaves: &mut [V; 6],
        n_leaves: &mut usize,
        memo_k: &mut [V; 64],
        memo_v: &mut [u64; 64],
        n_memo: &mut usize,
        steps: &mut usize,
        depth: u8,
    ) -> Option<u64> {
        const TT_VARS: [u64; 6] = [
            0xAAAA_AAAA_AAAA_AAAA,
            0xCCCC_CCCC_CCCC_CCCC,
            0xF0F0_F0F0_F0F0_F0F0,
            0xFF00_FF00_FF00_FF00,
            0xFFFF_0000_FFFF_0000,
            0xFFFF_FFFF_0000_0000,
        ];
        if *steps >= 160 {
            return None;
        }
        *steps += 1;
        if v == 0 {
            return Some(0);
        }
        if v == 1 {
            return Some(!0u64);
        }
        let base = v & !1;
        let neg = if (v & 1) != 0 { !0u64 } else { 0 };
        for i in 0..*n_memo {
            if memo_k[i] == base {
                return Some(memo_v[i] ^ neg);
            }
        }
        if depth < 14 && *n_memo < 60 && (depth == 0 || base >= min_expand) {
            let slot_idx = (base as usize >> 1) & (H - 1);
            let dp = self.decomposition[slot_idx];
            let sp = self.sum_decomp[slot_idx];
            let child = if dp.2 == base && (dp.0 & !1) < base && (dp.1 & !1) < base {
                Some((dp.0, dp.1, true))
            } else if sp.2 == base && (sp.0 & !1) < base && (sp.1 & !1) < base {
                Some((sp.0, sp.1, false))
            } else {
                None
            };
            if let Some((c0, c1, is_and)) = child {
                // Speculative expansion: if expanding `base` overflows `<=6` leaves (e.g. a 30-ctrl `kg_hold` `hit`),
                // roll back `(n_leaves, n_memo)` and treat `base` as an uninterpreted leaf variable (100% sound!).
                let saved_leaves = *n_leaves;
                let saved_memo = *n_memo;
                if let Some(ta) = self.eval_dag_node(c0, min_expand, leaves, n_leaves, memo_k, memo_v, n_memo, steps, depth + 1) {
                    if let Some(tb) = self.eval_dag_node(c1, min_expand, leaves, n_leaves, memo_k, memo_v, n_memo, steps, depth + 1) {
                        let res = if is_and { ta & tb } else { ta ^ tb };
                        let m = *n_memo;
                        if m < 64 {
                            memo_k[m] = base;
                            memo_v[m] = res;
                            *n_memo = m + 1;
                        }
                        return Some(res ^ neg);
                    }
                }
                *n_leaves = saved_leaves;
                *n_memo = saved_memo;
                if depth == 0 {
                    return None;
                }
            }
        }
        for i in 0..*n_leaves {
            if leaves[i] == base {
                return Some(TT_VARS[i] ^ neg);
            }
        }
        if *n_leaves < 6 {
            let idx = *n_leaves;
            leaves[idx] = base;
            *n_leaves = idx + 1;
            let tt = TT_VARS[idx];
            let m = *n_memo;
            if m < 64 {
                memo_k[m] = base;
                memo_v[m] = tt;
                *n_memo = m + 1;
            }
            Some(tt ^ neg)
        } else {
            None
        }
    }
    /// Exact <=6-variable Boolean tautology check over the acyclic `decomposition`/`sum_decomp` DAG.
    /// Returns `1` if `x == y` identically, `2` if `x == y ^ 1` identically, `0` otherwise.
    fn eval_dag_equal(&self, x: V, y: V) -> u8 {
        if x < 2 || y < 2 || x == y || x == (y ^ 1) {
            return 0;
        }
        let xb = x & !1;
        let slot_x = (xb as usize >> 1) & (H - 1);
        // Fast filter: only fire when `x` (target value) is an interned AND product (e.g. `z = p & r` in `held_inc`).
        if self.decomposition[slot_x].2 != xb {
            return 0;
        }
        let min_exp = xb.min(y & !1);
        let mut leaves = [0u64; 6];
        let mut n_leaves = 0usize;
        let mut memo_k = [0u64; 64];
        let mut memo_v = [0u64; 64];
        let mut n_memo = 0usize;
        let mut steps = 0usize;
        let Some(tx) = self.eval_dag_node(x, min_exp, &mut leaves, &mut n_leaves, &mut memo_k, &mut memo_v, &mut n_memo, &mut steps, 0) else {
            return 0;
        };
        let Some(ty) = self.eval_dag_node(y, min_exp, &mut leaves, &mut n_leaves, &mut memo_k, &mut memo_v, &mut n_memo, &mut steps, 0) else {
            return 0;
        };
        if tx == ty {
            1
        } else if tx == !ty {
            2
        } else {
            0
        }
    }
    fn and(&mut self, x: V, y: V) -> V {
        let (a, b) = order(x, y);
        if a == 0 || a ^ b == 1 {
            return 0;
        }
        if a == 1 || a == b {
            return b;
        }
        if let Some(z) = self.product_at(a, b) {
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
        let u0 = w0 as usize;
        let u1 = w1 as usize;
        if u0 != t && self.vals[u0] == d {
            Some(u0)
        } else if u1 != t && self.vals[u1] == d {
            Some(u1)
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
            let i = a as usize;
            let j = b as usize;
            if self.mode == 5 && kind != 13 && !(kind == 8 && c == N) {
                self.tx.simple(r, out.len() + 1);
            }
            let (t, d, mut gate) = match kind {
                1 if a >= 0xF000 => {
                    let q = (a - 0xF000) as usize;
                    if q < W {
                        self.used[q] = 0;
                        self.set(q, 0);
                        if self.mode == 5 {
                            let pos = out.len() + 1;
                            self.tx.reads[q] = pos;
                            self.tx.last[q] = pos;
                            self.tx.written[q] = pos;
                        }
                    }
                    out.push(r);
                    continue;
                }
                1 | 2 | 18 => {
                    out.push(r);
                    continue;
                }
                3 => {
                    let bv = if b == N {
                        self.bit_get(i) ^ 1
                    } else {
                        let a_v = self.bit_get(i);
                        let c_v = self.bit_get(b as usize);
                        self.xor(a_v, c_v)
                    };
                    self.bit_set(i, bv);
                    out.push(r);
                    continue;
                }
                4 => {
                    let bv = if b == N {
                        0
                    } else {
                        let a_v = self.bit_get(i);
                        let c_v = self.bit_get(b as usize);
                        self.and(a_v, c_v ^ 1)
                    };
                    self.bit_set(i, bv);
                    out.push(r);
                    continue;
                }
                5 => {
                    let bv = if b == N {
                        1
                    } else {
                        let a_v = self.bit_get(i);
                        let c_v = self.bit_get(b as usize);
                        self.and(a_v ^ 1, c_v ^ 1) ^ 1
                    };
                    self.bit_set(i, bv);
                    out.push(r);
                    continue;
                }
                15 => {
                    self.fence();
                    self.frame.push(self.saved.len());
                    self.bit_frame.push(self.saved_bits.len());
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
                    if b != N {
                        let f = self.fresh();
                        self.bit_set(b as usize, f);
                    }
                    self.stats.hmr += 1;
                    out.push(r);
                    continue;
                }
                6 if b == N => (i, 1, r),
                6 => {
                    self.used[i] = 0;
                    let bv = self.bit_get(b as usize);
                    let next = self.xor(self.vals[i], bv);
                    self.set(i, next);
                    out.push(r);
                    continue;
                }
                8 => {
                    let x = self.vals[i];
                    if c == N && self.mode == 5 {
                        if x == 0 {
                            self.stats.cx_false += 1;
                            continue;
                        }
                        let y = self.vals[j];
                        let sc_mode = if x == y && y >= 2 {
                            1u8
                        } else if x == (y ^ 1) && y >= 2 {
                            2u8
                        } else {
                            0u8
                        };
                        if sc_mode != 0 && self.tx.try_swap_clear(a, b, sc_mode == 2, self.frame.len(), out) {
                            self.set(j, if sc_mode == 1 { 0 } else { 1 });
                            continue;
                        }
                        self.tx.simple(r, out.len() + 1);
                        if sc_mode != 0 {
                            self.set(j, if sc_mode == 1 { 0 } else { 1 });
                            out.push(r);
                            continue;
                        }
                        (j, x, r)
                    } else if (2..=4).contains(&self.mode) && x == 0 {
                        self.stats.cx_false += 1;
                        continue;
                    } else if c != N {
                        self.used[i] = 0;
                        self.used[j] = 0;
                        let bv = self.bit_get(c as usize);
                        let prod = self.and(x, bv);
                        let next = self.xor(self.vals[j], prod);
                        self.set(j, next);
                        out.push(r);
                        continue;
                    } else if (2..=4).contains(&self.mode) && x == 1 {
                        self.stats.cx_one += 1;
                        (j, 1, [6, b, N, N])
                    } else {
                        (j, x, r)
                    }
                }
                13 if self.mode == 5 => {
                    let value = self.and(self.vals[i], self.vals[j]);
                    let ct = c as usize;
                    let depth = self.frame.len();
                    let dag_eq = if self.dag_equal_on
                        && depth <= self.tx.loan_max_depth
                        && self.tx.total_hmr() < self.tx.cap
                        && self.ever_zero[ct]
                        && self.vals[ct] != value
                        && self.vals[ct] != (value ^ 1)
                    {
                        self.eval_dag_equal(self.vals[ct], value)
                    } else {
                        0
                    };
                    let live_w = if dag_eq == 0 && self.tx.allow_live_clear && value >= 2 && self.vals[ct] != value && self.vals[ct] != (value ^ 1) {
                        self.xor_known(self.vals[ct], value)
                            .filter(|&u| u >= 2)
                            .and_then(|u| self.find_live(u, ct))
                    } else {
                        None
                    };
                    self.tx.ccx(r, value, &self.vals, live_w, dag_eq, depth, out);
                    let next = if dag_eq == 1 {
                        0
                    } else if dag_eq == 2 {
                        1
                    } else {
                        self.xor(self.vals[ct], value)
                    };
                    self.set(ct, next);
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
            let dag_eq_m = if self.mode >= 4 && self.dag_equal_on && gate[0] == 13 && self.ever_zero[t] && self.vals[t] != d && self.vals[t] != (d ^ 1) {
                self.eval_dag_equal(self.vals[t], d)
            } else {
                0
            };
            // Pending entries toggle t, no intervening operation observes t,
            // and run on the very same mask. Their effects combine by XOR.
            if self.mode >= 4 && gate[0] == 13 && (self.vals[t] == d || dag_eq_m == 1) {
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
                let next = if dag_eq_m == 1 {
                    0
                } else if dag_eq_m == 2 {
                    1
                } else {
                    self.xor(self.vals[t], d)
                };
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
            let no_cw = crate::point_add::algebra::OPS_NO_COMP_W_EXPAND.load(std::sync::atomic::Ordering::Relaxed);
            let has_pend_x = (0..self.used[t]).any(|k| self.pending[t][k].delta == 1);
            let comp_w = if !omit && gate[0] == 13 && d_cur >= 2 && (!no_cw || has_pend_x) {
                self.find_live(d_cur ^ 1, t)
            } else {
                None
            };
            let next = if dag_eq_m == 1 {
                0
            } else if dag_eq_m == 2 {
                1
            } else {
                self.xor(self.vals[t], d_orig)
            };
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
