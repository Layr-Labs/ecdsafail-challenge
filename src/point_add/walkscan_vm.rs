//! Gate emitter for the scans: gates go to the output, or into the innermost open capture (a recorded sub-circuit that is
//! replayed forwards or backwards: every gate is its own inverse).  Plus the adder family the scan trace is written in.
use super::Row;
use std::sync::atomic::AtomicBool;
const NONE: u16 = u16::MAX;
/// Exact `0`-lambda Scan I' inner-loop switch: Hybrid `TTK-Lo(k_lo)` + `Cuccaro-Hi` (saves `-6.11M` ops, `0` Hmr, `0` CCX).
pub static WS_IP_HYBRID_TTKLO: AtomicBool = AtomicBool::new(false);
/// Exact `0`-lambda Scan I / B' clean-zero-slice reload switch (elides `3*kc` CX per clean-zero bit; saves `-2.69M` ops, `0` Hmr, `0` CCX).
pub static WS_ZERO_MAJ_RELOAD: AtomicBool = AtomicBool::new(false);
/// Exact `0`-lambda `0`-Hmr controlled Cuccaro MSB 1-CCX completion (`ctrl >= 0, cout < 0`: saves `-3` CCX, `-5` raw ops per call!).
pub static WS_CTRL_MSB_1CCX: AtomicBool = AtomicBool::new(true);
/// Exact `0`-lambda `0`-Hmr `mcx_kg` P02 optimization: omit X-wrap on the last step targeting `t != 0` when `k >= 4` (-1 X per call!).
pub static VM_MCX_KG_P02: AtomicBool = AtomicBool::new(true);
/// Exact `0`-lambda `0`-Hmr `GF(2)`-linear Gray-code hit counter (`1` CX/step vs `~2` CX/step; exact unitary match across 0/1/multi-hits!).
pub static WS_GRAY_CTR: AtomicBool = AtomicBool::new(true);
/// run-time constant load: one classically conditioned X / CX per lane; ids are bit ids + 2 (1 = no gate, 0 = unconditioned)
pub struct Krt { pub lanes: Vec<u16>, pub ids: Vec<u32>, pub ctl: i32 }
#[derive(Default)]
pub struct Block { g: Vec<u64>, krt: Vec<Krt> }
pub struct Vm<'a> { out: &'a mut dyn FnMut(Row), caps: Vec<Block>, pub next_bit: u32, pub meas: Vec<u16> }
const KRT_TAG: u64 = 1 << 63;
#[inline] fn pack(a: u16, b: u16, t: u16) -> u64 { ((a as u64) << 32) | ((b as u64) << 16) | t as u64 }
impl<'a> Vm<'a> {
    pub fn new(out: &'a mut dyn FnMut(Row), bit0: u32) -> Vm<'a> { Vm { out, caps: Vec::new(), next_bit: bit0, meas: Vec::new() } }
    #[inline] pub fn rec(&mut self, r: Row) { (self.out)(r); }
    #[inline] pub fn x(&mut self, t: u16) { if let Some(b) = self.caps.last_mut() { b.g.push(pack(NONE, NONE, t)); } else { (self.out)([6, t, NONE, NONE]); } }
    #[inline] pub fn cx(&mut self, c: u16, t: u16) { debug_assert!(c != t); if let Some(b) = self.caps.last_mut() { b.g.push(pack(NONE, c, t)); } else { (self.out)([8, c, t, NONE]); } }
    #[inline] pub fn ccx(&mut self, a: u16, b2: u16, t: u16) { debug_assert!(a != b2 && a != t && b2 != t); if let Some(b) = self.caps.last_mut() { b.g.push(pack(a, b2, t)); } else { (self.out)([13, a, b2, t]); } }
    pub fn krt(&mut self, lanes: &[u16], ids: &[u32], ctl: i32) {
        if let Some(b) = self.caps.last_mut() { b.g.push(KRT_TAG | b.krt.len() as u64); b.krt.push(Krt { lanes: lanes.to_vec(), ids: ids.to_vec(), ctl }); return; }
        for i in 0..lanes.len() { let id = if i < ids.len() { ids[i] } else { 1 }; if id == 1 { continue; } let cb = if id == 0 { NONE } else { (id - 2) as u16 };
            if ctl >= 0 { (self.out)([8, ctl as u16, lanes[i], cb]); } else { (self.out)([6, lanes[i], cb, NONE]); } } }
    pub fn hmr(&mut self, q: u16) { assert!(self.caps.is_empty(), "measurement inside a capture"); let b = self.next_bit as u16; self.next_bit += 1; self.meas.push(b); (self.out)([12, q, b, NONE]); }
    pub fn zif(&mut self, m: usize, q: u16) { assert!(self.caps.is_empty()); let b = self.meas[m]; (self.out)([7, q, b, NONE]); }
    pub fn czif(&mut self, m: usize, a: u16, b: u16) { assert!(self.caps.is_empty()); let bit = self.meas[m]; (self.out)([9, a, b, bit]); }
    pub fn cap_begin(&mut self) { self.caps.push(Block::default()); }
    pub fn cap_end(&mut self) -> Block { self.caps.pop().expect("capture") }
    pub fn capturing(&self) -> bool { !self.caps.is_empty() }
    pub fn play(&mut self, b: &Block, rev: bool) { let n = b.g.len();
        for k in 0..n { let z = b.g[if rev { n - 1 - k } else { k }];
            if z & KRT_TAG != 0 { let e = &b.krt[(z & 0xffff_ffff) as usize]; self.krt(&e.lanes, &e.ids, e.ctl); continue; }
            let (a, c, t) = ((z >> 32) as u16, (z >> 16) as u16, z as u16); if a != NONE { self.ccx(a, c, t); } else if c != NONE { self.cx(c, t); } else { self.x(t); } } }
    // ---- the adder family (Cuccaro ripple): b += a, a restored, c0 clean
    #[inline] fn maj(&mut self, x: u16, y: u16, z: u16) { self.cx(z, y); self.cx(z, x); self.ccx(x, y, z); }
    #[inline] fn maj_inv(&mut self, x: u16, y: u16, z: u16) { self.ccx(x, y, z); self.cx(z, x); self.cx(z, y); }
    #[inline] fn uma(&mut self, x: u16, y: u16, z: u16) { self.ccx(x, y, z); self.cx(z, x); self.cx(x, y); }
    #[inline] fn uma_c(&mut self, c: u16, x: u16, y: u16, z: u16) { self.ccx(x, y, z); self.cx(z, x); self.cx(z, y); self.ccx(c, z, y); self.ccx(c, x, y); }
    #[inline] fn uma_inv(&mut self, x: u16, y: u16, z: u16) { self.cx(x, y); self.cx(z, x); self.ccx(x, y, z); }
    #[inline] fn uma_c_inv(&mut self, c: u16, x: u16, y: u16, z: u16) { self.ccx(c, x, y); self.ccx(c, z, y); self.cx(z, y); self.cx(z, x); self.ccx(x, y, z); }
    pub fn xs(&mut self, r: &[u16]) { for &q in r { self.x(q); } }
    /// Controlled TTK ripple adder: `if ctl: b += a mod 2^n` (plus `cout ^= ctl & carry_out` if `cout >= 0`, using clean `c0`).
    /// Uses `3n - 2` CCX (`cout < 0`) or `3n + 2` CCX (`cout >= 0`), strictly dominating Cuccaro `4n` CCX with `0` Hmr!
    pub fn ttk_ctrl_add(&mut self, ctl: u16, a: &[u16], b: &[u16], c0: u16, cout: i32) {
        let n = a.len();
        assert!(b.len() == n && n > 0, "ttk_ctrl_add widths");
        if n == 1 {
            if cout >= 0 {
                self.ccx(a[0], b[0], c0);
                self.ccx(ctl, c0, cout as u16);
                self.ccx(a[0], b[0], c0);
            }
            self.ccx(ctl, a[0], b[0]);
            return;
        }
        for i in 1..n { self.cx(a[i], b[i]); }
        if cout >= 0 { self.ccx(ctl, a[n - 1], cout as u16); }
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 { self.ccx(b[i], a[i], a[i + 1]); }
        if cout >= 0 {
            self.ccx(b[n - 1], a[n - 1], c0);
            self.ccx(ctl, c0, cout as u16);
            self.ccx(b[n - 1], a[n - 1], c0);
        }
        self.ccx(ctl, a[n - 1], b[n - 1]);
        for i in (0..n - 1).rev() {
            self.ccx(b[i], a[i], a[i + 1]);
            self.ccx(ctl, a[i], b[i]);
        }
        for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
        for i in 1..n { self.cx(a[i], b[i]); }
    }
    /// Exact adjoint of `ttk_ctrl_add(ctl, a, b, _, -1)`: `if ctl: b -= a mod 2^n` (`3n - 2` CCX, `0` Hmr).
    pub fn ttk_ctrl_sub(&mut self, ctl: u16, a: &[u16], b: &[u16]) {
        let n = a.len();
        assert!(b.len() == n && n > 0, "ttk_ctrl_sub widths");
        if n == 1 {
            self.ccx(ctl, a[0], b[0]);
            return;
        }
        for i in 1..n { self.cx(a[i], b[i]); }
        for i in (1..n - 1).rev() { self.cx(a[i], a[i + 1]); }
        for i in 0..n - 1 {
            self.ccx(ctl, a[i], b[i]);
            self.ccx(b[i], a[i], a[i + 1]);
        }
        self.ccx(ctl, a[n - 1], b[n - 1]);
        for i in (0..n - 1).rev() { self.ccx(b[i], a[i], a[i + 1]); }
        for i in 1..n - 1 { self.cx(a[i], a[i + 1]); }
        for i in 1..n { self.cx(a[i], b[i]); }
    }
    pub fn add(&mut self, a: &[u16], b: &[u16], c0: u16, ctrl: i32, cout: i32) { let n = a.len(); assert!(b.len() == n && n > 0, "add widths");
        if ctrl < 0 && cout < 0 {
            if n == 1 { self.cx(c0, b[0]); self.cx(a[0], b[0]); return; }
            self.maj(c0, b[0], a[0]); for i in 1..n - 1 { self.maj(a[i - 1], b[i], a[i]); }
            let prev = a[n - 2];
            self.cx(prev, b[n - 1]); self.cx(a[n - 1], b[n - 1]);
            for i in (1..n - 1).rev() { self.uma(a[i - 1], b[i], a[i]); }
            self.uma(c0, b[0], a[0]); return;
        }
        if ctrl >= 0 && cout < 0 && WS_CTRL_MSB_1CCX.load(std::sync::atomic::Ordering::Relaxed) {
            let ctl = ctrl as u16;
            if n == 1 {
                self.cx(c0, a[0]);
                self.ccx(ctl, a[0], b[0]);
                self.cx(c0, a[0]);
                return;
            }
            self.maj(c0, b[0], a[0]);
            for i in 1..n - 1 { self.maj(a[i - 1], b[i], a[i]); }
            let prev = a[n - 2];
            self.cx(prev, a[n - 1]);
            self.ccx(ctl, a[n - 1], b[n - 1]);
            self.cx(prev, a[n - 1]);
            for i in (1..n - 1).rev() { self.uma_c(ctl, a[i - 1], b[i], a[i]); }
            self.uma_c(ctl, c0, b[0], a[0]);
            return;
        }
        self.maj(c0, b[0], a[0]); for i in 1..n { self.maj(a[i - 1], b[i], a[i]); }
        if cout >= 0 { if ctrl >= 0 { self.ccx(ctrl as u16, a[n - 1], cout as u16); } else { self.cx(a[n - 1], cout as u16); } }
        for i in (1..n).rev() { if ctrl >= 0 { self.uma_c(ctrl as u16, a[i - 1], b[i], a[i]); } else { self.uma(a[i - 1], b[i], a[i]); } }
        if ctrl >= 0 { self.uma_c(ctrl as u16, c0, b[0], a[0]); } else { self.uma(c0, b[0], a[0]); } }
    /// Uncontrolled ripple adder `b += a mod 2^n` with `L4(G=1)` bit-0 half-adder Gidney MBU using clean `c0 == |0>`
    /// and reusable classical scratch bit `sb` (cleared once by caller via `BitStore0(sb)` at scan exit).
    /// Saves `1` CCX and `2` raw ops (`~1.22` post ops) per call for `+1` Hmr and `0` extra ancillas beyond `c0`!
    pub fn add_mbu_bit0(&mut self, a: &[u16], b: &[u16], c0: u16, sb: u16) {
        assert!(self.caps.is_empty(), "add_mbu_bit0 inside capture");
        let n = a.len();
        assert!(b.len() == n && n >= 2, "add_mbu_bit0 widths");
        self.ccx(a[0], b[0], c0);
        self.add(&a[1..n], &b[1..n], c0, -1, -1);
        (self.out)([12, c0, sb, NONE]);
        (self.out)([9, a[0], b[0], sb]);
        self.cx(a[0], b[0]);
    }
    /// Exact Hybrid Gidney-MBU (`s = min(anc.len(), n - 1)` bottom bits) + Cuccaro (`n - s` upper bits)
    /// uncontrolled ripple adder `b += a mod 2^n`, using structurally clean `|0>` ancillas `anc[0..s]`
    /// and reusable classical scratch bit `sb` (cleared once by caller via `BitStore0(sb)` at scan exit).
    /// Exact unitary match to `Vm::add(a, b, anc[0], -1, -1)` across all `2^(2n)` input basis states:
    /// saves `s` CCX for `+s` Hmr (`-1.000 T/Hmr`; `-2` raw ops on bit `0`, `+3` raw ops per level `1..s`).
    pub fn add_mbu_gidney(&mut self, a: &[u16], b: &[u16], anc: &[u16], sb: u16) {
        assert!(self.caps.is_empty(), "add_mbu_gidney inside capture");
        let n = a.len();
        assert!(b.len() == n && n >= 2 && !anc.is_empty(), "add_mbu_gidney widths");
        let s = anc.len().min(n - 1);
        self.ccx(a[0], b[0], anc[0]);
        for i in 1..s {
            let cin = anc[i - 1];
            self.cx(cin, a[i]);
            self.cx(cin, b[i]);
            self.ccx(a[i], b[i], anc[i]);
            self.cx(cin, anc[i]);
        }
        if s < n - 1 {
            self.add(&a[s..n], &b[s..n], anc[s - 1], -1, -1);
        } else {
            let cin = anc[n - 2];
            self.cx(cin, b[n - 1]);
            self.cx(a[n - 1], b[n - 1]);
        }
        for i in (1..s).rev() {
            let cin = anc[i - 1];
            self.cx(cin, anc[i]);
            (self.out)([12, anc[i], sb, NONE]);
            (self.out)([9, a[i], b[i], sb]);
            self.cx(cin, a[i]);
            self.cx(a[i], b[i]);
        }
        (self.out)([12, anc[0], sb, NONE]);
        (self.out)([9, a[0], b[0], sb]);
        self.cx(a[0], b[0]);
    }
    pub fn sub(&mut self, a: &[u16], b: &[u16], c0: u16, ctrl: i32, cout: i32) {
        if cout >= 0 { self.xs(b); self.add(a, b, c0, ctrl, cout); self.xs(b); return; }
        let n = a.len(); assert!(b.len() == n && n > 0, "sub widths");
        if ctrl < 0 {
            if n == 1 { self.cx(a[0], b[0]); self.cx(c0, b[0]); return; }
            self.uma_inv(c0, b[0], a[0]);
            for i in 1..n - 1 { self.uma_inv(a[i - 1], b[i], a[i]); }
            let prev = a[n - 2];
            self.cx(a[n - 1], b[n - 1]); self.cx(prev, b[n - 1]);
            for i in (1..n - 1).rev() { self.maj_inv(a[i - 1], b[i], a[i]); }
            self.maj_inv(c0, b[0], a[0]); return;
        }
        if WS_CTRL_MSB_1CCX.load(std::sync::atomic::Ordering::Relaxed) {
            let ctl = ctrl as u16;
            if n == 1 {
                self.cx(c0, a[0]);
                self.ccx(ctl, a[0], b[0]);
                self.cx(c0, a[0]);
                return;
            }
            self.uma_c_inv(ctl, c0, b[0], a[0]);
            for i in 1..n - 1 { self.uma_c_inv(ctl, a[i - 1], b[i], a[i]); }
            let prev = a[n - 2];
            self.cx(prev, a[n - 1]);
            self.ccx(ctl, a[n - 1], b[n - 1]);
            self.cx(prev, a[n - 1]);
            for i in (1..n - 1).rev() { self.maj_inv(a[i - 1], b[i], a[i]); }
            self.maj_inv(c0, b[0], a[0]);
            return;
        }
        self.uma_c_inv(ctrl as u16, c0, b[0], a[0]);
        for i in 1..n { self.uma_c_inv(ctrl as u16, a[i - 1], b[i], a[i]); }
        for i in (1..n).rev() { self.maj_inv(a[i - 1], b[i], a[i]); } self.maj_inv(c0, b[0], a[0]); }
    pub fn carry(&mut self, a: &[u16], b: &[u16], c0: u16, flag: u16, ctrl: i32) { let n = a.len(); assert!(b.len() == n && n > 0, "carry widths");
        self.maj(c0, b[0], a[0]); for i in 1..n { self.maj(a[i - 1], b[i], a[i]); }
        if ctrl >= 0 { self.ccx(ctrl as u16, a[n - 1], flag); } else { self.cx(a[n - 1], flag); }
        for i in (1..n).rev() { self.maj_inv(a[i - 1], b[i], a[i]); } self.maj_inv(c0, b[0], a[0]); }
    pub fn gt(&mut self, a: &[u16], b: &[u16], c0: u16, flag: u16, ctrl: i32) { let n = a.len(); assert!(b.len() == n, "gt widths");
        self.xs(b); self.maj(c0, b[0], a[0]); for i in 1..n { self.maj(a[i - 1], b[i], a[i]); }
        if ctrl >= 0 { self.ccx(ctrl as u16, a[n - 1], flag); } else { self.cx(a[n - 1], flag); }
        for i in (1..n).rev() { self.maj_inv(a[i - 1], b[i], a[i]); } self.maj_inv(c0, b[0], a[0]); self.xs(b); }
    pub fn swap(&mut self, a: u16, b: u16) { self.cx(a, b); self.cx(b, a); self.cx(a, b); }
    /// lane i -> lane i + 1 (top lane wraps to lane 0)
    pub fn rot1_up(&mut self, reg: &[u16]) { for i in (1..reg.len()).rev() { self.swap(reg[i], reg[i - 1]); } }
    // ---- scan macros
    pub fn fan(&mut self, ctl: u16, r: &[u16]) { for &q in r { self.cx(ctl, q); } }
    /// C += ctl with clean carry lanes
    pub fn cinc_clean(&mut self, ctl: u16, c: &[u16], anc: &[u16]) { let n = c.len(); if n == 0 { return; }
        if n > 1 { self.ccx(ctl, c[0], anc[0]); for i in 1..n - 1 { self.ccx(anc[i - 1], c[i], anc[i]); }
            for i in (1..n).rev() { self.cx(anc[i - 1], c[i]); if i >= 2 { self.ccx(anc[i - 2], c[i - 1], anc[i - 1]); } else { self.ccx(ctl, c[0], anc[0]); } } }
        self.cx(ctl, c[0]); }
    /// target ^= [all controls are 1], with borrowed lanes d (|d| = |ctrl| - 2): Barenco V-chain, run twice
    pub fn mcx(&mut self, ctrl: &[u16], target: u16, d: &[u16]) { let k = ctrl.len();
        match k { 0 => self.x(target), 1 => self.cx(ctrl[0], target), 2 => self.ccx(ctrl[0], ctrl[1], target),
            _ => for _ in 0..2 { self.ccx(ctrl[k - 1], d[k - 3], target); for i in (2..=k - 2).rev() { self.ccx(ctrl[i], d[i - 2], d[i - 1]); } self.ccx(ctrl[0], ctrl[1], d[0]); for i in 2..=k - 2 { self.ccx(ctrl[i], d[i - 2], d[i - 1]); } } } }
    /// target ^= [all controls are 1] with ONE lane z that is 0 on entry (Khattar-Gidney, arXiv 2407.17966v2 sec 5.1-5.2): 2k - 3 Toffoli instead of 4(k - 2).
    /// Lane 0 = z, lanes 1..=k = the controls; a lane is "marked" while it holds a conditionally clean value.  Greedy schedule: the rightmost marked lane t that has two
    /// unmarked lanes x < y to its right gets t ^= x & y (then t ^= 1 unless t is z); x and y become marked.  After k - 2 steps two unmarked lanes remain and their
    /// product is the AND of all controls: one Toffoli onto the target, then the schedule is undone gate by gate.  z and every control return exactly (borrowed, never dirty-assumed);
    /// the target gets the XOR of the AND, nothing else changes.  Only X / CX / CCX.  Wrong (not merely dirty) if z is not 0 on entry.
    pub fn mcx_kg(&mut self, ctrl: &[u16], target: u16, z: u16) { let k = ctrl.len();
        assert!(k >= 3 && z != target && !ctrl.contains(&z) && !ctrl.contains(&target), "mcx_kg lanes");
        let (ops, rest) = kg_schedule(k); let mut ln: Vec<u16> = Vec::with_capacity(k + 1); ln.push(z); ln.extend_from_slice(ctrl);
        if VM_MCX_KG_P02.load(std::sync::atomic::Ordering::Relaxed) && k >= 4 {
            // Exact Khattar-Gidney P02: the last op `(t_last, x_last, y_last)` writes to `ln[t_last] == ln[rest.0 | rest.1]`
            // and is immediately followed by `ccx(ln[rest.0], ln[rest.1], target)` then undone.
            // Since `t_last != 0` is toggled `1 -> 0` (if `x&y=1`) before `X`, `X(t_last)` turns it into `1` iff `x&y=1`;
            // replacing `X(t_last); CCX(rest0, rest1, target); X(t_last)` with `CX(other, target); CCX(rest0, rest1, target)`
            // saves `1` raw X gate per call (exact unitary identity on all `2^(k+1)` basis states!).
            let last_idx = ops.len() - 1;
            let (t_last, _, _) = ops[last_idx];
            if t_last != 0 && (t_last == rest.0 || t_last == rest.1) {
                let other = if t_last == rest.0 { rest.1 } else { rest.0 };
                for (idx, &(t, x, y)) in ops.iter().enumerate() {
                    self.ccx(ln[x], ln[y], ln[t]);
                    if t != 0 && idx != last_idx { self.x(ln[t]); }
                }
                self.cx(ln[other], target);
                self.ccx(ln[rest.0], ln[rest.1], target);
                for (idx, &(t, x, y)) in ops.iter().enumerate().rev() {
                    if t != 0 && idx != last_idx { self.x(ln[t]); }
                    self.ccx(ln[x], ln[y], ln[t]);
                }
                return;
            }
        }
        for &(t, x, y) in ops.iter() { self.ccx(ln[x], ln[y], ln[t]); if t != 0 { self.x(ln[t]); } }
        self.ccx(ln[rest.0], ln[rest.1], target);
        for &(t, x, y) in ops.iter().rev() { if t != 0 { self.x(ln[t]); } self.ccx(ln[x], ln[y], ln[t]); } }
    /// Exact Khattar-Gidney MCX with measurement-based uncomputation of `ops[0] = (0, 1, 2)` (`z = ctrl[0] & ctrl[1]`).
    /// Since `z` enters at `|0>` and is never targeted by `ops[1..]` or the middle gate, reversing `ops[1..]` restores
    /// `ctrl[0..k]` verbatim while `z == ctrl[0] & ctrl[1]`, so replacing the final `ccx(ctrl[0], ctrl[1], z)` with
    /// `Hmr(z, sb); CZ_c(ctrl[0], ctrl[1], sb)` saves `1` CCX for `+1` op (`1.000 op/T`) with exact `|0>` & phase cleanup.
    pub fn mcx_kg_hmr(&mut self, ctrl: &[u16], target: u16, z: u16, sb: u16) {
        assert!(self.caps.is_empty(), "mcx_kg_hmr inside capture");
        let k = ctrl.len();
        assert!(k >= 3 && z != target && !ctrl.contains(&z) && !ctrl.contains(&target), "mcx_kg_hmr lanes");
        let (ops, rest) = kg_schedule(k);
        debug_assert_eq!(ops[0], (0, 1, 2), "kg_schedule ops[0] must target z=0");
        let mut ln: Vec<u16> = Vec::with_capacity(k + 1);
        ln.push(z);
        ln.extend_from_slice(ctrl);
        if VM_MCX_KG_P02.load(std::sync::atomic::Ordering::Relaxed) && k >= 4 {
            let last_idx = ops.len() - 1;
            let (t_last, _, _) = ops[last_idx];
            if t_last != 0 && (t_last == rest.0 || t_last == rest.1) {
                let other = if t_last == rest.0 { rest.1 } else { rest.0 };
                for (idx, &(t, x, y)) in ops.iter().enumerate() {
                    self.ccx(ln[x], ln[y], ln[t]);
                    if t != 0 && idx != last_idx { self.x(ln[t]); }
                }
                self.cx(ln[other], target);
                self.ccx(ln[rest.0], ln[rest.1], target);
                for (idx, &(t, x, y)) in ops.iter().enumerate().rev() {
                    if t != 0 && idx != last_idx { self.x(ln[t]); }
                    if idx == 0 {
                        (self.out)([12, z, sb, NONE]);
                        (self.out)([9, ln[x], ln[y], sb]);
                    } else {
                        self.ccx(ln[x], ln[y], ln[t]);
                    }
                }
                return;
            }
        }
        for &(t, x, y) in ops.iter() { self.ccx(ln[x], ln[y], ln[t]); if t != 0 { self.x(ln[t]); } }
        self.ccx(ln[rest.0], ln[rest.1], target);
        for (idx, &(t, x, y)) in ops.iter().enumerate().rev() {
            if t != 0 { self.x(ln[t]); }
            if idx == 0 {
                (self.out)([12, z, sb, NONE]);
                (self.out)([9, ln[x], ln[y], sb]);
            } else {
                self.ccx(ln[x], ln[y], ln[t]);
            }
        }
    }
    /// Multi-controlled X using `s = min(anc.len(), ctrl.len() - 2)` structurally proven clean `|0>` ancillas
    /// plus clean `z` and classical scratch bit `sb` (cleared once by caller via `BitStore0(sb)` at scan exit).
    /// Saves exactly `s` CCX and `s` ops for `+s` Hmr (`-1.000 T/Hmr`, `-1.000 ops/Hmr`) with exact `|0>` & phase cleanup.
    pub fn mcx_clean_hmr(&mut self, ctrl: &[u16], target: u16, z: u16, anc: &[u16], sb: u16) {
        assert!(self.caps.is_empty(), "mcx_clean_hmr inside capture");
        let k = ctrl.len();
        let s = anc.len().min(k.saturating_sub(2));
        if s == 0 {
            self.mcx_kg(ctrl, target, z);
            return;
        }
        debug_assert!(!anc[..s].contains(&target) && !anc[..s].contains(&z));
        self.ccx(ctrl[0], ctrl[1], anc[0]);
        for j in 1..s {
            self.ccx(anc[j - 1], ctrl[j + 1], anc[j]);
        }
        let rem_len = k - s;
        if rem_len == 2 {
            self.ccx(anc[s - 1], ctrl[k - 1], target);
        } else {
            let mut inner = Vec::with_capacity(rem_len);
            inner.push(anc[s - 1]);
            inner.extend_from_slice(&ctrl[s + 1..]);
            self.mcx_kg_hmr(&inner, target, z, sb);
        }
        for j in (1..s).rev() {
            (self.out)([12, anc[j], sb, NONE]);
            (self.out)([9, anc[j - 1], ctrl[j + 1], sb]);
        }
        (self.out)([12, anc[0], sb, NONE]);
        (self.out)([9, ctrl[0], ctrl[1], sb]);
    }
    /// Hybrid multi-controlled X using `hmr_anc` (MBU Hmr+CZ uncompute: `-1` CCX, `-1` op per Hmr)
    /// PLUS `ccx_anc` (clean `|0>` CCX-uncompute: `0` Hmr, `0` ΔCCX, `-2` exact X gates per ancilla vs `mcx_kg`!),
    /// falling back to `mcx_kg` on the remaining controls. All `hmr_anc` & `ccx_anc` must be structurally clean `|0>`.
    pub fn mcx_clean_hybrid(
        &mut self,
        ctrl: &[u16],
        target: u16,
        z: u16,
        hmr_anc: &[u16],
        ccx_anc: &[u16],
        sb: u16,
    ) {
        let k = ctrl.len();
        let s_hmr = hmr_anc.len().min(k.saturating_sub(2));
        if s_hmr > 0 {
            assert!(self.caps.is_empty(), "mcx_clean_hybrid(hmr) inside capture");
        }
        let s_ccx = ccx_anc.len().min(k.saturating_sub(2 + s_hmr));
        let s_tot = s_hmr + s_ccx;
        if s_tot == 0 {
            self.mcx_kg(ctrl, target, z);
            return;
        }
        let mut all_anc: Vec<u16> = Vec::with_capacity(s_tot);
        all_anc.extend_from_slice(&hmr_anc[..s_hmr]);
        all_anc.extend_from_slice(&ccx_anc[..s_ccx]);
        debug_assert!(!all_anc.contains(&target) && !all_anc.contains(&z));
        self.ccx(ctrl[0], ctrl[1], all_anc[0]);
        for j in 1..s_tot {
            self.ccx(all_anc[j - 1], ctrl[j + 1], all_anc[j]);
        }
        let rem_len = k - s_tot;
        if rem_len == 2 {
            self.ccx(all_anc[s_tot - 1], ctrl[k - 1], target);
        } else {
            let mut inner = Vec::with_capacity(rem_len);
            inner.push(all_anc[s_tot - 1]);
            inner.extend_from_slice(&ctrl[s_tot + 1..]);
            if s_hmr > 0 {
                self.mcx_kg_hmr(&inner, target, z, sb);
            } else {
                self.mcx_kg(&inner, target, z);
            }
        }
        for j in (s_hmr..s_tot).rev() {
            if j > 0 {
                self.ccx(all_anc[j - 1], ctrl[j + 1], all_anc[j]);
            } else {
                self.ccx(ctrl[0], ctrl[1], all_anc[0]);
            }
        }
        if s_hmr > 0 {
            for j in (1..s_hmr).rev() {
                (self.out)([12, all_anc[j], sb, NONE]);
                (self.out)([9, all_anc[j - 1], ctrl[j + 1], sb]);
            }
            (self.out)([12, all_anc[0], sb, NONE]);
            (self.out)([9, ctrl[0], ctrl[1], sb]);
        }
    }
    /// 1-time block-start encode for `ttk_lo_cuccaro_hi_1wire` (`a[0..n], b[0..n]`, low `k_lo >= 3` untouched bits).
    pub fn ttk_lo_encode_1wire(&mut self, a: &[u16], b: &[u16], k_lo: usize, ak_copy: u16) {
        assert!(k_lo >= 3 && k_lo < a.len() && a.len() == b.len());
        self.cx(a[k_lo - 2], ak_copy);
        for i in 1..k_lo {
            self.cx(a[i], b[i]);
        }
        for i in (1..k_lo - 2).rev() {
            self.cx(a[i], a[i + 1]);
        }
    }
    /// 1-time block-end decode (exact inverse of `ttk_lo_encode_1wire`).
    pub fn ttk_lo_decode_1wire(&mut self, a: &[u16], b: &[u16], k_lo: usize, ak_copy: u16) {
        assert!(k_lo >= 3 && k_lo < a.len() && a.len() == b.len());
        for i in 1..k_lo - 2 {
            self.cx(a[i], a[i + 1]);
        }
        for i in 1..k_lo {
            self.cx(a[i], b[i]);
        }
        self.cx(a[k_lo - 2], ak_copy);
    }
    /// Exact 1-wire-assisted Hybrid `TTK-Lo(0..k_lo) + Cuccaro-Hi(k_lo..n)` inner loop adder:
    /// Adds `b += a mod 2^n` assuming `b[k_lo..n]` is plain and `a[0..k_lo], b[0..k_lo], ak_copy` are in
    /// `ttk_lo_encode_1wire` form; restores `c0 == |0>`, updates plain `b[k_lo..n]`, preserves encoded low slice.
    /// Exact cost: `2n - 2` CCX + `4n - 3*k_lo + 2` CX = `6n - 3*k_lo` ops (saves `3*k_lo - 8` ops/step vs `Cuccaro_z0`).
    pub fn ttk_lo_cuccaro_hi_1wire(&mut self, a: &[u16], b: &[u16], k_lo: usize, c0: u16, ak_copy: u16) {
        let n = a.len();
        assert!(k_lo >= 3 && k_lo < n && b.len() == n);
        self.cx(a[k_lo - 1], c0);
        self.cx(ak_copy, a[k_lo - 1]);
        for i in 0..k_lo - 1 {
            self.ccx(b[i], a[i], a[i + 1]);
        }
        self.ccx(b[k_lo - 1], a[k_lo - 1], c0);
        let m = n - k_lo;
        let ah = &a[k_lo..n];
        let bh = &b[k_lo..n];
        if m == 1 {
            self.cx(c0, bh[0]);
            self.cx(ah[0], bh[0]);
        } else {
            self.maj(c0, bh[0], ah[0]);
            for i in 1..m - 1 {
                self.maj(ah[i - 1], bh[i], ah[i]);
            }
            self.cx(ah[m - 2], bh[m - 1]);
            self.cx(ah[m - 1], bh[m - 1]);
            for i in (1..m - 1).rev() {
                self.uma(ah[i - 1], bh[i], ah[i]);
            }
            self.uma(c0, bh[0], ah[0]);
        }
        self.ccx(b[k_lo - 1], a[k_lo - 1], c0);
        self.cx(a[k_lo - 1], b[k_lo - 1]);
        for i in (0..k_lo - 1).rev() {
            self.ccx(b[i], a[i], a[i + 1]);
            self.cx(a[i], b[i]);
        }
        self.cx(ak_copy, a[k_lo - 1]);
        self.cx(a[k_lo - 1], c0);
    }
    /// Exact `Cuccaro_z0` `b += a mod 2^n` where `c0 == |0>` and `a[zero_lo..zero_hi]` are structurally clean `|0>` wires
    /// (elides `3` redundant CX gates per clean-zero bit inside MAJ/UMA plus bit-0 `c0 == |0>` CX simplification).
    pub fn cuccaro_zero_slice_add(&mut self, a: &[u16], b: &[u16], c0: u16, zero_lo: usize, zero_hi: usize) {
        let n = a.len();
        assert!(b.len() == n && n >= 2 && zero_lo >= 1 && zero_lo <= zero_hi && zero_hi <= n);
        self.ccx(a[0], b[0], c0);
        for i in 1..n - 1 {
            let prev = if i == 1 { c0 } else { a[i - 1] };
            if i >= zero_lo && i < zero_hi {
                self.ccx(prev, b[i], a[i]);
            } else {
                self.maj(prev, b[i], a[i]);
            }
        }
        let prev_top = if n == 2 { c0 } else { a[n - 2] };
        self.cx(prev_top, b[n - 1]);
        if !((n - 1) >= zero_lo && (n - 1) < zero_hi) {
            self.cx(a[n - 1], b[n - 1]);
        }
        for i in (1..n - 1).rev() {
            let prev = if i == 1 { c0 } else { a[i - 1] };
            if i >= zero_lo && i < zero_hi {
                self.ccx(prev, b[i], a[i]);
                self.cx(prev, b[i]);
            } else {
                self.uma(prev, b[i], a[i]);
            }
        }
        self.ccx(a[0], b[0], c0);
        self.cx(a[0], b[0]);
    }
    /// Exact inverse of `cuccaro_zero_slice_add`: `b -= a mod 2^n` where `c0 == |0>` and `a[zero_lo..zero_hi]` are `|0>`.
    pub fn cuccaro_zero_slice_sub(&mut self, a: &[u16], b: &[u16], c0: u16, zero_lo: usize, zero_hi: usize) {
        let n = a.len();
        assert!(b.len() == n && n >= 2 && zero_lo >= 1 && zero_lo <= zero_hi && zero_hi <= n);
        self.cx(a[0], b[0]);
        self.ccx(a[0], b[0], c0);
        for i in 1..n - 1 {
            let prev = if i == 1 { c0 } else { a[i - 1] };
            if i >= zero_lo && i < zero_hi {
                self.cx(prev, b[i]);
                self.ccx(prev, b[i], a[i]);
            } else {
                self.uma_inv(prev, b[i], a[i]);
            }
        }
        let prev_top = if n == 2 { c0 } else { a[n - 2] };
        if !((n - 1) >= zero_lo && (n - 1) < zero_hi) {
            self.cx(a[n - 1], b[n - 1]);
        }
        self.cx(prev_top, b[n - 1]);
        for i in (1..n - 1).rev() {
            let prev = if i == 1 { c0 } else { a[i - 1] };
            if i >= zero_lo && i < zero_hi {
                self.ccx(prev, b[i], a[i]);
            } else {
                self.maj_inv(prev, b[i], a[i]);
            }
        }
        self.ccx(a[0], b[0], c0);
    }

    /// Exact `c0 == |0>` uncontrolled `b += a mod 2^n` (saves `3` CX on bit 0 via `cuccaro_zero_slice_add(1, 1)`).
    #[inline]
    pub fn add_z0(&mut self, a: &[u16], b: &[u16], z: u16) {
        if a.len() == 1 {
            self.cx(a[0], b[0]);
        } else {
            self.cuccaro_zero_slice_add(a, b, z, 1, 1);
        }
    }
    /// Exact `c0 == |0>` uncontrolled `b -= a mod 2^n` (exact adjoint of `add_z0`).
    #[inline]
    pub fn sub_z0(&mut self, a: &[u16], b: &[u16], z: u16) {
        if a.len() == 1 {
            self.cx(a[0], b[0]);
        } else {
            self.cuccaro_zero_slice_sub(a, b, z, 1, 1);
        }
    }
    /// Exact `GF(2)`-linear hit-counter step on `ctr[0..w]` at iteration `k`:
    /// with `WS_GRAY_CTR`, emits exactly `1` CX (`G(r) ^ G(r+1)`) vs `~2` CX for binary XOR counter.
    #[inline]
    pub fn ctr_xor_step(&mut self, hit: u16, ctr: &[u16], k: usize) {
        let w = ctr.len();
        debug_assert!(w >= 1 && w <= 31);
        let mask = (1usize << w) - 1;
        let r = k & mask;
        if WS_GRAY_CTR.load(std::sync::atomic::Ordering::Relaxed) {
            let bit = if r == mask { w - 1 } else { r.trailing_ones() as usize };
            self.cx(hit, ctr[bit]);
        } else {
            let flip = (r ^ (r + 1)) & mask;
            for b in 0..w {
                if (flip >> b) & 1 != 0 {
                    self.cx(hit, ctr[b]);
                }
            }
        }
    }
    /// Exact in-place `GF(2)`-linear Gray-to-binary decode on `ctr[0..w]` (`w - 1` CX gates; no-op if `!WS_GRAY_CTR`).
    #[inline]
    pub fn ctr_xor_finish(&mut self, ctr: &[u16]) {
        if WS_GRAY_CTR.load(std::sync::atomic::Ordering::Relaxed) {
            for i in (0..ctr.len().saturating_sub(1)).rev() {
                self.cx(ctr[i + 1], ctr[i]);
            }
        }
    }

    /// target ^= [all controls are 0], one zero lane z (see `mcx_kg`)
    pub fn mcx_neg_kg(&mut self, ctrl: &[u16], target: u16, z: u16) { self.xs(ctrl); self.mcx_kg(ctrl, target, z); self.xs(ctrl); }
    /// target ^= [all controls are 0]
    pub fn mcx_neg(&mut self, ctrl: &[u16], target: u16, d: &[u16]) { self.xs(ctrl); self.mcx(ctrl, target, d); self.xs(ctrl); }
}
/// schedule of `Vm::mcx_kg` for k controls: (t, x, y) steps over lane indices (0 = the zero lane, 1..=k the controls), and the two unmarked lanes left; cached per k
pub(crate) fn kg_schedule(k: usize) -> (std::rc::Rc<Vec<(usize, usize, usize)>>, (usize, usize)) {
    thread_local! { static CACHE: std::cell::RefCell<std::collections::HashMap<usize, (std::rc::Rc<Vec<(usize, usize, usize)>>, (usize, usize))>> = std::cell::RefCell::new(std::collections::HashMap::new()); }
    CACHE.with(|c| c.borrow_mut().entry(k).or_insert_with(|| {
        let mut marked = vec![false; k + 1]; marked[0] = true; let mut ops: Vec<(usize, usize, usize)> = Vec::new();
        loop { let mut pick = usize::MAX;
            for t in (0..=k).rev() { if marked[t] { let c = (t + 1..=k).filter(|&i| !marked[i]).count(); if c >= 2 { pick = t; break; } } }
            if pick == usize::MAX { break; }
            let mut un = (pick + 1..=k).filter(|&i| !marked[i]); let (x, y) = (un.next().unwrap(), un.next().unwrap());
            ops.push((pick, x, y)); marked[pick] = false; marked[x] = true; marked[y] = true; }
        let rest: Vec<usize> = (0..=k).filter(|&i| !marked[i]).collect(); assert!(rest.len() == 2, "mcx_kg schedule");
        (std::rc::Rc::new(ops), (rest[0], rest[1])) }).clone())
}

#[cfg(test)]
mod tests_2cx {
    use super::*;
    fn apply_rows_bit(rows: &[Row], st: &mut u64) {
        for &[k, a, b, c] in rows {
            match k {
                6 => *st ^= 1u64 << a,
                8 => if (*st >> a) & 1 != 0 { *st ^= 1u64 << b; },
                13 => if ((*st >> a) & 1 != 0) && ((*st >> b) & 1 != 0) { *st ^= 1u64 << c; },
                _ => panic!("unexpected op {k}"),
            }
        }
    }
    #[test]
    fn test_vm_2cx_msb_exact() {
        for n in 1..=6usize {
            let a: Vec<u16> = (0..n as u16).collect();
            let b: Vec<u16> = (n as u16..(2 * n) as u16).collect();
            let c0 = (2 * n) as u16;
            let mut r_add = Vec::new();
            { let mut cb = |r| r_add.push(r); let mut vm = Vm::new(&mut cb, 0); vm.add(&a, &b, c0, -1, -1); }
            let mut r_sub = Vec::new();
            { let mut cb = |r| r_sub.push(r); let mut vm = Vm::new(&mut cb, 0); vm.sub(&a, &b, c0, -1, -1); }
            let mask = (1u64 << n) - 1;
            for init in 0..(1u64 << (2 * n + 1)) {
                let av = init & mask;
                let bv = (init >> n) & mask;
                let cv = (init >> (2 * n)) & 1;
                let mut s1 = init;
                apply_rows_bit(&r_add, &mut s1);
                assert_eq!(s1 & mask, av);
                assert_eq!((s1 >> n) & mask, (bv + av + cv) & mask);
                assert_eq!((s1 >> (2 * n)) & 1, cv);
                apply_rows_bit(&r_sub, &mut s1);
                assert_eq!(s1, init);
            }
            // Exhaustive controlled add/sub (ctrl >= 0, cout < 0) across all 2^(2n + 2) basis states!
            let ctl = (2 * n + 1) as u16;
            let mut rc_add = Vec::new();
            { let mut cb = |r| rc_add.push(r); let mut vm = Vm::new(&mut cb, 0); vm.add(&a, &b, c0, ctl as i32, -1); }
            let mut rc_sub = Vec::new();
            { let mut cb = |r| rc_sub.push(r); let mut vm = Vm::new(&mut cb, 0); vm.sub(&a, &b, c0, ctl as i32, -1); }
            for init in 0..(1u64 << (2 * n + 2)) {
                let av = init & mask;
                let bv = (init >> n) & mask;
                let cv = (init >> (2 * n)) & 1;
                let kv = (init >> (2 * n + 1)) & 1;
                let mut s1 = init;
                apply_rows_bit(&rc_add, &mut s1);
                assert_eq!(s1 & mask, av, "ctrl add a mutated n={n} init={init:#x}");
                let want_b = if kv == 1 { (bv + av + cv) & mask } else { bv };
                assert_eq!((s1 >> n) & mask, want_b, "ctrl add b mismatch n={n} init={init:#x}");
                assert_eq!((s1 >> (2 * n)) & 1, cv, "ctrl add c0 mutated n={n} init={init:#x}");
                assert_eq!((s1 >> (2 * n + 1)) & 1, kv, "ctrl add ctl mutated n={n} init={init:#x}");
                apply_rows_bit(&rc_sub, &mut s1);
                assert_eq!(s1, init, "ctrl sub failed to invert n={n} init={init:#x}");
            }
            if n >= 2 {
                for zlo in 1..=n {
                    for zhi in zlo..=n {
                        let mut z_add = Vec::new();
                        { let mut cb = |r| z_add.push(r); let mut vm = Vm::new(&mut cb, 0); vm.cuccaro_zero_slice_add(&a, &b, c0, zlo, zhi); }
                        let mut z_sub = Vec::new();
                        { let mut cb = |r| z_sub.push(r); let mut vm = Vm::new(&mut cb, 0); vm.cuccaro_zero_slice_sub(&a, &b, c0, zlo, zhi); }
                        for av in 0..(1u64 << n) {
                            let zmask = ((1u64 << zhi) - 1) ^ ((1u64 << zlo) - 1);
                            if (av & zmask) != 0 { continue; }
                            for bv in 0..(1u64 << n) {
                                let init = av | (bv << n);
                                let mut s1 = init;
                                apply_rows_bit(&z_add, &mut s1);
                                assert_eq!(s1 & mask, av);
                                assert_eq!((s1 >> n) & mask, (bv + av) & mask);
                                assert_eq!((s1 >> (2 * n)) & 1, 0);
                                apply_rows_bit(&z_sub, &mut s1);
                                assert_eq!(s1, init);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn test_vm_mcx_kg_p02_exact() {
        for k in 3..=10usize {
            let ctrl: Vec<u16> = (0..k as u16).collect();
            let target = k as u16;
            let z = (k + 1) as u16;
            VM_MCX_KG_P02.store(false, std::sync::atomic::Ordering::Relaxed);
            let mut r_base = Vec::new();
            { let mut cb = |r| r_base.push(r); let mut vm = Vm::new(&mut cb, 0); vm.mcx_kg(&ctrl, target, z); }
            VM_MCX_KG_P02.store(true, std::sync::atomic::Ordering::Relaxed);
            let mut r_p02 = Vec::new();
            { let mut cb = |r| r_p02.push(r); let mut vm = Vm::new(&mut cb, 0); vm.mcx_kg(&ctrl, target, z); }
            if k >= 4 {
                assert_eq!(r_p02.len() + 1, r_base.len(), "k={k} expected -1 op");
            }
            for c_mask in 0..(1u64 << k) {
                for t_bit in 0..=1u64 {
                    let init = c_mask | (t_bit << target);
                    let mut s_base = init;
                    let mut s_p02 = init;
                    apply_rows_bit(&r_base, &mut s_base);
                    apply_rows_bit(&r_p02, &mut s_p02);
                    assert_eq!(s_p02, s_base, "k={k} c_mask={c_mask:#x} t={t_bit}");
                    let want_t = t_bit ^ u64::from(c_mask == (1u64 << k) - 1);
                    assert_eq!(s_p02, c_mask | (want_t << target));
                }
            }
        }
    }

    #[test]
    fn test_vm_mcx_kg_hmr_exact() {
        use crate::point_add::row_to_op;
        use crate::sim::{SimExecState, Simulator};
        use sha3::{digest::{ExtendableOutput, Update}, Shake256};

        for p02 in [false, true] {
            VM_MCX_KG_P02.store(p02, std::sync::atomic::Ordering::Relaxed);
            for k in 3..=8usize {
                let ctrl: Vec<u16> = (0..k as u16).collect();
                let target = k as u16;
                let z = (k + 1) as u16;
                let sb = 0u16;
                let mut r_base = Vec::new();
                { let mut cb = |r| r_base.push(r); let mut vm = Vm::new(&mut cb, 0); vm.mcx_kg(&ctrl, target, z); }
                let mut r_hmr = Vec::new();
                {
                    let mut cb = |r| r_hmr.push(r);
                    let mut vm = Vm::new(&mut cb, 0);
                    vm.mcx_kg_hmr(&ctrl, target, z, sb);
                    vm.rec([4, sb, NONE, NONE]);
                }
                let ccx_base = r_base.iter().filter(|r| r[0] == 13).count();
                let ccx_hmr = r_hmr.iter().filter(|r| r[0] == 13).count();
                let hmr_cnt = r_hmr.iter().filter(|r| r[0] == 12).count();
                assert_eq!(ccx_hmr + 1, ccx_base, "p02={p02} k={k} expected -1 CCX");
                assert_eq!(hmr_cnt, 1, "p02={p02} k={k} expected +1 Hmr");
                // Exhaustive 64-shot batched quantum Sim across ALL 2^(k+1) basis states (real Hmr+CZ phase check!):
                let ops: Vec<_> = r_hmr.iter().map(|&r| row_to_op(r)).collect();
                let total = 1usize << (k + 1);
                let mut h = Shake256::default();
                h.update(b"mcx-kg-hmr-exact");
                h.update(&[p02 as u8, k as u8]);
                let mut xof = h.finalize_xof();
                let mut base = 0usize;
                while base < total {
                    let batch = (total - base).min(64);
                    let mut sim = Simulator::new(k + 2, 4, &mut xof);
                    for s in 0..batch {
                        let st = base + s;
                        for q in 0..=k {
                            if ((st >> q) & 1) != 0 { sim.qubits[q] |= 1u64 << s; }
                        }
                    }
                    let mut exec = SimExecState::new();
                    sim.apply_chunk(&mut exec, ops.iter());
                    assert_eq!(sim.phase, 0, "p02={p02} k={k} base={base} NON-ZERO PHASE!");
                    assert_eq!(sim.qubits[z as usize], 0, "p02={p02} k={k} base={base} dirty z!");
                    assert_eq!(sim.bits[sb as usize], 0, "p02={p02} k={k} base={base} dirty sb!");
                    for s in 0..batch {
                        let st = base + s;
                        let c_mask = st & ((1usize << k) - 1);
                        let t_bit = (st >> k) & 1;
                        let want_t = t_bit ^ usize::from(c_mask == (1usize << k) - 1);
                        for q in 0..k {
                            assert_eq!(((sim.qubits[q] >> s) & 1) as usize, (st >> q) & 1);
                        }
                        assert_eq!(((sim.qubits[target as usize] >> s) & 1) as usize, want_t);
                    }
                    base += batch;
                }
            }
        }
        VM_MCX_KG_P02.store(true, std::sync::atomic::Ordering::Relaxed);
    }

    #[test]
    fn test_vm_gray_ctr_exact() {
        for w in [3usize, 4, 5] {
            let n = 1usize << w;
            let hit = 0u16;
            let ctr: Vec<u16> = (1..=w as u16).collect();
            let run_seq = |gray: bool, toggles: u64, periods: usize| -> u64 {
                WS_GRAY_CTR.store(gray, std::sync::atomic::Ordering::Relaxed);
                let mut rows = Vec::new();
                {
                    let mut cb = |r| rows.push(r);
                    let mut vm = Vm::new(&mut cb, 0);
                    for p in 0..periods {
                        for r in 0..n {
                            let k = p * n + r;
                            if k < 64 && ((toggles >> k) & 1) != 0 {
                                vm.x(hit);
                            }
                            vm.ctr_xor_step(hit, &ctr, k);
                        }
                    }
                    vm.ctr_xor_finish(&ctr);
                }
                WS_GRAY_CTR.store(true, std::sync::atomic::Ordering::Relaxed);
                let mut st = 0u64;
                apply_rows_bit(&rows, &mut st);
                st
            };
            if w == 3 {
                for toggles in 0..(1u64 << n) {
                    assert_eq!(run_seq(true, toggles, 2), run_seq(false, toggles, 2), "w=3 toggles={toggles:#x}");
                }
            } else {
                assert_eq!(run_seq(true, 0, 2), run_seq(false, 0, 2));
                for k1 in 0..(2 * n).min(64) {
                    assert_eq!(run_seq(true, 1u64 << k1, 2), run_seq(false, 1u64 << k1, 2));
                }
                for k1 in 0..n {
                    for k2 in (k1 + 1)..(2 * n).min(64) {
                        let m = (1u64 << k1) | (1u64 << k2);
                        assert_eq!(run_seq(true, m, 2), run_seq(false, m, 2));
                    }
                }
            }
        }
    }
}
