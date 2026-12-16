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
    // Carry into a terminal XOR sink. For x=cin, y=destination, u=source,
    // maj(x,y,u) = u ^ ((x ^ u) & (y ^ u)). Restore x and u directly.
    // sum=false preserves y as well. The adjoint runs the same gates backwards.
    #[inline]
    fn final_maj(&mut self, x: u16, y: u16, u: u16, sink: u16, sum: bool, rev: bool) {
        let last = if sum { x } else { u };
        if rev {
            self.cx(last, y);
            self.cx(u, x);
            self.cx(u, sink);
            self.ccx(x, y, sink);
            self.cx(u, x);
            self.cx(u, y);
        } else {
            self.cx(u, y);
            self.cx(u, x);
            self.ccx(x, y, sink);
            self.cx(u, sink);
            self.cx(u, x);
            self.cx(last, y);
        }
    }
    // With cout, use it as the sink for bit n-1. Otherwise bit n-1
    // absorbs the carry from n-2 and its own source bit by XOR.
    fn add_terminal(&mut self, a: &[u16], b: &[u16], c0: u16, cout: i32, rev: bool) {
        let n = a.len();
        if n == 1 && cout < 0 {
            self.cx(c0, b[0]);
            self.cx(a[0], b[0]);
            return;
        }
        let p = if cout < 0 { n - 2 } else { n - 1 };
        let sink = if cout < 0 { b[n - 1] } else { cout as u16 };
        let prev = |i: usize| if i == 0 { c0 } else { a[i - 1] };
        for i in 0..p {
            if rev { self.uma_inv(prev(i), b[i], a[i]); }
            else { self.maj(prev(i), b[i], a[i]); }
        }
        self.final_maj(prev(p), b[p], a[p], sink, true, rev);
        if cout < 0 { self.cx(a[n - 1], sink); }
        for i in (0..p).rev() {
            if rev { self.maj_inv(prev(i), b[i], a[i]); }
            else { self.uma(prev(i), b[i], a[i]); }
        }
    }
    pub fn add(&mut self, a: &[u16], b: &[u16], c0: u16, ctrl: i32, cout: i32) { let n = a.len(); assert!(b.len() == n && n > 0, "add widths");
        if ctrl < 0 { return self.add_terminal(a, b, c0, cout, false); }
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
        if ctrl < 0 { return self.add_terminal(a, b, c0, -1, true); }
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
        let p = if ctrl < 0 { n - 1 } else { n };
        let prev = |i: usize| if i == 0 { c0 } else { a[i - 1] };
        for i in 0..p { self.maj(prev(i), b[i], a[i]); }
        if ctrl >= 0 { self.ccx(ctrl as u16, a[n - 1], flag); }
        else { self.final_maj(prev(p), b[p], a[p], flag, false, false); }
        for i in (0..p).rev() { self.maj_inv(prev(i), b[i], a[i]); }
    }
    pub fn gt(&mut self, a: &[u16], b: &[u16], c0: u16, flag: u16, ctrl: i32) {
        self.xs(b);
        self.carry(a, b, c0, flag, ctrl);
        self.xs(b);
    }
    pub fn swap(&mut self, a: u16, b: u16) { self.cx(a, b); self.cx(b, a); self.cx(a, b); }
    /// lane i -> lane i + 1 (top lane wraps to lane 0)
    pub fn rot1_up(&mut self, reg: &[u16]) { for i in (1..reg.len()).rev() { self.swap(reg[i], reg[i - 1]); } }
    // ---- scan macros
    pub fn fan(&mut self, ctl: u16, r: &[u16]) { for &q in r { self.cx(ctl, q); } }
    // Subtract an odd l iff the updated flag says to keep the difference.
    // For a canonical reduction input with an initially zero flag.
    // te has k+1 digits. The k-2 work digits enter and leave zero.
    // Non-restoring division. The previous sign chooses +l or -l.
    // Only k low remainder bits continue to the next window.
    // Accumulate two unsigned products with one division. The second
    // series of windows propagates its carry into the remaining high suffix.
    pub fn residue_dot(&mut self,acc:&[u16],x:&[u16],y:&[u16],u:&[u16],v:&[u16],
                       l:u32,scr:&[u16],zero:u16) {
        let k=x.len();
        assert!(acc.len()==2*k+1 && scr.len()>=k);
        for i in 0..k {
            self.ttk_ctrl_add(x[i],y,&acc[i..i+k],zero,acc[i+k] as i32);
        }
        for i in 0..k {
            self.ttk_suffix(u[i],v,&acc[i..],scr,zero);
        }
        self.scan_divide(acc,k,l,scr,zero);
    }

    fn ttk_suffix(&mut self,ctl:u16,a:&[u16],b:&[u16],scr:&[u16],z:u16){
        let k=a.len();
        for i in 1..k{self.cx(a[i],b[i]);}
        self.cx(a[k-1],z);
        for i in (1..k-1).rev(){self.cx(a[i],a[i+1]);}
        for i in 0..k-1{self.ccx(b[i],a[i],a[i+1]);}
        self.ccx(b[k-1],a[k-1],z);
        if b.len()==k+1 {self.ccx(ctl,z,b[k]);}
        else {
            self.ccx(ctl,z,scr[0]);
            self.cinc_clean(scr[0],&b[k..],&scr[1..]);
            self.ccx(ctl,z,scr[0]);
        }
        self.ccx(b[k-1],a[k-1],z);
        self.ccx(ctl,a[k-1],b[k-1]);
        for i in (0..k-1).rev(){
            self.ccx(b[i],a[i],a[i+1]);self.ccx(ctl,a[i],b[i]);
        }
        for i in 1..k-1{self.cx(a[i],a[i+1]);}
        self.cx(a[k-1],z);
        for i in 1..k{self.cx(a[i],b[i]);}
    }

    pub fn scan_divide(&mut self,acc:&[u16],k:usize,l:u32,scr:&[u16],z:u16){
        assert!(k>=2 && k<31 && l&1==1 && l<1<<k && scr.len()>=k && acc.len()>k);
        let neg=(2u32<<k)-l;
        for j in (0..acc.len()-k).rev(){
            let top=j+k;
            let load=|vm:&mut Self|{
                for i in 1..=k {
                    if neg>>i&1!=0 {vm.x(scr[i-1]);}
                    if top+1<acc.len() && (neg^l)>>i&1!=0 {vm.cx(acc[top+1],scr[i-1]);}
                }
            };
            load(self);
            // Both constants are odd, so the low digit is the carry.
            self.add(&scr[..k],&acc[j+1..=top],acc[j],-1,-1);
            self.x(acc[j]);
            load(self);
            if top+1<acc.len(){self.x(acc[top+1]);}
        }
        let sign=acc[k];
        let restore=|vm:&mut Self|{
            for i in 0..k{if l>>i&1!=0 {vm.cx(sign,scr[i]);}}
        };
        restore(self);
        self.add_z0(&scr[..k],&acc[..k],z);
        restore(self);
        self.x(sign);
    }

    pub fn reduce_odd(&mut self, te: &[u16], l: u32, f: u16, work: &[u16]) {
        let k = te.len() - 1;
        debug_assert!(k >= 2 && k < 31 && work.len() >= k - 2);
        debug_assert!(l & 1 == 1 && l < 1 << k);
        let d = (2u32 << k) - l;
        let bit = |i: usize| (d >> i) & 1 != 0;
        // T_i = carry_i XOR d_i. For odd d, carry_1 is the input LSB.
        let t = |i: usize| if i == 1 { te[0] } else { work[i - 2] };
        if bit(1) { self.x(t(1)); }
        for i in 1..k-1 {
            if bit(i) { self.x(te[i]); }
            self.ccx(t(i), te[i], t(i + 1));
            if bit(i) != bit(i + 1) { self.x(t(i + 1)); }
        }
        // For f=0 and 0 <= x < 2*l the reduced high digit is zero.
        // Form [x >= l] directly in the input high digit.
        if bit(k-1) { self.x(te[k-1]); self.x(te[k]); }
        self.ccx(t(k-1),te[k-1],te[k]);
        if bit(k-1) { self.x(te[k-1]); }
        self.ccx(te[k],t(k-1),te[k-1]);
        for i in (1..k-1).rev() {
            if bit(i) != bit(i + 1) { self.x(t(i + 1)); }
            self.ccx(t(i), te[i], t(i + 1));
            if bit(i) { self.x(te[i]); }
            self.ccx(te[k], t(i), te[i]);
        }
        if bit(1) { self.x(t(1)); }
        self.cx(te[k], te[0]);
        self.cx(te[k], f);
        self.cx(f, te[k]);
    }

    // Positive-polarity expansion of the folded lookup on its
    // canonical address interval. High monomials die in DFS order.
    pub fn scan_poly(&mut self, addr: &[u16], dst: &[u16], work: &[u16],
                     l: u32, cube: bool, factor: u32, bias: u32) {
        let k=dst.len();
        assert!((8..=10).contains(&k) && addr.len()==k-1 && work.len()>=k+4);
        let limit=(l as usize+1)/2;
        let mut table=[0u32;512];
        for i in 0..limit {
            let h=i as u32;
            let v=if cube {h*h%l*h%l}else{h*h%l};
            table[i]=(v*factor+bias)%l;
        }
        if work.len()>=k+19 && limit>128 {
            self.table_five(addr,dst,work,&mut table[..limit]);
        } else {self.scan_table(addr,dst,work,&mut table[..limit]);}
    }

    pub fn scan_table(&mut self,addr:&[u16],dst:&[u16],work:&[u16],table:&mut [u32]){
        let k=addr.len()+1;
        assert!((8..=11).contains(&k) && work.len()>=k+3 && dst.len()<=10);
        let limit=table.len();
        assert!(limit<=1<<addr.len());
        if work.len()==k+3 {
            assert!(k==11 && limit<=768);
        }
        let mut basis=[0u16;16];
        let mut ops=Vec::new();
        for m in 1usize..16 {
            let x=addr[m.trailing_zeros() as usize];
            basis[m]=if m.is_power_of_two() { x } else {
                let y=basis[m&(m-1)];
                let z=work[ops.len()];
                self.ccx(x,y,z);
                ops.push((x,y,z));
                z
            };
        }
        // A submask of a valid address is also valid.
        for j in 0..addr.len(){
            for i in 0..limit{if i>>j&1!=0 {table[i]^=table[i^(1<<j)];}}
        }
        self.poly_branch(&addr[4..],&work[11..],NONE,&basis,dst,0,&table[..limit],(addr[k-2],addr[k-3],work[11]));
        for &(x,y,z) in ops.iter().rev() { self.ccx(x,y,z); }
    }

    fn poly_branch(&mut self,hi:&[u16],work:&[u16],sel:u16,basis:&[u16;16],
                   dst:&[u16],base:usize,table:&[u32],root:(u16,u16,u16)){
        for j in 0..hi.len(){
            let start=base+(16<<j);
            if start>=table.len(){break;}
            let next=&hi[..j];
            if sel==NONE {
                self.poly_branch(next,work,hi[j],basis,dst,start,table,root);
            }else if work.is_empty(){
                // Only the full high monomial exceeds this stack.
                // Open the oldest two-bit checkpoint temporarily.
                assert!(j==0);
                let (x,y,q)=root;
                self.ccx(x,y,q);
                self.ccx(sel,hi[0],q);
                self.poly_branch(next,work,q,basis,dst,start,table,root);
                self.ccx(sel,hi[0],q);
                self.ccx(x,y,q);
            }else{
                self.ccx(sel,hi[j],work[0]);
                // Track the actual first product, including when a high
                // address bit was skipped by the truncated table.
                let key=if (base>>4usize).is_power_of_two(){(sel,hi[j],work[0])}else{root};
                self.poly_branch(next,&work[1..],work[0],basis,dst,start,table,key);
                self.ccx(sel,hi[j],work[0]);
            }
        }
        let anf=&table[base..table.len().min(base+16)];
        if sel==NONE{
            for (j,&t) in dst.iter().enumerate(){
                for (m,&x) in anf.iter().enumerate(){
                    if x>>j&1!=0{if m==0{self.x(t);}else{self.cx(basis[m],t);}}
                }
            }
            return;
        }
        let mut rows=[0u16;10];
        for (j,&t) in dst.iter().enumerate(){
            if anf[0]>>j&1!=0 {self.cx(sel,t);}
            for m in 1..anf.len(){rows[j]|=(((anf[m]>>j)&1)as u16)<<m;}
        }
        // Conjugate by row elimination to emit only independent products.
        let mut pairs=Vec::new();
        for m in 1..16 {
            let Some(i)=(0..dst.len()).find(|&j|rows[j].trailing_zeros()==m)else{continue};
            for j in i+1..dst.len(){
                if rows[j].trailing_zeros()==m{rows[j]^=rows[i];pairs.push((i,j));}
            }
        }
        if rows.iter().filter(|&&x|x!=0).count()==dst.len(){
            for &(i,j) in pairs.iter().rev(){rows[j]^=rows[i];}
            pairs.clear();
        }
        for &(i,j) in &pairs{self.cx(dst[i],dst[j]);}
        // A selected XOR of low monomials costs one CCX. Walk
        // between rows sharing a pivot and restore it at the end.
        while rows.iter().any(|&v|v!=0) {
            let p=(1..16).max_by_key(|&m| rows.iter().filter(|&&v|v>>m&1!=0).count()).unwrap();
            let toggle=|vm:&mut Vm,mut d:u16| {
                while d!=0 {
                    vm.cx(basis[d.trailing_zeros() as usize],basis[p]);
                    d&=d-1;
                }
            };
            let mut cur=1u16<<p;
            while let Some(i)=(0..dst.len()).filter(|&i|rows[i]>>p&1!=0)
                .min_by_key(|&i|(cur^rows[i]).count_ones()) {
                toggle(self,cur^rows[i]);
                self.ccx(sel,basis[p],dst[i]);
                cur=rows[i];
                rows[i]=0;
            }
            toggle(self,cur^(1<<p));
        }
        for &(i,j) in pairs.iter().rev(){self.cx(dst[i],dst[j]);}
    }


    fn table_five(&mut self,addr:&[u16],dst:&[u16],work:&[u16],table:&mut [u32]){
        let k=addr.len()+1;
        assert!((9..=11).contains(&k) && work.len()>=k+19 && dst.len()<=10);
        let limit=table.len();
        assert!(limit<=1<<addr.len());
        let mut basis=[0u16;32];
        let mut ops=Vec::new();
        for m in 1usize..32 {
            let x=addr[m.trailing_zeros() as usize];
            basis[m]=if m.is_power_of_two() { x } else {
                let y=basis[m&(m-1)];
                let z=work[ops.len()];
                self.ccx(x,y,z);
                ops.push((x,y,z));
                z
            };
        }
        // A submask of a valid address is also valid.
        for j in 0..addr.len(){
            for i in 0..limit{if i>>j&1!=0 {table[i]^=table[i^(1<<j)];}}
        }
        self.branch_five(&addr[5..],&work[26..],NONE,&basis,dst,0,&table[..limit],(addr[k-2],addr[k-3],work[26]));
        for &(x,y,z) in ops.iter().rev() { self.ccx(x,y,z); }
    }

    fn branch_five(&mut self,hi:&[u16],work:&[u16],sel:u16,basis:&[u16;32],
                   dst:&[u16],base:usize,table:&[u32],root:(u16,u16,u16)){
        for j in 0..hi.len(){
            let start=base+(32<<j);
            if start>=table.len(){break;}
            let next=&hi[..j];
            if sel==NONE {
                self.branch_five(next,work,hi[j],basis,dst,start,table,root);
            }else if work.is_empty(){
                // Only the full high monomial exceeds this stack.
                // Open the oldest two-bit checkpoint temporarily.
                assert!(j==0);
                let (x,y,q)=root;
                self.ccx(x,y,q);
                self.ccx(sel,hi[0],q);
                self.branch_five(next,work,q,basis,dst,start,table,root);
                self.ccx(sel,hi[0],q);
                self.ccx(x,y,q);
            }else{
                self.ccx(sel,hi[j],work[0]);
                self.branch_five(next,&work[1..],work[0],basis,dst,start,table,root);
                self.ccx(sel,hi[j],work[0]);
            }
        }
        let anf=&table[base..table.len().min(base+32)];
        if sel==NONE{
            for (j,&t) in dst.iter().enumerate(){
                for (m,&x) in anf.iter().enumerate(){
                    if x>>j&1!=0{if m==0{self.x(t);}else{self.cx(basis[m],t);}}
                }
            }
            return;
        }
        let mut rows=[0u32;10];
        for (j,&t) in dst.iter().enumerate(){
            if anf[0]>>j&1!=0 {self.cx(sel,t);}
            for m in 1..anf.len(){rows[j]|=(((anf[m]>>j)&1)as u32)<<m;}
        }
        // Conjugate by row elimination to emit only independent products.
        let mut pairs=Vec::new();
        for m in 1..32 {
            let Some(i)=(0..dst.len()).find(|&j|rows[j].trailing_zeros()==m)else{continue};
            for j in i+1..dst.len(){
                if rows[j].trailing_zeros()==m{rows[j]^=rows[i];pairs.push((i,j));}
            }
        }
        if rows.iter().filter(|&&x|x!=0).count()==dst.len(){
            for &(i,j) in pairs.iter().rev(){rows[j]^=rows[i];}
            pairs.clear();
        }
        for &(i,j) in &pairs{self.cx(dst[i],dst[j]);}
        // A selected XOR of low monomials costs one CCX. Walk
        // between rows sharing a pivot and restore it at the end.
        while rows.iter().any(|&v|v!=0) {
            let p=(1..32).max_by_key(|&m| rows.iter().filter(|&&v|v>>m&1!=0).count()).unwrap();
            let toggle=|vm:&mut Vm,mut d:u32| {
                while d!=0 {
                    vm.cx(basis[d.trailing_zeros() as usize],basis[p]);
                    d&=d-1;
                }
            };
            let mut cur=1u32<<p;
            while let Some(i)=(0..dst.len()).filter(|&i|rows[i]>>p&1!=0)
                .min_by_key(|&i|(cur^rows[i]).count_ones()) {
                toggle(self,cur^rows[i]);
                self.ccx(sel,basis[p],dst[i]);
                cur=rows[i];
                rows[i]=0;
            }
            toggle(self,cur^(1<<p));
        }
        for &(i,j) in pairs.iter().rev(){self.cx(dst[i],dst[j]);}
    }


    // For a selected 4-row lookup, pack each output digit as the
    // coefficients of 1, a, b and ab over GF(2). Conjugating by
    // CX(i,j) replaces row j by row j XOR row i. Each shared nonlinear
    // digit saves two fanout gates, each shared constant saves one.
    pub fn scan_leaf(&mut self, sel: u16, a: u16, b: u16, ab: u16,
                     target: &[u16], values: [u32; 4]) {
        let n = target.len();
        assert!(n <= 32);
        let [x, y, z, w] = values;
        let poly = [x, x ^ y, x ^ z, x ^ y ^ z ^ w];
        let mut rows = [0u8; 32];
        for j in 0..n {
            for k in 0..4 { rows[j] |= (((poly[k] >> j) & 1) as u8) << k; }
        }
        let cost = |r: u8| 2 * (r >> 1).count_ones() + (r & 1) as u32;
        let mut undo = Vec::new();
        loop {
            let mut best = 2;
            let mut edit = None;
            for j in 0..n {
                if cost(rows[j]) <= best { continue; }
                for i in 0..n {
                    if i == j { continue; }
                    let gain = cost(rows[j]).saturating_sub(cost(rows[j] ^ rows[i]));
                    if gain > best {
                        best = gain;
                        edit = Some((i, j));
                    }
                }
            }
            let Some((i, j)) = edit else { break; };
            self.cx(target[i], target[j]);
            undo.push((target[i], target[j]));
            rows[j] ^= rows[i];
        }
        for j in 0..n { if rows[j] & 1 != 0 { self.cx(sel, target[j]); } }
        for (bit, ctrl) in [(2, a), (4, b), (8, ab)] {
            let Some(p) = (0..n).find(|&i| rows[i] & bit != 0) else { continue; };
            for j in p + 1..n { if rows[j] & bit != 0 { self.cx(target[p], target[j]); } }
            self.ccx(sel, ctrl, target[p]);
            for j in p + 1..n { if rows[j] & bit != 0 { self.cx(target[p], target[j]); } }
        }
        for &(x, y) in undo.iter().rev() { self.cx(x, y); }
    }

    // Sum lazy residue tables on a fresh accumulator. The quotient is private
    // to the capture. Return a bound for the recentered sum or emit nothing.
    pub fn folded_lazy(&mut self, chunks: &[(Vec<u16>, Vec<u32>, u64)],
                       k: usize, l: u32, acc: &[u16], wide: &[u16], c0: u16,
                       anc: &[u16], reserve: u64) -> Option<u64> {
        self.seeded_lazy(chunks,k,l,acc,wide,c0,anc,reserve,0)
    }

    // Store the low word and the quotient inside the original input.
    // Two extra digits give room for all remaining four-bit windows.
    // A high slice H starts at b. If sum(s_i 2^(-d_i)) = 1 mod l,
    // deposit H at b-d_i instead, with its bits inverted for negative
    // signs. The known excess from each inversion goes into the bias.
    pub fn fold_word(&mut self, raw:&[u16], l:u32, guards:&[u16], tmp:&[u16])
            -> (Vec<u16>,u64) {
        let mut word=raw.to_vec();
        let mut bias=0u64;
        let mut powers=vec![1u32;word.len()+1];

        for i in 1..powers.len(){
            powers[i]=2*powers[i-1]%l;

        }
        // Plan the whole sequence with memoized suffix prices. End when
        // four-bit groups become cheaper than another high word deposit.
        let mut shifts=Vec::new();
        for d in 1..word.len(){
            for inv in [false,true]{
                let mut v=if inv{(powers[d]+1)%l}else{powers[d]-1};
                if v==0{shifts.push((d,0,inv,false));continue;}
                for e in d..(d+tmp.len()).min(word.len()){
                    if v==1||v==l-1{shifts.push((d,e,inv,v!=1));}
                    v=2*v%l;
                }
            }
        }
        type Choice=(usize,usize,usize,bool,bool);
        fn solve(n:usize,left:usize,limit:usize,shifts:&[(usize,usize,bool,bool)],
                 memo:&mut [Vec<Option<(usize,Choice)>>])->(usize,Choice){
            if let Some(pair)=memo[left][n]{return pair;}
            let mut best=(8*n+(n.saturating_sub(12)+3)/4*2,(0,0,0,false,false));
            if left!=0 && n>19{
                for &(d,e,inv,other) in shifts{
                    let cap=d-usize::from(e!=0);
                    let m=cap.min(n.saturating_sub(e.max(d).max(17)));
                    if m<5 || e.max(d)+1>m+limit{continue;}
                    let score=2*d-1+if e==0{0}else{2*e-1};
                    if score>=8*(m-1){continue;}
                    let rest=solve(n-m+1,left-1,limit,shifts,memo).0;
                    best=best.min((score+rest,(m,d,e,inv,other)));
                }
            }
            memo[left][n]=Some(best);best
        }
        let mut memo=vec![vec![None;word.len()+1];guards.len()+1];
        let limit=tmp.len()-1;
        for (index,&guard) in guards.iter().enumerate(){
            let n=word.len();
            let (_,(m,d,e,inv,other))=solve(n,guards.len()-index,limit,&shifts,&mut memo);
            if m==0{break;}

            let b=n-m;
            let src=word.split_off(b);
            word.push(guard);
            for (dist,neg) in [(d,inv),(e,other)]{
                if dist==0{continue;}
                let shift=b-dist;
                let a=[&src[..],&tmp[..dist+1-m]].concat();
                if neg{
                    self.xs(&src);
                    bias+=((powers[m]-1)as u64)*powers[shift]as u64;
                }
                self.cuccaro_zero_slice_add(&a,&word[shift..],tmp[limit],m,a.len());
                if neg{self.xs(&src);}
            }
        }
        (word,bias%l as u64)
    }

    pub fn scan_seeded(&mut self,raw:&[u16],k:usize,l:u32,top:&[u16],pool:&[u16]){
        let mut best=None;
        let mut score=(usize::MAX,usize::MAX);
        for spare in (1..=top.len().min(2)).rev(){
            self.cap_begin();
            let (word,bias)=self.fold_word(raw,l,&top[spare..],pool);
            let folded=self.cap_end();
            if spare==1 && top.len()>=2 && folded.g.is_empty(){continue;}
            self.cap_begin();
            self.play(&folded,false);
            // The terminal low prefix is already occupied. Bound each
            // unsigned four-bit remainder and one final bias correction.
            let g=(3usize..=10).find(|&g|{
                let head=k+g-spare;
                let count=(word.len().saturating_sub(head)+3)/4+1;
                (1u64<<head)-1+count as u64*((l-1)as u64)<(l as u64)<<g
            });
            let ok=g.map_or(false,|g|self.fold_finish(&word,k,l,&top[..spare],pool,k+g,bias));
            let trial=self.cap_end();
            if !ok{continue;}
            let cost=(trial.g.iter().filter(|&&g|g>>32!=NONE as u64).count(),trial.g.len());
            if cost<score{score=cost;best=Some(trial);}
        }
        self.play(&best.expect("no bounded seed"),false);
    }
    fn fold_finish(&mut self,raw:&[u16],k:usize,l:u32,top:&[u16],pool:&[u16],n:usize,bias:u64)->bool{


        let head=n-top.len();
        if raw.len()<=head||pool.len()<n+3{return false;}
        let acc=[&raw[..head],top].concat();
        let chunks=raw[head..].chunks(4).enumerate().map(|(i,a)|{
            let scale=(1u64<<(head%16))%l as u64;
            let d=(head%16..head+4*i).fold(scale,|x,_|2*x%l as u64)as u32;
            let tab=(0..1<<a.len()).map(|x|x*d%l).collect::<Vec<_>>();
            (a.to_vec(),tab,0u64)
        }).collect::<Vec<_>>();
        let c=pool[n];
        let mut anc=pool[n+1..].to_vec();
        anc.extend_from_slice(&pool[n-2..n]);
        let init=(1u64<<head)-1;
        if self.seed_sum(&chunks,k,l,&acc,&pool[..n],c,&anc,init,init,bias).is_none(){return false;}
        self.scan_divide(&acc,k,l,pool,c);
        true
    }

    pub fn seeded_lazy(&mut self, chunks: &[(Vec<u16>, Vec<u32>, u64)],
                       k: usize, l: u32, acc: &[u16], wide: &[u16], c0: u16,
                       anc: &[u16], reserve: u64, initial:u64) -> Option<u64> {
        self.seed_sum(chunks,k,l,acc,wide,c0,anc,reserve,initial,0)
    }
    pub fn seed_sum(&mut self, chunks: &[(Vec<u16>, Vec<u32>, u64)],
                       k: usize, l: u32, acc: &[u16], wide: &[u16], c0: u16,
                       anc: &[u16], reserve: u64, initial:u64,bias0:u64) -> Option<u64> {
        if !(3..=10).contains(&k) || l < 3 || l & 1 == 0 || l >= 1 << k
            || chunks.is_empty() || acc.len() != wide.len() || acc.len() <= k
            || acc.len() > 20 || anc.len() < 4 // zero_terminal never accesses the last two positions when
            // both are in its zero slice. Products are gone before correction.
            || anc[..4].iter().any(|q| wide[..k.max(wide.len()-2)].contains(q)) {
            return None;
        }
        let mask = (1u32 << k) - 1;
        // Repack arbitrary powers as signed columns. Each negative
        // digit is loaded as 1-x and charged against the final bias.
        let mut inputs=Vec::new();
        for (addr,tab,_) in chunks {
            if addr.len()>4 || tab.len()!=1<<addr.len() || tab[0]!=0{return None;}
            for m in 1usize..tab.len(){
                let u=m & m.wrapping_neg();
                if (tab[m^u]+tab[u])%l!=tab[m]%l{return None;}
            }
            for (i,&q) in addr.iter().enumerate(){ inputs.push((q,tab[1<<i]%l)); }
        }
        let width=k+1;
        let mut bins=vec![Vec::new();l as usize];
        fn enumerate_digits(bins:&mut [Vec<(u32,u32)>],pos:usize,w:usize,n:usize,a:u32,b:u32){
            if n==0{
                let r=((a as usize+bins.len()-(b as usize%bins.len()))%bins.len()) as usize;
                bins[r].push((a,b));
                return;
            }
            for j in pos..w{
                enumerate_digits(bins,j+1,w,n-1,a|1<<j,b);
                enumerate_digits(bins,j+1,w,n-1,a,b|1<<j);
            }
        }
        for n in 1..=4{enumerate_digits(&mut bins,0,width,n,0,0);}
        let mut best=None;
        let mut score=usize::MAX;
        let mut order:Vec<_>=(0..inputs.len()).collect();
        order.sort_by_key(|&i|{
            let opts=&bins[inputs[i].1 as usize];
            (opts.first().map_or(20,|&(a,b)|(a|b).count_ones()),opts.len())
        });
        for (cap,penalty) in [(k,0usize),(k,160),(k+1,70),(k+1,290)] {
        for target in (inputs.len()/20..=inputs.len()/4+1).step_by(3){
            let mut cols=vec![Vec::new();width];
            let mut left=Vec::new();
            let mut bias=0u64;let mut lo=0u64;let mut hi=0u64;
            for &i in &order{
                let (q,r)=inputs[i];
                let mut cost=usize::MAX;
                let mut win=(0,0);
                for &(a,b) in &bins[r as usize]{
                    let mut m=a|b;
                    if m>>cap!=0{continue;}
                    let mut c=penalty*a.abs_diff(b) as usize/l as usize;
                    while m!=0 {
                        let j=m.trailing_zeros() as usize;
                        let len=cols[j].len();
                        if len>=target{c=usize::MAX;break;}
                        c+=32+len*90/target.max(1)+(1<<j)*24/(1<<k);
                        m&=m-1;
                    }
                    if c<cost{cost=c;win=(a,b);}
                }
                if cost==usize::MAX{left.push((q,r));continue;}
                let (a,b)=win;
                bias+=b as u64;lo+=a.min(b) as u64;hi+=a.max(b) as u64;
                for j in 0..width{if (a|b)>>j&1!=0{cols[j].push((q,b>>j&1!=0));}}
            }
            let h=cols.iter().map(Vec::len).max().unwrap();
            let groups=(left.len()+3)/4;
            if hi-lo+(groups+1) as u64*(l-1) as u64+reserve >=  (l as u64)<<(acc.len()-k){continue;}
            let mut price=groups*(2*acc.len()+5);
            for i in 0..h{
                let start=cols.iter().position(|v|v.len()>i).unwrap();
                price+=2*(acc.len()-start)-3;
            }
            if price<score{best=Some((cols,left,bias,lo,hi));score=price;}
        }
        }
        let mut remaining=Vec::new();
        let (cols,pack_bias,pack_lo,pack_bound)=if let Some((cols,left,bias,lo,hi))=best{
            for group in left.chunks(4){
                let mut tt=vec![0u32];
                for &(_,r) in group{for j in 0..tt.len(){tt.push((tt[j]+r)%l);}}
                remaining.push((group.iter().map(|s|s.0).collect::<Vec<_>>(),tt,0u64));
            }
            (cols,bias,lo,hi)
        }else{remaining=chunks.to_vec();(Vec::new(),0,0,0)};


        let mut plan = Vec::with_capacity(chunks.len());
        let (mut lower, mut upper, mut shift) = (pack_lo, pack_bound, pack_bias+bias0);
        for (addr, tab, _) in &remaining {
            let w = addr.len();
            if !(1..=4).contains(&w) || tab.len() != 1 << w { return None; }
            let fold = w >= 3;
            let len = if fold { tab.len() / 2 } else { tab.len() };
            let mut values = tab[..len].to_vec();
            if fold {
                // 2*b + T(x) + T(!x) == mask (mod l). Use the central
                // representative of T(x)+b to minimize the span of the pair.
                let twice = (mask + l - tab[2 * len - 1] % l) % l;
                let bias = (twice + (twice & 1) * l) / 2;
                shift += bias as u64;
                let start = (mask - l) / 2;
                for (j, v) in values.iter_mut().enumerate() {
                    *v = start + (*v + bias + l - start % l) % l;
                    if (mask - *v) % l != (tab[2 * len - 1 - j] + bias) % l { return None; }
                }
            }
            let mut lo = *values.iter().min()?;
            let mut hi = *values.iter().max()?;
            if fold { (lo, hi) = (lo.min(mask - hi), hi.max(mask - lo)); }
            lower += lo as u64;
            upper += hi as u64;
            plan.push((values, hi as u64));
        }
        // Subtract the largest shift-congruent integer <= lower. Even if
        // the uncorrected sum wraps, its corrected representative fits.
        let modulus = l as u64;
        let residual = (lower + modulus - shift % modulus) % modulus;
        let bound = upper - lower + residual;
        if bound + reserve >= modulus << (acc.len() - k) { return None; }
        let mut prefix = initial;
        for (_ci, ((addr, _, _), (mut anf, hi))) in remaining.iter().zip(plan).enumerate() {
            let w = anf.len().trailing_zeros() as usize;
            let fold = w != addr.len();
            let mut wires = [0u16; 9];
            if fold {
                wires[8] = addr[w];
                self.fan(addr[w], &addr[..w]);
            }
            // Compute monomials only on the reduced address.
            let mut products = Vec::new();
            for m in 1..anf.len() {
                let bit = m.trailing_zeros() as usize;
                let prev = m & (m - 1);
                wires[m] = if prev == 0 { addr[bit] } else {
                    let q = anc[products.len()];
                    self.ccx(wires[prev], addr[bit], q);
                    products.push((wires[prev], addr[bit], q));
                    q
                };
            }
            for j in 0..w {
                for m in 0..anf.len() {
                    if m & (1 << j) != 0 { anf[m] ^= anf[m ^ (1 << j)]; }
                }
            }
            // Clean target: build each row from zero or one already formed
            // row, whichever needs the fewest extra XORs. Bit 8 is the sign.
            let dst = if prefix == 0 { &acc[..k] } else { &wide[..k] };
            let mut rows = [0u16; 10];
            let mut from = [None; 10];
            let mut best = [0u32; 10];
            let mut loads = Vec::new();
            for j in 0..k {
                let mut row = if fold { 1u16 << 8 } else { 0 };
                for (m, &v) in anf.iter().enumerate() { row |= (((v >> j) & 1) as u16) << m; }
                rows[j] = row;
                best[j] = row.count_ones();
            }
            // Prim tree rooted at zero. An edge costs one copy plus
            // the number of coefficients that differ from its parent.
            for _ in 0..k {
                let j = (0..k).min_by_key(|&i| best[i]).unwrap();
                best[j] = u32::MAX;
                let mut diff = rows[j];
                if let Some(i) = from[j] {
                    loads.push((dst[i], dst[j]));
                    diff ^= rows[i];
                }
                for i in 0..k {
                    let cost = 1 + (rows[i] ^ rows[j]).count_ones();
                    if best[i] != u32::MAX && cost < best[i] {
                        best[i] = cost;
                        from[i] = Some(j);
                    }
                }
                while diff != 0 {
                    let m = diff.trailing_zeros() as usize;
                    loads.push((if m == 0 { NONE } else { wires[m] }, dst[j]));
                    diff &= diff - 1;
                }
            }
            for &(q, b) in &loads { if q == NONE { self.x(b); } else { self.cx(q, b); } }
            let seeded=prefix!=0;
            prefix += hi;
            if seeded {
                let n = ((u64::BITS - prefix.leading_zeros()) as usize).clamp(k, acc.len());
                self.cuccaro_zero_slice_add(&wide[..n], &acc[..n], c0, k, n);
                for &(q, b) in loads.iter().rev() { if q == NONE { self.x(b); } else { self.cx(q, b); } }
            }
            for &(a, b, q) in products.iter().rev() { self.ccx(a, b, q); }
            if fold { self.fan(addr[w], &addr[..w]); }
        }
        for i in (0..cols.iter().map(Vec::len).max().unwrap_or(0)).rev(){
            let start=cols.iter().position(|v|v.len()>i).unwrap();
            let mut row=Vec::new();
            for (j,v) in cols.iter().enumerate(){
                if let Some(&(q,inv))=v.get(i){row.push((j,q,inv));}
            }
            let load=|vm:&mut Self,dst:&[u16]|{
                for &(j,q,inv) in &row{vm.cx(q,dst[j]);if inv{vm.x(dst[j]);}}
            };
            let seeded=prefix!=0;
            prefix+=row.iter().map(|&(j,_,_)|1u64<<j).sum::<u64>();
            if !seeded {load(self,acc);continue;}
            let n=((64-prefix.leading_zeros()) as usize).min(acc.len());
            load(self,wide);
            if n>start+1{
                self.cuccaro_zero_slice_add(&wide[start..n],&acc[start..n],c0,width.min(n)-start,n-start);
            }else{self.cx(wide[start],acc[start]);}
            load(self,wide);
        }
        let correction = lower.wrapping_sub(residual) & ((1u64 << acc.len()) - 1);
        if correction != 0 {
            let j = correction.trailing_zeros() as usize;
            for (i, &q) in wide.iter().enumerate() { if correction >> i & 1 == 1 { self.x(q); } }
            self.sub_z0(&wide[j..], &acc[j..], c0);
            for (i, &q) in wide.iter().enumerate() { if correction >> i & 1 == 1 { self.x(q); } }
        }
        Some(bound)
    }

    // Add up to three independently rounded weights per carry ladder.
    // ANF masks describe the exact selected sum modulo the output width.
    fn plain_fixed_groups(&mut self, dst: &[u16], ctl: &[u16], weights: &[u128], clean: &[u16], pad: &[u16]) {
        assert!(dst.len()<=128 && weights.len()==ctl.len());
        let mut pos=0;
        while pos<ctl.len() {
            let rem=ctl.len()-pos;
            let mut w=if rem==4 {2} else {rem.min(3)};
            while w>1 {
                let free=clean.len().saturating_sub((1<<w)-w);
                if free*(free+1)/2+2>=dst.len() || (w==2 && !pad.is_empty() && free>=5) { break; }
                w-=1;
            }
            let mut basis=[0u16;8];
            let mut anf=[0u128;8];
            let mut ops=Vec::new();
            for m in 1usize..1<<w {
                let i=pos+m.trailing_zeros() as usize;
                let prev=m&(m-1);
                anf[m]=anf[prev].wrapping_add(weights[i]);
                basis[m]=if prev==0 { ctl[i] } else {
                    let z=clean[ops.len()];
                    self.ccx(ctl[i],basis[prev],z);
                    ops.push((ctl[i],basis[prev],z));
                    z
                };
            }
            for j in 0..w {
                for m in 1..1<<w { if m>>j&1!=0 { anf[m]^=anf[m^(1<<j)]; } }
            }
            let mut mask=[0u8;129];
            for j in 0..dst.len() {
                for m in 1..1<<w { mask[j]|=(((anf[m]>>j)&1) as u8)<<m; }
            }
            let tmp=&clean[ops.len()..];
            let k=tmp.len()-1;
            let cap=k*(k+1)/2;
            let z=tmp[k];
            let mut start=0;
            while start<dst.len() {
                if mask[start]==0 { start+=1; continue; }
                let spill=dst.len()-start>cap+2;
                let end=if spill {start+cap} else {dst.len()};
                let mut free=k;
                let mut cin=z;
                let mut stack=Vec::new();
                while start<end {
                    let left=end-start;
                    if !spill && left<=free+2 {
                        self.group_limb(&dst[start..],&mask[start..],&basis,&tmp[..free],cin,None,true);
                        break;
                    }
                    let n=if spill {free} else {free.min(left-free-1)};
                    free-=1;
                    let next=tmp[free];
                    self.group_limb(&dst[start..start+n],&mask[start..],&basis,&tmp[..free],cin,Some(next),false);
                    stack.push((start,n,free,cin,next));
                    cin=next;
                    start+=n;
                }
                if spill {
                    let a=&pad[..dst.len()-end];
                    self.add(a,&dst[end..],cin,-1,-1);
                    self.sub_z0(a,&dst[end..],z);
                }
                for (off,n,avail,prev,next) in stack.into_iter().rev() {
                    self.group_limb(&dst[off..off+n],&mask[off..],&basis,&tmp[..avail],prev,Some(next),true);
                }
                start=end;
            }
            for &(a,b,z) in ops.iter().rev() { self.ccx(a,b,z); }
            pos+=w;
        }
    }

    fn group_limb(&mut self, b: &[u16], mask: &[u8], basis: &[u16;8], tmp: &[u16],
                  cin: u16, cout: Option<u16>, write: bool) {
        let steps=b.len()-usize::from(cout.is_none());
        let t=|i:usize| if i==0 {cin} else {tmp[i-1]};
        let sink=cout.unwrap_or(b[b.len()-1]);
        let load=|vm:&mut Vm,mut m:u8,q:u16| {
            while m!=0 {
                vm.cx(basis[m.trailing_zeros() as usize],q);
                m&=m-1;
            }
        };
        load(self,mask[0],cin);
        if steps==0 { self.cx(cin,sink); }
        for i in 0..steps {
            let last=i+1==steps;
            let q=if last {sink} else {t(i+1)};
            load(self,mask[i],b[i]);
            self.ccx(t(i),b[i],q);
            load(self,if last && cout.is_some(){mask[i]}else{mask[i]^mask[i+1]},q);
        }
        for i in (0..steps).rev() {
            if i+1<steps {
                load(self,mask[i]^mask[i+1],t(i+1));
                self.ccx(t(i),b[i],t(i+1));
            }
            load(self,mask[i],b[i]);
            if write { self.cx(t(i),b[i]); }
        }
        load(self,mask[0],cin);
    }


    // Compare complete carry ladders, including the final bias repayment.
    pub fn scan_fixed_groups(&mut self, dst:&[u16],ctl:&[u16],weights:&[u128],clean:&[u16],pad:&[u16]){
        self.cap_begin();
        self.plain_fixed_groups(dst,ctl,weights,clean,pad);
        let mut best=self.cap_end();
        let cost=|b:&Block|(b.g.iter().filter(|&&g|g>>32!=NONE as u64).count(),b.g.len());
        for max in [4,3]{
            let mut plan=Vec::new();
            let mut left=ctl.len();
            while left>0{
                let mut w=max.min(left);
                while w>0 {
                    let m=if w==left{w}else{w-1};
                    let k=clean.len().saturating_sub((1<<m)-m);
                    if k>=1 && k*(k+1)/2+2>=dst.len(){break;}
                    w-=1;
                }
                if w==0{break;}
                plan.push(w);
                left-=w;
            }
            if left!=0 || plan.len()<2{continue;}
            self.cap_begin();
            self.complement_fixed(dst,ctl,weights,clean,pad,&plan);
            let trial=self.cap_end();
            if cost(&trial)<cost(&best){best=trial;}
        }
        self.play(&best,false);
    }

    fn complement_fixed(&mut self,dst:&[u16],ctl:&[u16],weights:&[u128],clean:&[u16],pad:&[u16],plan:&[usize]){
        let mut off=0;
        let mut debt=0u128;
        for &len in plan{
            let fold=off+len<ctl.len();
            let w=len-fold as usize;
            let sign=ctl[off+w.min(len-1)];
            let mut basis=[0u16;16];
            let mut anf=[0u128;16];
            let mut ops=Vec::new();
            let total=weights[off..off+len].iter().fold(0u128,|s,&u|s.wrapping_add(u));
            // Complementary subset values add to -1 (odd total) or
            // zero (even total). In the latter case supply carry-in.
            let carry=fold && total&1==0;
            let bias=if fold{total.wrapping_neg()>>1}else{debt};
            debt=debt.wrapping_sub(bias);
            anf[0]=bias;
            if fold {self.fan(sign,&ctl[off..off+w]);basis[8]=sign;}
            for m in 1usize..1<<w{
                let i=off+m.trailing_zeros() as usize;
                let prev=m&(m-1);
                anf[m]=anf[prev].wrapping_add(weights[i]);
                basis[m]=if prev==0{ctl[i]}else{
                    let z=clean[ops.len()];
                    self.ccx(ctl[i],basis[prev],z);
                    ops.push((ctl[i],basis[prev],z));
                    z
                };
            }
            for j in 0..w{
                for m in 0..1<<w{if m>>j&1!=0{anf[m]^=anf[m^(1<<j)];}}
            }
            let mut mask=[0u16;129];
            for j in 0..dst.len(){
                for m in 0..1<<w {mask[j]|=(((anf[m]>>j)&1) as u16)<<m;}
                if fold{mask[j]|=1<<8;}
            }
            let tmp=&clean[ops.len()..];
            let k=tmp.len()-1;
            let cap=k*(k+1)/2;
            let z=tmp[k];
            if carry {self.cx(sign,z);}
            let mut start=0;
            while start<dst.len() {
                if !(start==0 && carry) && mask[start]==0 { start+=1; continue; }
                let spill=dst.len()-start>cap+2;
                let end=if spill {start+cap} else {dst.len()};
                let mut free=k;
                let mut cin=z;
                let mut stack=Vec::new();
                while start<end {
                    let left=end-start;
                    if !spill && left<=free+2 {
                        self.complement_limb(&dst[start..],&mask[start..],&basis,&tmp[..free],cin,None,true);
                        break;
                    }
                    let n=if spill {free} else {free.min(left-free-1)};
                    free-=1;
                    let next=tmp[free];
                    self.complement_limb(&dst[start..start+n],&mask[start..],&basis,&tmp[..free],cin,Some(next),false);
                    stack.push((start,n,free,cin,next));
                    cin=next;
                    start+=n;
                }
                if spill {
                    let a=&pad[..dst.len()-end];
                    self.add(a,&dst[end..],cin,-1,-1);
                    self.sub_z0(a,&dst[end..],z);
                }
                for (off,n,avail,prev,next) in stack.into_iter().rev() {
                    self.complement_limb(&dst[off..off+n],&mask[off..],&basis,&tmp[..avail],prev,Some(next),true);
                }
                start=end;
            }
            if carry {self.cx(sign,z);}
            for &(a,b,z) in ops.iter().rev() { self.ccx(a,b,z); }
            if fold {self.fan(sign,&ctl[off..off+w]);}
            off+=len;
        }
        assert_eq!(off,ctl.len());
    }

    fn complement_limb(&mut self, b: &[u16], mask: &[u16], basis: &[u16;16], tmp: &[u16],
                  cin: u16, cout: Option<u16>, write: bool) {
        let steps=b.len()-usize::from(cout.is_none());
        let t=|i:usize| if i==0 {cin} else {tmp[i-1]};
        let sink=cout.unwrap_or(b[b.len()-1]);
        let load=|vm:&mut Vm,mut m:u16,q:u16| {
            while m!=0 {
                if m&1!=0 {vm.x(q);}else{vm.cx(basis[m.trailing_zeros() as usize],q);}
                m&=m-1;
            }
        };
        load(self,mask[0],cin);
        if steps==0 { self.cx(cin,sink); }
        for i in 0..steps {
            let last=i+1==steps;
            let q=if last {sink} else {t(i+1)};
            load(self,mask[i],b[i]);
            self.ccx(t(i),b[i],q);
            load(self,if last && cout.is_some(){mask[i]}else{mask[i]^mask[i+1]},q);
        }
        for i in (0..steps).rev() {
            if i+1<steps {
                load(self,mask[i]^mask[i+1],t(i+1));
                self.ccx(t(i),b[i],t(i+1));
            }
            load(self,mask[i],b[i]);
            if write { self.cx(t(i),b[i]); }
        }
        load(self,mask[0],cin);
    }


    // Add two controlled runtime words. Each packet recycles the
    // initial carry lane as soon as the first limb has been read.
    // Add a small group of public weights selected by quantum bits.
    // Runtime coefficients are the binary ANF of the subset sums.
    pub fn scan_public(&mut self,cl:&mut super::cl::Cl,dst:&[u16],ctl:&[u16],words:&[Vec<u32>],
                       clean:&[u16],pad:&[u16],rev:bool,tail:bool){
        assert!(!self.capturing() && ctl.len()==words.len());
        let n=dst.len();
        let mut off=0;
        while off<ctl.len() {
            let left=ctl.len()-off;
            let mut w=if left==4{2}else{left.min(3)};
            while w>1 {
                let free=clean.len().saturating_sub((1<<w)-w);
                if free*(free+1)/2+2>=n {break;}
                w-=1;
            }
            if w==1 {
                let (&z,tmp)=clean.split_last().unwrap();
                self.cap_begin();
                self.scan_weight(dst,&words[off],ctl[off] as i32,tmp,pad,z);
                let op=self.cap_end();
                self.play(&op,rev);
                off+=1;
                continue;
            }
            // Coefficients of individual controls are the original words.
            // Pair coefficients are carry-ins. The cubic coefficient is
            // carry(x+y,z) XOR carry(x,z) XOR carry(y,z).
            let mut tab=vec![vec![];1<<w];
            for j in 0..w {
                let row=&words[off+j];
                assert!(row.len()==n && row.iter().all(|&i|i>=2 && i<65535));
                tab[1<<j]=row.iter().map(|&i|(i-2) as u16).collect::<Vec<_>>();
            }
            let base=if tail {cl.next-5*n} else {cl.next};
            let size=if w==2 {n+1}else{4*n+2};
            assert!(base+size<51700 && (!tail || base+size<=cl.next));
            assert!(tab.iter().flatten().all(|&i|!(base..base+size).contains(&(i as usize))));
            let slot=|j:usize| (base+j) as u16;
            let tmp=slot(size-1);
            let aux=slot(size-2);
            let flip=|vm:&mut Self,q:u16,b:u16|vm.rec([3,q,b,NONE]);
            let zero=|vm:&mut Self,q:u16|vm.rec([4,q,NONE,NONE]);
            for (r,m) in [3usize,5,6,7].into_iter().take(if w==2 {1}else{4}).enumerate(){
                let low=m & m.wrapping_neg();
                let hi=m^low;
                let v:Vec<u16>=(0..n).map(|j|slot(r*n+j)).collect();
                zero(self,v[0]);
                for j in 0..n-1 {
                    let x=tab[low][j];
                    let y=if m==7 {
                        zero(self,aux);
                        for b in [tab[2][j],tab[4][j],tab[6][j]] {flip(self,aux,b);}
                        aux
                    } else {tab[hi][j]};
                    let d=v[j+1];
                    // d = x XOR ((x XOR y) AND (x XOR carry)).
                    self.rec([5,tmp,NONE,NONE]);
                    flip(self,tmp,x);flip(self,tmp,y);
                    zero(self,d);flip(self,d,x);flip(self,d,v[j]);
                    self.rec([4,d,tmp,NONE]);flip(self,d,x);
                }
                if m==7 {
                    for j in 1..n {
                        flip(self,v[j],tab[3][j]);flip(self,v[j],tab[5][j]);
                    }
                }
                tab[m]=v;
            }
            self.cap_begin();
            let mut mon=Vec::new();
            let mut basis=vec![0;1<<w];
            for m in 1usize..1<<w {
                let a=ctl[off+m.trailing_zeros() as usize];
                let p=m&(m-1);
                basis[m]=if p==0 {a}else{
                    let q=clean[mon.len()];
                    self.ccx(a,basis[p],q);
                    mon.push((a,basis[p],q));
                    q
                };
            }
            let load=|vm:&mut Self,i:usize,q:u16|{
                for m in 1..1<<w {
                    if i+1 < (m as usize).count_ones() as usize {continue;}
                    vm.krt(&[q],&[tab[m][i] as u32+2],basis[m] as i32);
                }
            };
            let pool=&clean[mon.len()..];
            let limb=|vm:&mut Self,start:usize,len:usize,cin:u16,cout:Option<u16>,write:bool|{
                let steps=len-usize::from(cout.is_none());
                let carry=|i:usize| if i==0 {cin}else{pool[i-1]};
                let sink=cout.unwrap_or(dst[start+len-1]);
                if cout.is_none(){load(vm,start+len-1,sink);}
                if steps==0 {vm.cx(cin,sink);return;}
                for i in 0..steps{
                    let target=if i+1==steps {sink}else{carry(i+1)};
                    let p=start+i;
                    // Center majority on the incoming carry. Read the
                    // selected public bit only once in each direction.
                    vm.cx(carry(i),dst[p]);vm.cx(carry(i),target);
                    load(vm,p,carry(i));
                    vm.ccx(carry(i),dst[p],target);
                }
                for i in (0..steps).rev(){
                    let p=start+i;
                    if i+1<steps{
                        vm.ccx(carry(i),dst[p],carry(i+1));

                    }
                    if write {vm.cx(carry(i),dst[p]);}
                    load(vm,p,carry(i));
                    vm.cx(carry(i),dst[p]);
                    if i+1<steps {vm.cx(carry(i),carry(i+1));}
                }
            };
            let mut free=pool.len()-1;
            let mut cin=pool[free];
            let mut stack=Vec::new();
            let mut start=0;
            while n-start>free+2 {
                let len=free.min(n-start-free-1);
                free-=1;
                let next=pool[free];
                limb(self,start,len,cin,Some(next),false);
                stack.push((start,len,cin,next));
                start+=len;cin=next;
            }
            limb(self,start,n-start,cin,None,true);
            for (i,len,prev,next) in stack.into_iter().rev(){limb(self,i,len,prev,Some(next),true);}
            for (a,b,q) in mon.into_iter().rev(){self.ccx(a,b,q);}
            let g=self.cap_end();
            self.play(&g,rev);
            for j in 0..size {zero(self,slot(j));}
            off+=w;
        }
    }

    pub fn scan_weight_pair(&mut self, dst: &[u16], words: &[Vec<u32>],
                            controls: &[u16], clean: &[u16], pad: &[u16]) {
        let k = clean.len() - 1;
        assert!(k >= 3 && pad.len() >= dst.len());
        let capacity = k + k * (k + 1) / 2;
        for side in 0..2 {
            let bits = &words[side];
            let ctl = controls[side] as i32;
            assert_eq!(bits.len(), dst.len());
            let mut pos = 0;
            while pos < dst.len() {
                let spill = dst.len() - pos > capacity + 2;
                let end = if spill { pos + capacity } else { dst.len() };
                let mut stack = Vec::new();
                let mut i = pos;
                let mut cin = clean[0];
                let mut avail = k;
                // The previous subtraction used 1-carry. Add back
                // its unit bias at this packet's least significant bit.
                let bias = side == 1 && pos > 0;
                while i < end {
                    let first = i == pos;
                    let pool = if first { &clean[1..] } else { &clean[..avail] };
                    if first && bias { self.x(cin); }
                    if !spill && end - i <= pool.len() + 2 {
                        self.scan_limb(&dst[i..], &bits[i..], ctl, pool, cin, None, true);
                        if first && bias { self.x(cin); }
                        break;
                    }
                    let n = if spill { pool.len() } else { pool.len().min(end - i - 1) };
                    let (&next, work) = pool.split_last().unwrap();
                    self.scan_limb(&dst[i..i+n], &bits[i..i+n], ctl, work, cin, Some(next), false);
                    if first && bias { self.x(cin); }
                    stack.push((i,n,work,cin,next));
                    cin = next;
                    if !first { avail -= 1; }
                    i += n;
                }
                if spill {
                    let hi = &dst[end..];
                    let p = &pad[..hi.len()];
                    if side == 0 {
                        self.add(p, hi, cin, -1, -1);
                    } else {
                        self.x(cin);
                        self.sub(p, hi, cin, -1, -1);
                        self.x(cin);
                    }
                }
                for (off,n,work,prev,next) in stack.into_iter().rev() {
                    if off == pos && bias { self.x(prev); }
                    self.scan_limb(&dst[off..off+n], &bits[off..off+n], ctl, work, prev, Some(next), true);
                    if off == pos && bias { self.x(prev); }
                }
                pos = end;
            }
        }
    }

    // Controlled classical add. The first incoming carry is zero. Each
    // intermediate limb leaves only its final carry live during recursion.
    // The same ladder erases it when writing the sum on return.
    pub fn scan_weight(&mut self, mut b: &[u16], ids: &[u32], ctl: i32,
                       tmp: &[u16], pad: &[u16], z: u16) {
        let k = tmp.len();
        assert!(k > 0);
        let mut bits: Vec<_> = ids.iter().copied().take(b.len()).collect();
        bits.resize(b.len(), 1); // KRT's zero sentinel
        let mut pos = 0;
        let cap = k * (k + 1) / 2;
        while !b.is_empty() {
            if bits[pos] == 1 { b = &b[1..]; pos += 1; continue; }
            // With very little space, pass one packet carry through a
            // borrowed high word. Cancel that word before the next packet.
            let spill = b.len() > cap + 2;
            let end = if spill { cap } else { b.len() };
            let mut start = 0;
            let mut free = k;
            let mut cin = z;
            let mut stack = Vec::new();
            while start < end {
                let left = end - start;
                if !spill && left <= free + 2 {
                    self.scan_limb(&b[start..], &bits[pos+start..], ctl, &tmp[..free], cin, None, true);
                    break;
                }
                let n = if spill { free } else { free.min(left - free - 1) };
                free -= 1;
                let flag = tmp[free];
                self.scan_limb(&b[start..start+n], &bits[pos+start..pos+start+n], ctl,
                               &tmp[..free], cin, Some(flag), false);
                stack.push((start, n, free, cin, flag));
                cin = flag;
                start += n;
            }
            if spill {
                let hi = &b[end..];
                self.add(&pad[..hi.len()], hi, cin, -1, -1);
                self.sub_z0(&pad[..hi.len()], hi, z);
            }
            for (off, n, space, prev, flag) in stack.into_iter().rev() {
                self.scan_limb(&b[off..off+n], &bits[pos+off..pos+off+n], ctl,
                               &tmp[..space], prev, Some(flag), true);
            }
            b = &b[end..];
            pos += end;
        }
    }

    fn scan_limb(&mut self, b: &[u16], bits: &[u32], ctl: i32, tmp: &[u16],
                 cin: u16, cout: Option<u16>, write: bool) {
        let n = b.len();
        let steps = n - usize::from(cout.is_none());
        let carry = |i: usize| if i == 0 { cin } else { tmp[i-1] };
        let sink = cout.unwrap_or(b[n-1]);
        // maj(c,b,a) = a XOR ((c XOR a) AND (b XOR a)).
        // Store c XOR a in each live carry. The top sum has no carry out.
        if cout.is_none() { self.krt(&b[n-1..], &bits[n-1..], ctl); }
        if steps == 0 { self.cx(cin, sink); return; }
        for i in 0..steps {
            let dest = if i + 1 == steps { sink } else { carry(i+1) };
            self.krt(&[carry(i), b[i], dest], &[bits[i]; 3], ctl);
            self.ccx(carry(i), b[i], dest);
        }
        for i in (0..steps).rev() {
            if i + 1 < steps {
                self.ccx(carry(i), b[i], carry(i+1));
                self.krt(&[carry(i+1)], &bits[i..=i], ctl);
            }
            self.krt(&[carry(i)], &bits[i..=i], ctl);
            if write {
                self.cx(carry(i), b[i]);
            } else {
                self.krt(&b[i..=i], &bits[i..=i], ctl);
            }
        }
    }

    // One controlled constant limb. With cout, toggle it by the outgoing
    // carry. Without cout, write the last sum directly into the top digit.
    fn inject_limb(&mut self, q: u16, value: u64, b: &[u16], work: &[u16],
                   cin: Option<u16>, cout: Option<u16>, write: bool) {
        let n = b.len();
        let steps = if cout.is_some() { n } else { n - 1 };
        let bit = |i: usize| i < n && (value >> i) & 1 != 0;
        let seed = cin.unwrap_or(q);
        let t = |i: usize| if i == 0 { seed } else { work[i - 1] };
        let sink = cout.unwrap_or(b[n - 1]);
        debug_assert!(cin.is_some() || bit(0));
        // T_i = carry_i XOR (q * digit_i). With no incoming wire the
        // first active digit is odd, so carry_1 is simply q AND b[0].
        let mask = |i: usize| bit(i) && (i != 0 || cin.is_some());
        if mask(0) { self.cx(q, seed); }
        for i in 0..steps {
            let dst = if i + 1 == steps { sink } else { t(i + 1) };
            if mask(i) { self.cx(q, b[i]); }
            self.ccx(t(i), b[i], dst);
            if mask(i) != bit(i + 1) { self.cx(q, dst); }
        }
        if steps == 0 { self.cx(seed, sink); }
        for i in (0..steps).rev() {
            if i + 1 < steps {
                if mask(i) != bit(i + 1) { self.cx(q, t(i + 1)); }
                self.ccx(t(i), b[i], t(i + 1));
            }
            if mask(i) { self.cx(q, b[i]); }
            if write { self.cx(t(i), b[i]); }
        }
        if mask(0) { self.cx(q, seed); }
    }

    // Carry up through the limbs, then erase each carry while writing
    // its low sum. All lanes in work enter and leave zero.
    pub fn inject_fixed(&mut self, acc: &[u16], q: u16, value: u64, work: &[u16]) {
        assert!(acc.len() <= 64);
        let mut start = value.trailing_zeros() as usize;
        if start >= acc.len() { return; }
        let mut limbs = Vec::new();
        let mut free = work.len();
        let mut cin = None;
        while acc.len() - start > free + 2 {
            assert!(free > 0);
            let len = (acc.len() - start - free - 1).min(free);
            free -= 1;
            let next = work[free];
            let lo = &acc[start..start + len];
            self.inject_limb(q, value >> start, lo, &work[..free], cin, Some(next), false);
            limbs.push((start, lo, free, cin, next));
            cin = Some(next);
            start += len;
        }
        self.inject_limb(q, value >> start, &acc[start..], &work[..free], cin, None, true);
        for (off, lo, avail, prev, next) in limbs.into_iter().rev() {
            self.inject_limb(q, value >> off, lo, &work[..avail], prev, Some(next), true);
        }
    }

    // Count products on a diagonal. The count starts at zero, optionally
    // seeded with the unpaired square bit. Every temporary is returned
    // before weighting the diagonal. The width grows only at powers of two.
    pub fn diagonal_count(&mut self, cnt: &[u16], tmp: &[u16], square: Option<u16>,
                          pairs: &[(u16, u16)]) {
        let seed = usize::from(square.is_some());
        if let Some(x) = square { self.cx(x, cnt[0]); }
        let bits = |x: usize| (usize::BITS - x.leading_zeros()) as usize;
        assert_eq!(cnt.len(), bits(seed + pairs.len()));
        let mut best = vec![(0usize, 0usize); pairs.len()+1];
        for i in 1..=pairs.len() {
            let w = bits(i + seed);
            let add = (2*w).saturating_sub(3);
            best[i] = (best[i-1].0 + 2 + add, 1);
            for n in 2..=i.min(tmp.len()) {
                let levels = bits(n);
                let carries = n - n.count_ones() as usize;
                let extra = if i == n && seed == 0 { 0 } else { 1 + w.saturating_sub(levels+2) };
                let release = (n + carries + extra).saturating_sub(tmp.len());
                if n + carries > tmp.len() || release > 2 || (release > 0 && n < 3) { continue; }
                let cost = best[i-n].0 + 2*(n + carries + release) + if i == n && seed == 0 { 0 } else { add };
                if cost < best[i].0 { best[i] = (cost, n); }
            }
        }
        let mut groups = Vec::new();
        let mut i = pairs.len();
        while i != 0 {
            let n = best[i].1;
            groups.push((i-n, i));
            i -= n;
        }
        for (start, end) in groups.into_iter().rev() {
            let w = bits(seed + end);
            let n = end-start;
            if n == 1 {
                let (a, b) = pairs[start];
                self.ccx(a, b, tmp[0]);
                self.cinc_clean(tmp[0], &cnt[..w], &tmp[1..]);
                self.ccx(a, b, tmp[0]);
                continue;
            }
            self.cap_begin();
            for (&(a,b), &p) in pairs[start..end].iter().zip(tmp) { self.ccx(a,b,p); }
            let mut next = n;
            let mut col = tmp[..n].to_vec();
            let mut word = Vec::new();
            while !col.is_empty() {
                let mut high = Vec::new();
                while col.len() >= 2 {
                    let a = col.pop().unwrap();
                    let b = col.pop().unwrap();
                    let c = tmp[next];
                    next += 1;
                    if let Some(d) = col.pop() {
                        // c = d XOR (a XOR d)(b XOR d), b = a XOR b XOR d.
                        self.cx(d,c);
                        self.cx(d,a);
                        self.cx(d,b);
                        self.ccx(a,b,c);
                        self.cx(d,a);
                        self.cx(a,b);
                    } else {
                        self.ccx(a,b,c);
                        self.cx(a,b);
                    }
                    col.push(b);
                    high.push(c);
                }
                word.push(col[0]);
                col = high;
            }
            // The first triple left products n-1 and n-3 unchanged.
            // Clear only as many as needed for the high carry ladder.
            let k = word.len();
            let mut free = tmp[next..].to_vec();
            if start != 0 || seed != 0 {
                while free.len() < 1 + w.saturating_sub(k+2) {
                    let j = if free.len() == tmp.len()-next { n-1 } else { n-3 };
                    let (a,b) = pairs[start+j];
                    self.ccx(a,b,tmp[j]);
                    free.push(tmp[j]);
                }
            }
            let pack = self.cap_end();
            self.play(&pack, false);
            if start == 0 && seed == 0 {
                for (&p, &q) in word.iter().zip(cnt) { self.cx(p,q); }
            } else {
                // zero_terminal omits the upper two addend positions
                // when they are in the known-zero slice.
                word.extend_from_slice(&free[1..1+w.saturating_sub(k+2)]);
                word.resize(w, NONE);
                self.cuccaro_zero_slice_add(&word, &cnt[..w], free[0], k, w);
            }
            self.play(&pack, true);
        }
    }

    /// C += ctl with clean carry lanes (`anc.len() >= n.saturating_sub(2)`).
    pub fn cinc_clean(&mut self, ctl: u16, c: &[u16], anc: &[u16]) {
        let n = c.len();
        if n == 0 { return; }
        if n == 2 {
            self.ccx(ctl, c[0], c[1]);
        } else if n >= 3 {
            self.ccx(ctl, c[0], anc[0]);
            for i in 1..n - 2 { self.ccx(anc[i - 1], c[i], anc[i]); }
            self.ccx(anc[n - 3], c[n - 2], c[n - 1]);
            for i in (1..n - 1).rev() {
                self.cx(anc[i - 1], c[i]);
                if i >= 2 { self.ccx(anc[i - 2], c[i - 1], anc[i - 1]); } else { self.ccx(ctl, c[0], anc[0]); }
            }
        }
        self.cx(ctl, c[0]);
    }
    // Inverse of cinc_clean. Each new low output bit is already
    // complemented on borrow, so no X layers are needed.
    pub fn cdec_clean(&mut self, ctl: u16, c: &[u16], anc: &[u16]) {
        let n = c.len();
        if n == 0 { return; }
        self.cx(ctl, c[0]);
        if n == 1 { return; }
        let prev = |i: usize| if i == 0 { ctl } else { anc[i - 1] };
        for i in 0..n - 2 {
            self.ccx(prev(i), c[i], anc[i]);
            self.cx(anc[i], c[i + 1]);
        }
        self.ccx(prev(n - 2), c[n - 2], c[n - 1]);
        for i in (0..n - 2).rev() {
            self.ccx(prev(i), c[i], anc[i]);
        }
    }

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
        self.cx(a[k_lo - 1], ak_copy);
        for i in 1..k_lo {
            self.cx(a[i], b[i]);
        }
        for i in (1..k_lo - 1).rev() {
            self.cx(a[i], a[i + 1]);
        }
    }
    /// 1-time block-end decode (exact inverse of `ttk_lo_encode_1wire`).
    pub fn ttk_lo_decode_1wire(&mut self, a: &[u16], b: &[u16], k_lo: usize, ak_copy: u16) {
        assert!(k_lo >= 3 && k_lo < a.len() && a.len() == b.len());
        for i in 1..k_lo - 1 {
            self.cx(a[i], a[i + 1]);
        }
        for i in 1..k_lo {
            self.cx(a[i], b[i]);
        }
        self.cx(a[k_lo - 1], ak_copy);
    }
    /// Exact 1-wire-assisted Hybrid `TTK-Lo(0..k_lo) + Cuccaro-Hi(k_lo..n)` inner loop adder:
    /// Adds `b += a mod 2^n` assuming `b[k_lo..n]` is plain and `a[0..k_lo], b[0..k_lo], ak_copy` are in
    /// `ttk_lo_encode_1wire` form; restores `c0 == |0>`, updates plain `b[k_lo..n]`, preserves encoded low slice.
    /// The copy of a[k_lo-1] is both the TTK carry target and the
    /// high adder carry input. It returns to its original value each step.
    pub fn ttk_lo_cuccaro_hi_1wire(&mut self, a: &[u16], b: &[u16], k_lo: usize, _z: u16, ak_copy: u16) {
        self.ttk_scan_top(a, b, k_lo, ak_copy, false);
    }

    // I-prime. Return the current upper Y labels for the hit test
    // and the corresponding V XOR Y labels for the next adder.
    pub fn ip_labels(v: &[u16], y: &[u16], j: usize, steps: usize) -> (Vec<u16>, Vec<u16>) {
        let mut vel = v.to_vec();
        let mut pos = y.to_vec();
        let mut lo = 0;
        let lengths: &[usize] = if steps % 64 == 0 { &[32] } else { &[16, 16] };
        for &len in lengths {
            for i in 0..len {
                let k = (i + len - (j / 2) % len) % len;
                pos[lo+i] = if j % 2 == 0 { y[lo+k] } else { v[lo+k] };
                vel[lo+i] = if j % 2 == 0 { v[lo+k] } else { y[lo+(k+len-1)%len] };
            }
            lo += len;
        }
        (vel, pos)
    }

    pub fn ip_rotate(&mut self, a: &[u16], b: &[u16], k: usize, c: u16,
                     vel: &[u16], pos: &[u16], steps: usize) {
        for i in 0..k-1 { self.ccx(b[i], a[i], a[i+1]); }
        self.ccx(b[k-1], a[k-1], c);
        let prev = |i: usize| if i == 0 { c } else { pos[i-1] };
        for i in 0..32 {
            self.cx(pos[i], prev(i));
            self.ccx(prev(i), vel[i], pos[i]);
        }
        self.scan_add_top(&vel[32..], &pos[32..], pos[31], false, false);
        let len = if steps % 64 == 0 { 32 } else { 16 };
        for lo in (0..32).step_by(len).rev() {
            let end = lo + len;
            let cur = pos[end-1];
            for i in (lo+1..end).rev() {
                self.ccx(prev(i), vel[i], cur);
                self.cx(prev(i), cur);
                self.cx(cur, vel[i]);
            }
            let x = prev(lo);
            self.ccx(x, vel[lo], cur);
            self.cx(cur, x);
            self.cx(x, cur);
            self.cx(x, vel[lo]);
        }
        self.ccx(b[k-1], a[k-1], c);
        self.cx(a[k-1], b[k-1]);
        for i in (0..k-1).rev() {
            self.ccx(b[i], a[i], a[i+1]);
            self.cx(a[i], b[i]);
        }
    }

    pub fn ttk_scan_top(&mut self, a: &[u16], b: &[u16], k_lo: usize, ak_copy: u16, masked: bool) {
        let n = a.len();
        assert!(k_lo >= 3 && k_lo < n && b.len() == n);
        let c0 = ak_copy;
        for i in 0..k_lo - 1 {
            self.ccx(b[i], a[i], a[i + 1]);
        }
        self.ccx(b[k_lo - 1], a[k_lo - 1], c0);
        let ah = &a[k_lo..n];
        let bh = &b[k_lo..n];
        if masked { self.scan_add_top(ah, bh, c0, false, false); }
        else { self.add_terminal(ah, bh, c0, -1, false); }
        self.ccx(b[k_lo - 1], a[k_lo - 1], c0);
        self.cx(a[k_lo - 1], b[k_lo - 1]);
        for i in (0..k_lo - 1).rev() {
            self.ccx(b[i], a[i], a[i + 1]);
            self.cx(a[i], b[i]);
        }
    }
    /// Exact `Cuccaro_z0` `b += a mod 2^n` where `c0 == |0>` and `a[zero_lo..zero_hi]` are structurally clean `|0>` wires
    /// (elides `3` redundant CX gates per clean-zero bit inside MAJ/UMA plus bit-0 `c0 == |0>` CX simplification).
    pub fn cuccaro_zero_slice_add(&mut self, a: &[u16], b: &[u16], c0: u16, zero_lo: usize, zero_hi: usize) {
        let n = a.len();
        assert!(b.len() == n && n >= 2 && zero_lo >= 1 && zero_lo <= zero_hi && zero_hi <= n);
        self.zero_terminal(a, b, c0, zero_lo, zero_hi, false);
    }
    pub fn cuccaro_zero_slice_sub(&mut self, a: &[u16], b: &[u16], c0: u16, zero_lo: usize, zero_hi: usize) {
        let n = a.len();
        assert!(b.len() == n && n >= 2 && zero_lo >= 1 && zero_lo <= zero_hi && zero_hi <= n);
        self.zero_terminal(a, b, c0, zero_lo, zero_hi, true);
    }
    fn zero_terminal(&mut self, a: &[u16], b: &[u16], c0: u16, lo: usize, hi: usize, rev: bool) {
        let p = a.len() - 2;
        let top = b[p + 1];
        let zero = |i| lo <= i && i < hi;
        if !zero(p + 1) { self.cx(a[p + 1], top); }
        if rev { self.cx(a[0], b[0]); }
        if p == 0 {
            self.ccx(a[0], b[0], top);
        } else {
            let prev = |i: usize| if i == 1 { c0 } else { a[i - 1] };
            self.ccx(a[0], b[0], c0);
            for i in 1..p {
                if zero(i) {
                    if rev { self.cx(prev(i), b[i]); }
                    self.ccx(prev(i), b[i], a[i]);
                } else if rev { self.uma_inv(prev(i), b[i], a[i]); }
                else { self.maj(prev(i), b[i], a[i]); }
            }
            if zero(p) {
                if rev { self.cx(prev(p), b[p]); }
                self.ccx(prev(p), b[p], top);
                if !rev { self.cx(prev(p), b[p]); }
            } else {
                self.final_maj(prev(p), b[p], a[p], top, true, rev);
            }
            for i in (1..p).rev() {
                if zero(i) {
                    self.ccx(prev(i), b[i], a[i]);
                    if !rev { self.cx(prev(i), b[i]); }
                } else if rev { self.maj_inv(prev(i), b[i], a[i]); }
                else { self.uma(prev(i), b[i], a[i]); }
            }
            self.ccx(a[0], b[0], c0);
        }
        if !rev { self.cx(a[0], b[0]); }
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
    // Y += (2*Vlo - Alo) << (m-1). Align a single borrowed word D
    // at the same absolute bit in both operations. Its value cancels
    // modulo 2^n even when either low operation carries or borrows.
    pub fn reload_y_pair(&mut self, y: &[u16], v: &[u16], a: &[u16], m: usize,
                         clean: &[u16], pad: &[u16], z: u16) {
        assert!(m > 0 && !v.is_empty() && v.len() == a.len() && !clean.is_empty());
        let w = y.len() - m;
        let l = v.len();
        assert!(w >= l && w >= 2);
        let c = clean.len().min(w + 1 - l);
        let d = w + 1 - l - c;
        // Drop one zero from the positive operand, whose shift is larger.
        let plus = [v, &clean[..c - 1], &pad[..d]].concat();
        let minus = [a, &clean[..c], &pad[..d]].concat();
        self.cuccaro_zero_slice_add(&plus, &y[m..], z, l, l + c - 1);
        self.cuccaro_zero_slice_sub(&minus, &y[m - 1..], z, l, l + c);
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

    // Every sixteenth step subtract h*(1 + 2^15). Add a borrowed
    // word D with digit 15 zero, then subtract D with digit 15 set
    // to h and incoming borrow h. The loose digits all cancel.
    pub fn hit_pair19(&mut self, b: &[u16], pad: &[u16], h: u16, z: u16) {
        assert!(b.len() == 19 && pad.len() >= 19);
        let mut a = pad[..19].to_vec();
        a[15] = z;
        for i in 0..18 { if i != 15 { self.cx(a[i], b[i]); } }
        for i in (1..19).rev() { if i != 16 { self.cx(a[i-1], a[i]); } }
        for i in 0..17 { self.ccx(b[i], a[i], a[i+1]); }
        self.ccx(b[17], a[17], b[18]);
        for i in (0..17).rev() {
            self.cx(a[i+1], b[i+1]);
            self.ccx(b[i], a[i], a[i+1]);
        }
        // The two top D18 XOR D17 toggles cancel, as do the two
        // D0 toggles on b[0]. Adjust the masks for the second word.
        for q in [a[15], a[16], b[15], a[0], b[0]] { self.cx(h, q); }
        for i in 0..17 {
            self.ccx(b[i], a[i], a[i+1]);
            self.cx(a[i+1], b[i+1]);
        }
        self.ccx(b[17], a[17], b[18]);
        for i in (0..17).rev() { self.ccx(b[i], a[i], a[i+1]); }
        for q in [a[0], b[15], a[16], a[15]] { self.cx(h, q); }
        for i in 1..19 { if i != 16 { self.cx(a[i-1], a[i]); } }
        for i in 0..18 { if i != 15 { self.cx(a[i], b[i]); } }
    }

    // Combine the hit AND and a high counter decrement. Encode all
    // interior digits as equality to bit zero. At a hit the low bit
    // must be one; on a borrow it must be zero. Both use the same
    // products of the equality digits.
    pub fn hit_dec(&mut self, top: &[u16], n: usize, hit: u16, z: u16,
                   clean: &[u16], sb: u16) {
        assert!(n >= 6 && n < top.len() && clean.len() >= 4);
        let (lo, t) = top.split_at(top.len() - n);
        let k = clean.len().min(n - 2).max(5);
        let p = |i: usize| if i == 1 { t[1] } else { clean[i - 2] };
        self.x(t[0]);
        self.fan(t[0], &t[1..n - 1]);
        self.x(t[0]);
        for i in 2..=k { self.ccx(p(i - 1), t[i], p(i)); }
        if k == n - 2 {
            let ctrl = [lo, &[t[0], p(k), t[n-1]]].concat();
            self.mcx_clean_hybrid(&ctrl, hit, z, &[], &clean[k - 1..], sb);
            self.x(t[0]);
            self.ccx(hit, t[0], z);
            self.ccx(z, p(k), t[k+1]);
        } else {
            // Under P_k the k equality digits and the earlier products
            // are all one. A second prefix may borrow these slots.
            let len = n - 2 - k;
            assert!(len <= 2*k - 1);
            let q = |i: usize| if i == 1 { t[k+1] }
                else if i <= k+1 { t[i-1] } else { p(i-k) };
            for i in 2..=len {
                self.x(q(i));
                self.ccx(q(i-1), t[k+i], q(i));
            }
            let ctrl = [lo, &[t[0], p(k), q(len), t[n-1]]].concat();
            self.mcx_clean_hybrid(&ctrl, hit, z, &[], &clean[k - 1..], sb);
            self.x(t[0]);
            // Only P_k AND z may consume the conditional prefix.
            // With four clean lanes use a conditional slot to control
            // the three-factor product into z itself.
            let short = clean.len() < k;
            let tmp = if short { z } else { clean[k-1] };
            if short {
                assert!(len < 2*k - 1);
                self.ccx(hit, t[0], p(k-1));
                self.ccx(p(k), p(k-1), z);
                self.cx(p(k), z);
                self.ccx(hit, t[0], p(k-1));
            } else {
                self.ccx(hit, t[0], z);
                self.ccx(p(k), z, tmp);
            }
            for i in (2..=len).rev() {
                self.ccx(tmp, q(i), t[k+i+1]);
                self.ccx(q(i-1), t[k+i], q(i));
                self.x(q(i));
            }
            self.ccx(tmp, q(1), t[k+2]);
            self.cx(tmp, t[k+1]);
            if short {
                self.ccx(hit, t[0], p(k-1));
                self.ccx(p(k), p(k-1), z);
                self.cx(p(k), z);
                self.ccx(hit, t[0], p(k-1));
                self.ccx(hit, t[0], z);
            } else { self.ccx(p(k), z, tmp); }
        }
        self.ccx(p(k-1), t[k], p(k));
        for i in (2..k).rev() {
            self.ccx(z, p(i), t[i + 1]);
            self.ccx(p(i - 1), t[i], p(i));
        }
        self.ccx(z, t[1], t[2]);
        self.cx(z, t[1]);
        self.ccx(hit, t[0], z);
        self.fan(t[0], &t[1..n - 1]);
        self.x(t[0]);
        self.cx(hit, t[0]);
    }

    // For a carry into bit two, the low pair repeats after eight steps.
    // H[j] is the position carry and D[j] the velocity carry.
    fn quad_pack2(&mut self, y: &[u16], v: &[u16], a: &[u16], work: &[u16], rev: bool) {
        self.quad_pack_shared(y, v, a, work, rev, None, false);
    }

    fn quad_pack_shared(&mut self, y: &[u16], v: &[u16], a: &[u16], work: &[u16], rev: bool, refresh: Option<u16>, repeat: bool) {
        let h = &work[work.len() - 10..];
        let (x, y, r, w, u, b) = (y[0], y[1], v[0], v[1], a[0], a[1]);
        // x,r,u are the low Y,V,A bits. y,w,b are the next bits.
        // P=r*u, E=x*r and T=x*u. Use the future D2 and H5 slots
        // for P and T. M_j is the bit-one velocity XOR the low Y carry.
        let (p, t, e) = (h[9], h[5], work[0]);
        self.cap_begin();
        self.ccx(u, r, p);
        self.ccx(x, u, t);
        self.ccx(x, r, e);
        self.cx(w, e); // M0
        self.cx(t, r);
        self.cx(e, r);
        self.cx(b, r); // M1 = M0 XOR b XOR r_original XOR T
        self.ccx(u, e, h[4]); // Z0
        // Keep R = P XOR A1 for the velocity changes and the
        // later four-step refresh in the fourth-digit path.
        if let Some(q) = refresh {
            self.cx(p, q);
            self.cx(b, q);
        }
        for j in 0..4 {
            let m = if j % 2 == 0 { e } else { r };
            self.cx(w, y);
            self.ccx(y, m, h[j]);
            self.cx(w, h[j]);
            self.cx(w, y);
            self.cx(m, y);
            if let Some(q) = refresh { self.cx(q, w); }
            else { self.cx(p, w); self.cx(b, w); }
            if j % 2 == 1 { self.cx(u, w); }
            // M2=M0 XOR u XOR P, M3=M1 XOR P. Undo on second use.
            self.cx(p, m);
            if j % 2 == 0 { self.cx(u, m); }
        }
        self.cx(u, y);
        self.cx(b, r);
        self.cx(e, r);
        self.cx(t, r);
        self.cx(w, e);
        self.ccx(x, r, e);
        let d0 = h[8];
        if refresh.is_none() { self.cx(b, p); }
        self.cx(b, w);
        self.ccx(refresh.unwrap_or(p), w, d0);
        self.cx(b, d0);
        self.cx(b, w);
        if refresh.is_none() { self.cx(b, p); }
        if repeat {
            // Release the temporary holding R before exposing the pack.
            self.cx(b, work[1]);
            self.cx(p, work[1]);
        }
        // W2 changes by u in four steps. Feed u into all four
        // differences through the existing fan-out.
        if refresh.is_some() { self.cx(u, h[4]); }
        if repeat {
            self.cx(u, v[2]);
        }
        self.cx(h[4], h[6]);
        self.cx(p, h[6]);
        self.cx(u, h[6]);
        self.cx(p, h[7]);
        self.ccx(u, b, p); // D0 XOR D2
        self.cx(h[4], t);
        self.cx(p, t); // Z1 = Z0 XOR T XOR (D0 XOR D2)
        self.cx(t, h[7]);
        if refresh.is_none() {
            for i in 0..4 { self.cx(h[i], h[i + 4]); }
        } else if repeat {
            // Use H0..H3 and the two even differences before fan-out.
            for j in [0,1,2,3,4,6] { self.cx(h[j], r); }
            self.cx(b, r);
            self.cx(b, y);
            self.ccx(u, y, r);
        }
        self.ccx(u, w, b);
        self.cx(p, u);
        self.cx(d0, b);
        self.cx(b, u);
        self.cx(d0, p);
        let pack = self.cap_end();
        self.play(&pack, rev);
    }

    // Finish a decrement with one fewer clean lane. With q set,
    // ctl is known one, so use it for a complemented product.
    pub fn quad_dec2(&mut self, ctl: u16, c: &[u16], work: &[u16], z: u16) {
        let k = c.len() - 3;
        assert!(k >= 1 && work.len() >= k - 1);
        let prev = |i: usize| if i == 0 { ctl } else if i == k { z } else { work[i - 1] };
        self.cx(ctl, c[0]);
        for i in 0..k {
            self.ccx(prev(i), c[i], prev(i + 1));
            self.cx(prev(i + 1), c[i + 1]);
        }
        self.ccx(z, c[k], c[k + 1]);
        self.ccx(c[k], c[k + 1], ctl);
        self.ccx(z, ctl, c[k + 2]);
        self.cx(z, c[k + 2]);
        self.ccx(c[k], c[k + 1], ctl);
        for i in (0..k).rev() { self.ccx(prev(i), c[i], prev(i + 1)); }
    }

    // Carry the velocity in a basis with its last digit XORed with the
    // penultimate digit. On odd steps also omit the constant A sign bit.
    // In Y += V the terminal source XOR is then already available.
    // In V += A the two copies of A[n-2] cancel in the masked sum.
    fn scan_add_top(&mut self, a: &[u16], b: &[u16], c: u16,
                    zero: bool, update_velocity: bool) {
        let n = a.len();
        assert!(b.len() == n && n >= 2 && (!zero || n >= 3));
        let p = n - 2;
        let prev = |i: usize| if i == 0 || zero && i == 1 { c } else { a[i - 1] };
        let start = zero as usize;
        if zero { self.ccx(a[0], b[0], c); }
        for i in start..p { self.maj(prev(i), b[i], a[i]); }
        let (x, y, u, t) = (prev(p), b[p], a[p], b[p + 1]);
        self.cx(u, y);
        self.cx(u, x);
        self.ccx(x, y, t);
        self.cx(u, x);
        self.cx(x, y);
        self.cx(if update_velocity { x } else { a[p + 1] }, t);
        for i in (start..p).rev() { self.uma(prev(i), b[i], a[i]); }
        if zero {
            self.ccx(a[0], b[0], c);
            self.cx(a[0], b[0]);
        }
    }

    pub fn scan_pair_top(&mut self, y: &[u16], v: &[u16], a: &[u16],
                         cy: u16, cv: u16, zero: bool, j: usize, steps: usize) {
        self.scan_pair_phase(y, v, a, cy, cv, zero, j, steps, 0, None);
    }

    // B can defer V until after the next hit. Between the two
    // position updates the hit and decrements touch Y but not V or A.
    // No carry wire needed. Store adjacent source differences and
    // accumulate the terminal product directly into the destination.
    fn scan_free_add(&mut self,a:&[u16],b:&[u16]) {
        let n=a.len();
        assert!(n>=2 && n==b.len());
        for i in 0..n {self.cx(a[i],b[i]);}
        for i in (1..n-1).rev(){self.cx(a[i-1],a[i]);}
        for i in 1..n-1 {self.ccx(a[i-1],b[i-1],a[i]);}
        self.ccx(a[n-2],b[n-2],b[n-1]);
        self.cx(a[n-2],b[n-2]);
        for i in (1..n-1).rev(){
            self.ccx(a[i-1],b[i-1],a[i]);
            self.cx(a[i-1],b[i-1]);
        }
        for i in 1..n-1{self.cx(a[i-1],a[i]);}
        self.cx(a[n-2],b[n-1]); for i in 0..n-1{self.cx(a[i],b[i]);}
    }

    // Low L ends m places above the head of H = 2^m U + T.
    // Add L with high extension 2U+1-sign, then subtract U:!T
    // with borrow one. This cancels the extension without a dirty pad.
    pub fn scan_split_end(&mut self,dst:&[u16],low:&[u16],high:&[u16],m:usize,z:u16,signed:bool) {
        let n=high.len();
        assert!(m>0 && m<n && low.len()+n==dst.len()+m);
        let mut plus=low.to_vec();
        plus.push(z);
        plus.extend_from_slice(&high[m..n-1]);
        self.x(z);
        if signed {self.cx(low[low.len()-1],z);}
        self.scan_free_add(&plus,dst);
        if signed {self.cx(low[low.len()-1],z);}
        self.xs(&high[..m]);
        self.sub(high,&dst[dst.len()-n..],z,-1,-1);
        self.xs(&high[..m]);
        self.x(z);
    }
    pub fn scan_b_finish(&mut self,y:&[u16],v:&[u16],a:&[u16],z:u16,j:usize,steps:usize){
        self.scan_pair_phase(y,v,a,z,z,true,j,steps,if j+1==steps{5}else{0},None);
    }



    // Recover the unmasked upper operands just before the last step.
    // At odd j, acc slots carry A xor V and vel slots carry V.
    // Decode them in two CX and repay the static label permutations.
    fn scan_tail_decode(&mut self, v:&[u16], a:&[u16], vel:&[u16], acc:&[u16], m:usize) {
        let n=v.len();
        let mut loc=Vec::new();
        for i in 0..m {
            self.cx(acc[i],vel[i]);
            self.cx(vel[i],acc[i]);
            loc.push(acc[i]);
        }
        loc.extend_from_slice(&vel[..m]);
        let want=[&v[..m],&a[..m]].concat();
        for i in 0..loc.len() {
            if loc[i]==want[i] {continue;}
            let j=loc.iter().position(|&x|x==want[i]).unwrap();
            let (x,y)=(loc[i],loc[j]);
            self.cx(x,y);self.cx(y,x);self.cx(x,y);
            loc.swap(i,j);
        }
        self.cx(v[n-2],v[n-1]);
        self.cx(a[n-1],v[n-1]);
    }

    // Add a low operand at shift m together with a high operand at
    // offset l. Optionally subtract a low operand at shift m-1.
    // In the overlap b+x-c = 2 maj(b,x,!c) - (b xor x xor c).
    // Above it both adders read the same high source one place apart.
    pub fn scan_overlap(&mut self, dst:&[u16], low:&[u16], high:&[u16],
                        minus:&[u16], m:usize, spare:&[u16], z:u16) {
        let l=low.len();
        assert!(l>=m && m>0 && l+high.len()==dst.len() && high.len()>m);
        assert!(minus.is_empty() || minus.len()==l);
        let mut plus=low[..l-m].to_vec();
        plus.push(spare[m]);
        let mut neg=if minus.is_empty(){vec![]}else{minus[..l-m+1].to_vec()};
        self.cap_begin();
        for i in 0..m {
            let (x,b,q)=(low[l-m+i],high[i],spare[i]);
            if i+1<m && !minus.is_empty() {
                let c=minus[l-m+1+i];
                self.cx(c,x);self.cx(c,b);
                self.x(x);self.x(b);
                self.ccx(x,b,q);
                self.x(x);self.x(b);
                self.cx(c,q);self.x(q);
                self.cx(c,x);
                self.cx(x,b);
            } else {
                self.ccx(x,b,q);
                self.cx(x,b);
                self.cx(b,q);
            }
            plus.push(q);
            neg.push(b);
        }
        let pack=self.cap_end();
        self.play(&pack,false);
        plus.extend_from_slice(&high[m..high.len()-1]);
        neg.extend_from_slice(&high[m..]);
        if l==m {self.add_z0(&plus[1..],&dst[m+1..],z);} else {self.add_z0(&plus,&dst[m..],z);}
        self.sub_z0(&neg,&dst[dst.len()-neg.len()..],z);
        self.play(&pack,true);
    }
    pub fn scan_joint_end(&mut self,y:&[u16],v:&[u16],al:&[u16],ah:&[u16],
                          m:usize,r:usize,spare:&[u16],z:u16) {
        let l=al.len();
        let (vl,vh)=v.split_at(l);
        // Only the r packed digits advanced on the final step.
        self.sub_z0(&ah[..r],&vh[..r],z);
        self.sub_z0(&vh[..r],&y[l..l+r],z);
        self.scan_overlap(y,vl,vh,al,m,spare,z);
        self.scan_split_end(&v[m..],al,ah,m,z,false);
    }

    pub fn scan_pair_b(&mut self, y: &[u16], v: &[u16], a: &[u16], z: u16,
                       j: usize, steps: usize) {
        if v.len() < 35 || steps % 32 != 0 {
            self.scan_pair_top(y, v, a, z, z, true, j, steps);
        } else if j % 2 == 0 {
            self.scan_pair_phase(y, v, a, z, z, true, j, steps, 1, None);
        } else {
            self.scan_pair_phase(y, v, a, z, z, true, j-1, steps, 2, None);
            self.scan_pair_phase(y, v, a, z, z, true, j, steps, 3, None);
        }
    }

    fn scan_pair_phase(&mut self, y: &[u16], v: &[u16], a: &[u16],
                         cy: u16, cv: u16, zero: bool, j: usize, steps: usize, phase: usize, bridge: Option<(u16,u16)>) {
        let n = v.len();
        if n < 3 || steps % 2 != 0 {
            if zero {
                self.add_z0(v, y, cy);
                self.add_z0(a, v, cv);
            } else {
                self.add(v, y, cy, -1, -1);
                self.add(a, v, cv, -1, -1);
            }
            return;
        }
        if j == 0 && phase != 2 { self.cx(v[n - 2], v[n - 1]); }
        // A segment of m bits returns to its original slots in 2*m
        // steps. Use only segments that divide this block's half-length.
        if n >= 35 && steps % 32 == 0 {
            let mut vel = v.to_vec();
            let mut acc = a.to_vec();
            let mut segs = Vec::new();
            let mut m = 0;
            // For these widths a short tail costs fewer gates with
            // one permutation at exit than with three boundaries per step.
            let tail = match (n, steps) {
                (40, 64) => 7,
                (38, 32) => 5,
                _ => 0,
            };
            for len in [32, 16, 8, 7, 5, 4, 2] {
                if len % 2 == 1 {
                    if len != tail { continue; }
                } else if steps % (2 * len) != 0 { continue; }
                while m + len <= n - 1 {
                    segs.push((m, m + len));
                    for i in 0..len {
                        let k = (i + len - (j / 2) % len) % len;
                        vel[m + i] = if j % 2 == 0 { v[m + k] } else { a[m + k] };
                        acc[m + i] = if j % 2 == 0 { a[m + k] } else { v[m + (k + len - 1) % len] };
                    }
                    m += len;
                }
            }
            if j == 0 && phase != 2 {
                for i in 0..m { self.cx(v[i], a[i]); }
            }
            if phase == 5 {
                assert!(j+1==steps && j%2==1);
                self.scan_tail_decode(v,a,&vel,&acc,m);
                return;
            }
            if phase == 3 {
                // On entry (z,r,w,t) = (x, x*A0, x XOR A0, Y0).
                // Convert the old velocity carry to the position carry.
                let (z,r,w,t) = (cv,acc[0],vel[0],y[0]);
                self.cx(r,z);
                self.cx(z,r);
                self.cx(z,t);
                self.ccx(w,t,z);
                self.scan_add_top(&vel[1..], &y[1..], z, false, false);
                self.cx(a[n-1], y[n-1]);
                self.ccx(w,t,z);
                self.cx(z,w);
                self.cx(w,t);
                self.cx(w,z);
                // Now (z,r,w,t) = (x XOR A0, x, (x XOR A0)*A0, new Y0).
            } else if let Some((delta,tmp)) = bridge {
                // cv=x^c, acc[0]=K, vel[0]=x^a, tmp=c. Convert K
                // into the second carry L using the cached c^c_next.
                let (r,t) = (acc[0],vel[0]);
                self.ccx(cv, delta, r);
                self.cx(r, cv);
                self.cx(t, tmp);
                self.cx(cv, t);
                self.cx(cv, r);
                self.cx(t, cv);
                // cv=x^a, r=x^c, t=L. tmp holds x^a^c for Y.
                vel[0] = tmp;
                self.scan_add_top(&vel, y, cy, false, false);
                self.cx(a[n-1], y[n-1]);
                vel[0] = t;
            } else if phase != 2 {
                self.scan_add_top(&vel, y, cy, zero, false);
                if j % 2 != 0 { self.cx(a[n - 1], y[n - 1]); }
                if phase == 1 { return; }
            }
            let prev = |i: usize| if i == 0 { cv } else { vel[i - 1] };
            for i in (phase == 3 || bridge.is_some()) as usize..m {
                self.cx(vel[i], prev(i));
                // At the penultimate digit write the product directly
                // to the encoded top. The remaining XOR is the new V_i.
                if i == n - 2 { self.ccx(prev(i), acc[i], vel[n-1]); }
                else { self.ccx(prev(i), acc[i], vel[i]); }
            }
            if m < n - 1 {
                self.scan_add_top(&acc[m..], &vel[m..], vel[m - 1], false, true);
            }
            for &(lo, end) in segs.iter().rev() {
                let cur = vel[end - 1];
                for i in (lo + 1..end).rev() {
                    if i != n - 2 { self.ccx(prev(i), acc[i], cur); }
                    self.cx(prev(i), cur);
                    self.cx(cur, acc[i]);
                }
                // The next lower segment needs its carry back in place.
                if phase == 2 && lo == 0 { continue; }
                if lo == 0 {
                    if let Some((delta,tmp)) = bridge {
                        self.cx(delta, cv);
                        self.ccx(cv, acc[0], cur);
                        self.cx(tmp, cv);
                        self.cx(cv, acc[0]);
                        self.cx(cur, tmp);
                        self.cx(cv, cur);
                        continue;
                    }
                }
                let x = prev(lo);
                self.ccx(x, acc[lo], cur);
                self.cx(cur, x);
                if lo != 0 || !zero {
                    self.cx(x, cur);
                    self.cx(x, acc[lo]);
                }
            }
            if m == n - 1 { self.cx(acc[n-2], vel[n-1]); }
            if j + 1 == steps {
                for i in 0..m { self.cx(v[i], a[i]); }
                if tail != 0 {
                    // Logical digit i is now in physical slot i-steps/2 mod tail.
                    for word in [v, a] {
                        let mut at = 0;
                        for _ in 1..tail {
                            let to = (at + steps/2) % tail;
                            let (x,y) = (word[32], word[32+to]);
                            self.cx(x,y);
                            self.cx(y,x);
                            self.cx(x,y);
                            at = to;
                        }
                    }
                }
            }
        } else {
            self.scan_add_top(v, y, cy, zero, false);
            if j % 2 != 0 { self.cx(a[n - 1], y[n - 1]); }
            self.scan_add_top(a, v, cv, zero, true);
        }
        if j + 1 == steps { self.cx(v[n - 2], v[n - 1]); }
    }

    // Cache velocity carries out of bit two. Four steps change bit
    // two by A0. S_j is the XOR change in that bit on step j.
    fn vel_pack3(&mut self, w: u16, b: u16, s: &[u16; 4], tmp: &[u16],
                 u: u16, rev: bool) {
        self.cap_begin();
        self.cx(b, w);
        for i in 0..4 {
            self.cx(b, s[i]);
            self.cx(s[i], u);
            self.ccx(s[i], w, tmp[i]);
            self.cx(b, tmp[i]);
            self.cx(s[i], w);
        }
        self.cx(b, w);
        self.cx(u, w);
        self.ccx(s[0], u, tmp[4]);
        self.ccx(s[1], u, tmp[5]);
        for &x in s { self.cx(x, u); }
        let pack = self.cap_end();
        self.play(&pack, rev);
    }

    pub fn vel_step3(&mut self, y: &[u16], v: &[u16], a: &[u16],
                     work: &[u16], j: usize, steps: usize) {
        let k = work.len();
        let h = &work[k-10..];
        let d = &work[k-16..k-10];
        let s = [h[8], a[1], h[9], a[0]];
        if j == 0 {
            self.quad_pack2(y, v, a, work, false);
            self.vel_pack3(v[2], a[2], &s, d, work[0], false);
        }
        self.maj(h[j%8], y[2], v[2]);
        self.scan_pair_top(&y[3..], &v[3..], &a[3..], v[2], d[j%4], false, j, steps);
        self.uma(h[j%8], y[2], v[2]);
        self.cx(s[j%4], v[2]);
        if j % 4 == 3 {
            for i in 0..2 {
                self.cx(d[i+4], d[i]);
                self.cx(d[i+4], d[i+2]);
                self.cx(s[i], d[i+2]);
                self.cx(s[i+2], d[i+2]);
            }
        }
        if j + 1 == steps {
            self.vel_pack3(v[2], a[2], &s, d, work[0], true);
            self.quad_pack2(y, v, a, work, true);
        }
    }

    // The two low carries H and C from quad_pack2 also determine
    // the bit-two velocity W. Cache H XOR W and S = b XOR C.
    fn mask_v3(&mut self, y: u16, w: u16, b: u16, c: &[u16; 4], h: &[u16], repeat: bool, rev: bool) {
        self.cap_begin();
        for &q in c { self.cx(b, q); }
        if repeat {
            // Walk backward from W4 to W0 and complete both phases.
            for i in (0..4).rev() {
                self.cx(c[i], w);
                self.cx(w, h[i]);
                self.cx(h[i], h[i+4]);
            }
        } else {
            for i in 0..8 {
                self.cx(w, h[i]);
                self.cx(c[i%4], w);
            }
        }
        self.cx(w, y);
        let pack = self.cap_end();
        self.play(&pack, rev);
    }

    pub fn rolling_v3(&mut self, y: &[u16], v: &[u16], a: &[u16],
                      work: &[u16], j: usize, steps: usize, joint: bool, z: u16) {
        let k = work.len();
        let h = &work[k-10..];
        let d = work[k-11];
        let repeat = steps == 64 || steps == 32 && v.len() >= 38;
        let fuse = repeat && v.len() >= 38;
        let (w,b) = (v[2],a[2]);
        let s = [h[8], a[1], h[9], a[0]];
        if j == 0 {
            self.quad_pack_shared(y, v, a, work, false, repeat.then_some(work[1]), repeat);
            self.mask_v3(y[2], w, b, &s, h, repeat, false);
            self.cx(b, d);
            self.cx(w, b); // Keep W XOR A2 alongside W.
            self.ccx(b, s[0], d);
        }
        if joint {
            // The sequence of incoming velocity carries repeats every eight.
            // Save three even differences. XOR of the four is A0.
            let small=steps==64;
            let slots=[v[0],work[0],work[1]];
            let table=|vm:&mut Self| {
                for i in 0..5 {
                    vm.cx(s[i%4],b);
                    let r=s[i%4];
                    let t=s[(i+1)%4];
                    if !small || i%2==0 {
                        let q=if small {slots[i/2]} else {work[i]};
                        vm.cx(r,q);
                        vm.cx(t,r);
                        vm.ccx(b,r,q);
                        vm.cx(t,r);
                    }
                }
                for i in 0..5 {vm.cx(s[i%4],b);}
            };
            if j==0 {table(self);}
            let phase=j%8;
            // D(i+4) XOR D(i) = A0 AND (S(i) XOR S(i+1)).
            // Opposite S differences vanish on even A. Retain only
            // D0..D4, reconstruct the other three into their partners.
            let delta=if small {slots[(phase/2)%3]}else{work[phase%4]};
            let high=|vm:&mut Self,q:u16,offset:usize|{
                vm.cx(work[0],q);vm.cx(work[4],q);
                for i in 0..4{
                    if offset==2 || i%2==offset/2 {vm.cx(s[i],q);}
                }
            };
            let flip=|vm:&mut Self| {
                if small && phase/2==3 {
                    for q in [slots[1],slots[2],s[0],s[1],s[2],s[3]] {vm.cx(q,delta);}
                } else if !small && phase>=5 {
                    high(vm,delta,phase-4);
                }
            };
            let cur=s[j%4];
            let parity=|vm:&mut Self,last:usize|{
                for &q in h[..last].iter().chain(s.iter()){vm.cx(q,h[last]);}
            };
            if j==0{parity(self,7);}
            let head=if phase==7{parity(self,6);h[6]}else{h[phase]};
            let memo=match phase{0=>Some(h[7]),4 if !small=>Some(v[0]),1 if !small=>Some(work[7]),5 if !small=>Some(work[5]),2 if !small=>Some(work[6]),_=>None};
            if let Some(q)=memo{
                if j<8{self.ccx(head,y[2],q);}
                self.cx(q,w);
            }else{self.ccx(head,y[2],w);}
            if j+2>=steps {
                self.scan_pair_phase(&y[3..],&v[3..],&a[3..],w,d,false,j,steps,if j+1==steps{5}else{0},None);
            } else if j%2==0 {
                self.scan_pair_phase(&y[3..],&v[3..],&a[3..],w,d,false,j,steps,1,None);
            } else {
                if !small && phase==7{high(self,work[2],2);}else if small{flip(self);}
                self.cx(d,z);
                self.scan_pair_phase(&y[3..],&v[3..],&a[3..],w,d,false,j-1,steps,2,None);
                self.scan_pair_phase(&y[3..],&v[3..],&a[3..],w,d,false,j,steps,4,Some((if small{delta}else if phase==7{work[2]}else{work[phase-1]},z)));
                if !small && phase==7{high(self,work[2],2);}else if small{flip(self);}
            }
            if let Some(q)=memo{
                self.cx(q,w);
                if j+8>=steps{self.ccx(head,y[2],q);}
            }else{self.ccx(head,y[2],w);}
            if phase==7{
                parity(self,6);
                if j+1<steps{
                    for i in 1..4{self.cx(s[i],s[0]);}
                    if !small{self.cx(h[7],v[0]);}
                    self.ccx(s[0],h[0],h[7]);
                    if !small{
                        for q in [h[7],h[0],h[4]]{self.cx(q,v[0]);}
                        self.cx(work[7],work[5]);
                        self.ccx(s[0],h[1],work[7]);
                        for q in [work[7],h[1],h[5]]{self.cx(q,work[5]);}
                        self.ccx(s[0],h[2],work[6]);
                    }
                    for i in 1..4{self.cx(s[i],s[0]);}
                }else{parity(self,7);}
            }
            if phase==7 && j+1<steps{
                for q in h[..7].iter().chain(s.iter()){self.cx(*q,y[2]);}
            }else{self.cx(h[phase],y[2]);}self.cx(cur,y[2]);
            if j+1==steps {
                self.ccx(b,cur,d);
                self.cx(w,b);self.cx(b,d);self.cx(cur,w);
                self.mask_v3(y[2],w,b,&s,h,repeat,true);
                self.quad_pack_shared(y,v,a,work,true,Some(work[1]),repeat);
            } else {
                if j+2==steps {
                    self.cx(s[2],b);self.cx(s[3],b);
                    table(self);
                    self.cx(s[2],b);self.cx(s[3],b);
                }
                self.cx(cur,w);self.cx(cur,b);
                if j%2==1 || j+2==steps {
                    if small || j+2==steps {
                        let next=s[(j+1)%4];
                        self.cx(cur,d);
                        self.cx(next,cur);self.ccx(b,cur,d);self.cx(next,cur);
                    } else {
                        flip(self);self.cx(delta,d);flip(self);
                    }
                }
            }
            return;
        }

        let cur = s[j%4];
        self.ccx(h[j%8], y[2], w);
        if fuse && j % 8 == 0 {
            self.scan_pair_phase(&y[3..], &v[3..], &a[3..], w, d, false, j, steps, 1, None);
        } else if fuse && j % 8 == 1 {
            self.cx(d, work[0]);
            self.scan_pair_phase(&y[3..], &v[3..], &a[3..], w, d, false, j-1, steps, 2, None);
            self.scan_pair_phase(&y[3..], &v[3..], &a[3..], w, d, false, j, steps, 4, Some((v[0], work[0])));
            if j + 7 == steps {
                self.cx(s[1], s[0]);
                self.ccx(b, s[0], v[0]);
                self.cx(s[1], s[0]);
                self.cx(s[0], v[0]);
            }
        } else {
            if joint && j+1==steps {
                self.scan_pair_phase(&y[3..], &v[3..], &a[3..], w, d, false, j, steps, 5, None);
            } else {
                self.scan_pair_top(&y[3..], &v[3..], &a[3..], w, d, false, j, steps);
            }
        }
        self.ccx(h[j%8], y[2], w);
        self.cx(h[j%8], y[2]);
        self.cx(cur, y[2]);
        if j + 1 == steps {
            self.ccx(b, cur, d);
            self.cx(w, b);
            self.cx(b, d);
            self.cx(cur, w);
            self.mask_v3(y[2], w, b, &s, h, repeat, true);
            self.quad_pack_shared(y, v, a, work, true, repeat.then_some(work[1]), repeat);
        } else {
            let next = s[(j+1)%4];
            self.cx(cur, w);
            self.cx(cur, b);
            if repeat && j % 8 == 0 {
                // The whole change in d repeats every eight steps.
                // Form it on the first visit and erase it on the last.
                if j == 0 {
                    self.cx(cur, v[0]);
                    self.cx(next, cur);
                    self.ccx(b, cur, v[0]);
                    self.cx(next, cur);
                }
                if !fuse { self.cx(v[0], d); }
                if !fuse && j + 8 == steps {
                    self.cx(next, cur);
                    self.ccx(b, cur, v[0]);
                    self.cx(next, cur);
                    self.cx(cur, v[0]);
                }
            } else {
                self.cx(cur, d);
                self.cx(next, cur);
                self.ccx(b, cur, d);
                self.cx(next, cur);
            }
        }
    }

    // Reconstruct A2 from the four velocity changes and the two
    // refresh products. Borrow its slot until the inverse pack.
    fn fourth_pack(&mut self, y: &[u16], v: &[u16], a: &[u16], s: &[u16;4],
                   h: &[u16], d: &[u16], u: u16, keep: u16, lend: bool, rev: bool) {
        self.cap_begin();
        let (w,b) = (v[2],a[2]);
        // Walk a plain copy and its masked counterpart together.
        // Save W0 to recover u from W4 XOR W0.
        self.cx(w, keep);
        self.cx(w, u);
        self.cx(b, w);
        self.cx(b, a[3]);
        for i in 0..4 {
            self.cx(u, h[i]);
            self.cx(h[i], h[i+4]);
            self.cx(b, s[i]);
            self.cx(s[i], u);
            self.ccx(s[i], w, d[i]);
            self.cx(a[3], d[i]);
            self.cx(s[i], w);
        }
        self.cx(b, a[3]);
        self.cx(b, w);
        self.cx(keep, u);
        self.cx(u, w);
        self.cx(w, keep);
        self.ccx(s[0], u, d[4]);
        // R XOR S1 XOR S2 = u*(S0 XOR S1).
        self.cx(s[1], d[5]);
        self.cx(s[2], d[5]);
        self.cx(v[2], y[2]);
        self.cx(s[2], a[2]);
        self.cx(d[5], a[2]);
        self.cx(d[5], u);
        self.ccx(v[0], u, a[2]);
        self.cx(s[1], s[0]);
        self.ccx(v[1], s[0], a[2]);
        self.cx(s[1], s[0]);
        self.cx(d[5], u);
        if lend {
            // V0 = M1 XOR M3 XOR M4 XOR M6 XOR R XOR u*Y1.
            // Here d5 still holds R XOR S1 XOR S2.
            for i in [1,3,4,6] { self.cx(h[i], v[0]); }
            for t in [s[1],s[2],d[5]] { self.cx(t, v[0]); }
            self.ccx(y[1], u, v[0]);
        }
        self.cx(d[4], d[5]);
        for &q in s { self.cx(q, u); }
        let pack = self.cap_end();
        self.play(&pack, rev);
    }

    pub fn rolling_v4(&mut self, y: &[u16], v: &[u16], a: &[u16],
                      work: &[u16], j: usize, steps: usize, joint: bool) {
        let k = work.len();
        let burst = !joint && v.len() >= 39 && ((steps == 32 && k >= 24) || (steps == 64 && k == 20));
        // Return V0 to the B-prime counter before each 32nd hit.
        let last = 24;
        let phase = j;
        let h = &work[k-10..];
        let d = &work[k-16..k-10];
        let s = [h[8], a[1], h[9], a[0]];
        let (w,b,q) = (v[3],a[3],a[2]);
        if j == 0 {
            self.quad_pack_shared(y, v, a, work, false, Some(d[5]), false);
            self.fourth_pack(y, v, a, &s, h, d, work[0], work[1], k == 20 || burst || joint, false);
            self.cx(w, y[3]);
            self.cx(w, v[2]); // Preserve V2 XOR V3 between steps.
            self.cx(b, q);
            self.cx(w, b);
            self.ccx(b, d[0], q);
        }
        let cur = d[j%4];
        // Eight position changes and four velocity changes both
        // XOR to A0. Hold the last position product in the freed
        // lane and synthesize H7 in H6 only while reading it.
        let parity=|vm:&mut Self,last:usize|{
            for &q in h[..last].iter().chain(s.iter()){vm.cx(q,h[last]);}
        };
        if joint && j==0 {parity(self,7);}
        let limit=if k==20 {6}else{8};
        let slot=|i:usize| if i+1==limit {h[7]}else if i==0 {v[0]}else{work[k-16-i]};
        let period=|i:usize| if k==20 || i<4 || i==7 {32}else{16};
        let head=if joint && j%8==7 {parity(self,6);h[6]}else{h[j%8]};
        let index=(j%4)*2+(j%8)/4;
        let held=joint && index<limit;
        let span=period(index);
        let time=j%span;
        if held {
            if time<8 {self.ccx(head,y[2],slot(index));}
            self.cx(slot(index),v[2]);
        } else {self.ccx(head,y[2],v[2]);}

        // v[2] now holds the position carry XOR V3. Its product
        // with Y3 XOR V3 generates the next position carry.
        self.ccx(v[2], y[3], w);
        if burst && phase <= last && phase % 8 == 0 {
            self.scan_pair_phase(&y[4..], &v[4..], &a[4..], w, q, false, j, steps, 1, None);
        } else if burst && phase <= last + 1 && phase % 8 == 1 {
            self.cx(q, work[0]);
            self.scan_pair_phase(&y[4..], &v[4..], &a[4..], w, q, false, j-1, steps, 2, None);
            self.scan_pair_phase(&y[4..], &v[4..], &a[4..], w, q, false, j, steps, 4, Some((v[0], work[0])));
            if phase == last + 1 {
                self.cx(d[1], d[0]);
                self.ccx(b, d[0], v[0]);
                self.cx(d[1], d[0]);
                self.cx(d[0], v[0]);
            }
        } else {
            if joint && j+1==steps {
                self.scan_pair_phase(&y[4..], &v[4..], &a[4..], w, q, false, j, steps, 5, None);
            } else {
                self.scan_pair_top(&y[4..], &v[4..], &a[4..], w, q, false, j, steps);
            }
        }
        self.ccx(v[2], y[3], w);
        self.cx(v[2], y[3]);
        self.cx(cur, y[3]);
        if held {
            self.cx(slot(index),v[2]);
            if time+8>=span {
                self.ccx(head,y[2],slot(index));
            }
        } else { self.ccx(head,y[2],v[2]); }
        if joint && j%8==7 {
            parity(self,6);
            // B changes by A0 every eight steps. The h entries
            // four apart agree when A0 is zero, so one product
            // suffices to update both cached terms in a pair.
            for i in 1..4 {self.cx(s[i],s[0]);}
            for i in 0..4 {
                if i==3{
                    for q in &h[..6]{self.cx(*q,head);}
                    self.cx(s[0],head);
                }
                let a=2*i;
                let active=|idx:usize| idx<limit && j%period(idx)+1<period(idx);
                if !active(a) {
                    if active(a+1){self.ccx(s[0],head,slot(a+1));}
                    continue;
                }
                let left=slot(a);
                if active(a+1) {self.cx(left,slot(a+1));}
                self.ccx(s[0],h[i],left);
                if active(a+1) {
                    let right=slot(a+1);
                    self.cx(left,right);
                    self.cx(h[i],right);
                    self.cx(if i==3{head}else{h[i+4]},right);
                }
            }
            for i in 1..4 {self.cx(s[i],s[0]);}
        }
        self.cx(head, y[2]);
        if joint && j%8==7 {parity(self,6);}
        if joint && j+1==steps {parity(self,7);}
        self.cx(s[j%4], y[2]);
        self.cx(s[j%4], v[2]);
        self.cx(cur, v[2]);
        // Refresh d0 before using the next step's seed at a wrap.
        if j % 4 == 3 { self.cx(d[4], d[0]); }
        if j + 1 == steps {
            self.ccx(b, cur, q);
            self.cx(w, b);
            self.cx(b, q);
            self.cx(cur, w);
            self.cx(w, v[2]);
            self.cx(w, y[3]);
        } else {
            self.cx(cur, w);
            self.cx(cur, b);
            if burst && phase <= last && phase % 8 == 0 {
                // After eight steps the mask b has changed by A0.
                // The two seed controls have returned to their initial values.
                if phase == 0 {
                    self.cx(cur, v[0]);
                    self.cx(d[1], cur);
                    self.ccx(b, cur, v[0]);
                    self.cx(d[1], cur);
                } else {
                    for i in 1..4 { self.cx(s[i], s[0]); }
                    self.cx(d[1], cur);
                    self.ccx(s[0], cur, v[0]);
                    self.cx(d[1], cur);
                    for i in 1..4 { self.cx(s[i], s[0]); }
                }
            } else {
                self.cx(cur, q);
                let next = d[(j+1)%4];
                self.cx(next, cur);
                self.ccx(b, cur, q);
                self.cx(next, cur);
            }
        }
        if j % 4 == 3 {
            for i in 0..2 {
                if i == 1 { self.cx(d[5], d[1]); }
                self.cx(d[i+4], d[i+2]);
                self.cx(s[i], d[i+2]);
                self.cx(s[i+2], d[i+2]);
            }
        }
        if j + 1 == steps {
            self.fourth_pack(y, v, a, &s, h, d, work[0], work[1], k == 20 || burst || joint, true);
            self.quad_pack_shared(y, v, a, work, true, Some(d[5]), false);
        }
    }

    pub fn quad_step2(&mut self, y: &[u16], v: &[u16], a: &[u16],
                      work: &[u16], j: usize, steps: usize) {
        assert!(steps % 8 == 0 && j < steps && work.len() >= 13);
        if j == 0 { self.quad_pack2(y, v, a, work, false); }
        let h = &work[work.len() - 10..];
        let d = [h[8], a[1], h[9], a[0]];
        self.scan_pair_top(&y[2..], &v[2..], &a[2..], h[j % 8], d[j % 4], false, j, steps);
        if j + 1 == steps { self.quad_pack2(y, v, a, work, true); }
    }

    // Block-local low bits of Y += V, V += A.  Two scratch lanes
    // plus the low A and V slots hold both even and odd carry pairs.
    // P = A*V, Q = A^P, E = Y*V, O = (Y^V)*(V^A) = E^V^A*Y^P.
    fn quad_seed(&mut self, y: u16, v: u16, a: u16, p: u16, e: u16, rev: bool) {
        if rev {
            self.cx(p, a);
            self.ccx(a, y, v);
            self.cx(p, v);
            self.cx(e, v);
            self.ccx(y, v, e);
            self.ccx(a, v, p);
        } else {
            self.ccx(a, v, p);
            self.ccx(y, v, e);
            self.cx(e, v);
            self.cx(p, v);
            self.ccx(a, y, v);
            self.cx(p, a);
        }
    }

    // Every two steps V0 repeats and Y0 flips by A0. Thus the
    // next same-parity Y carry differs by the current V carry.
    pub fn quad_step(&mut self, y: &[u16], v: &[u16], a: &[u16],
                     scratch: &[u16], j: usize, steps: usize) {
        debug_assert!(steps % 4 == 0 && j < steps && scratch.len() >= 2);
        let p = scratch[scratch.len() - 2];
        let e = scratch[scratch.len() - 1];
        if j == 0 { self.quad_seed(y[0], v[0], a[0], p, e, false); }
        let (cy, cv) = if j & 1 == 0 { (e, p) } else { (v[0], a[0]) };
        self.add(&v[1..], &y[1..], cy, -1, -1);
        self.add(&a[1..], &v[1..], cv, -1, -1);
        self.cx(cv, cy);
        if j + 1 == steps { self.quad_seed(y[0], v[0], a[0], p, e, true); }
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
