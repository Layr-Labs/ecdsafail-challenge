//! Residue arithmetic for the scans' loads: one program per small prime l computes a site's relation modulo l in k-lane
//! registers (linear forms of the data registers by table lookups, modular multiplies and squarings), see the scan trace.
//! Lane bookkeeping (free list, garbage lanes of lazily reduced forms) follows the generator exactly.
use super::walkscan_vm::Vm;
use std::collections::{HashMap, VecDeque};

/// Default-on lever switch for `Q <= 619 / 618` `walkscan_rns` `free.len()` cliff rescue
/// (`kind = 1|11`: `47 -> 45` [`E1`/`Fp17`], `kind = 0`: `57 -> 3*k+20` [`ScanB`], `kind = 2`: `49 -> 4*k+6` [`F18`/`ScanBp`]):
/// `0` = stock thresholds, `1` = Q<=618 cliff rescue (default-on).
pub static DEV_RNS_Q618_CLIFFS: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

/// Row 627-A lever switch (`WS-02`): exact `0-Hmr` `0-lambda` RNS upgrades for `627 Q` (`prog_627`).
/// Set `false` to fall back bit-for-bit to baseline `prog` (used by `628 Q` unchanged).
pub const WS02_RNS_ENABLED: bool = true;

pub struct Rtk { pub ids: Vec<u32>, pub neg: bool }
/// Diagnostic override: `M6B_WL_OFF=1` forces the generic arms (bypasses the length whitelists). Unset = production.
pub fn m6b_wl_on() -> bool { std::env::var_os("M6B_WL_OFF").is_none() }
pub struct Term { pub r: Vec<u16>, pub coef: u32, pub sig: bool }
#[derive(Clone, Copy, PartialEq)]
pub enum Cst { None, Num(u32), PreAdd(u32), Rt }
pub struct Form { pub terms: Vec<Term>, pub k0: Cst, pub lazy: bool }
pub struct Prog { pub kind: usize, pub forms: Vec<Form>, pub c: Vec<Cst>, pub raw: Vec<u16>, pub sig: bool }
pub struct Rns { pub k: usize, pub c0: u16, pub f: u16, pub ext: u16, pub sigma: i32, pub scr: Vec<u16>, pub scrx: Vec<u16>, pub lk: Vec<u16>, pub m: usize,
    pub l: u32, pub free: Vec<u16>, pub gar: HashMap<u16, Vec<u16>>, pub rtq: VecDeque<Vec<Rtk>> }
type R = Vec<u16>;
impl Rns {
    fn alloc(&mut self) -> R { assert!(self.free.len() >= self.k, "rns: out of lanes"); self.free.drain(0..self.k).collect() }
    fn release(&mut self, r: &[u16]) { if let Some(g) = self.gar.remove(&r[0]) { self.free.splice(0..0, g); } self.free.splice(0..0, r.iter().copied()); }
    fn md(&self, x: i64) -> u32 { x.rem_euclid(self.l as i64) as u32 }
    /// scr ^= [ctl] (sig ? c1 : c)
    fn load_c(&self, vm: &mut Vm, c: u32, ctl: i32, sig: i32, c1: u32) { for j in 0..=self.k { let b = (c >> j) & 1; let b1 = (c1 >> j) & 1;
            if b == 1 { if ctl >= 0 { vm.cx(ctl as u16, self.scr[j]); } else { vm.x(self.scr[j]); } }
            if sig >= 0 && b != b1 { if ctl >= 0 { vm.ccx(ctl as u16, sig as u16, self.scr[j]); } else { vm.cx(sig as u16, self.scr[j]); } } } }
    fn load1(&self, vm: &mut Vm, c: u32) { self.load_c(vm, c, -1, -1, c); }
    fn load_rt(&self, vm: &mut Vm, c: &Rtk, ctl: i32) { let ids: Vec<u32> = (0..=self.k).map(|i| if i < c.ids.len() { c.ids[i] } else { 1 }).collect(); vm.krt(&self.scr, &ids, ctl); }
    fn te(&self, t: &[u16]) -> R { let mut v = t.to_vec(); v.push(self.ext); v }
    /// [t, ext] < 2 l: subtract l if >= l; leaves f = [subtracted], te[k] = 0 (shared carry ladder with scrx enabled).
    fn reduce_te(&self, vm: &mut Vm, te: &[u16]) {
        if !self.scrx.is_empty() && self.k >= 2 && self.k < 31 && self.l & 1 == 1 && self.l < 1 << self.k {
            vm.reduce_odd(te, self.l, self.f, &self.scr);
            return;
        }
        self.load1(vm, self.l);
        vm.sub(&self.scr, te, self.c0, -1, -1);
        vm.x(self.f);
        vm.cx(te[self.k], self.f);
        self.load_c(vm, self.l, self.f as i32, -1, self.l);
        vm.add(&self.scr, te, self.c0, -1, -1);
        self.load_c(vm, self.l, self.f as i32, -1, self.l);
        self.load1(vm, self.l);
    }
    fn reduce(&self, vm: &mut Vm, t: &[u16]) { let te = self.te(t); self.reduce_te(vm, &te); }
    fn add_reg(&self, vm: &mut Vm, t: &[u16], y: &[u16], ctl: i32) {
        if ctl >= 0 { vm.ttk_ctrl_add(ctl as u16, y, t, self.c0, self.ext as i32); }
        else { vm.add(y, t, self.c0, -1, self.ext as i32); }
        self.reduce(vm, t);
        vm.gt(y, t, self.c0, self.f, ctl);
    }
    /// t += [ctl] (sig ? c1 : c) mod l
    fn add_c(&self, vm: &mut Vm, t: &[u16], c: u32, ctl: i32, sig: i32, c1: u32) { let te = self.te(t); let sk = &self.scr[..self.k]; let top = 2u32 << self.k; let l = self.l;
        let (cm, c1m) = (c + top - l, c1 + top - l);
        self.load_c(vm, cm, ctl, sig, c1m); vm.add(&self.scr, &te, self.c0, -1, -1); self.load_c(vm, cm, ctl, sig, c1m);
        vm.cx(self.ext, self.f); self.load_c(vm, l, self.f as i32, -1, l); vm.add(&self.scr, &te, self.c0, -1, -1); self.load_c(vm, l, self.f as i32, -1, l);
        let (cc, cc1) = ((1u32 << self.k) - c, (1u32 << self.k) - c1);
        self.load_c(vm, cc, ctl, sig, cc1); vm.carry(sk, t, self.c0, self.f, -1); vm.cx(self.scr[self.k], self.f); self.load_c(vm, cc, ctl, sig, cc1); }
    fn add_c1(&self, vm: &mut Vm, t: &[u16], c: u32, ctl: i32) { self.add_c(vm, t, c, ctl, -1, c); }
    /// run-time constant (only its own bits are loaded); a negated one is the inverse circuit
    fn add_rt(&self, vm: &mut Vm, t: &[u16], c: &Rtk, ctl: i32) { if c.neg { vm.cap_begin(); self.add_rt_abs(vm, t, c, ctl); let g = vm.cap_end(); vm.play(&g, true); } else { self.add_rt_abs(vm, t, c, ctl); } }
    fn add_rt_abs(&self, vm: &mut Vm, t: &[u16], c: &Rtk, ctl: i32) { let sk = &self.scr[..self.k];
        self.load_rt(vm, c, ctl); vm.add(sk, t, self.c0, -1, self.ext as i32); self.load_rt(vm, c, ctl); self.reduce(vm, t); self.load_rt(vm, c, ctl); vm.gt(sk, t, self.c0, self.f, -1); self.load_rt(vm, c, ctl); }
    /// scr ^= table[address] (unary iteration with clean lanes from lk)
    fn lookup(&self, vm: &mut Vm, addr: &[u16], table: &[u32]) { let mut anc = self.lk.clone(); self.sel(vm, &mut anc, table, -1, addr, 0); }
    fn sel(&self, vm: &mut Vm, anc: &mut Vec<u16>, table: &[u32], ctl: i32, bits: &[u16], base: usize) {
        if bits.is_empty() { let v = table[base]; for j in 0..=self.k { if (v >> j) & 1 == 1 { if ctl >= 0 { vm.cx(ctl as u16, self.scr[j]); } else { vm.x(self.scr[j]); } } } return; }
        let b = bits[bits.len() - 1]; let rest = &bits[..bits.len() - 1]; let wt = 1usize << (bits.len() - 1);
        if ctl < 0 { vm.x(b); self.sel(vm, anc, table, b as i32, rest, base); vm.x(b); self.sel(vm, anc, table, b as i32, rest, base + wt); }
        else { let a = anc.pop().expect("lookup: no clean lane"); let c = ctl as u16; vm.ccx(c, b, a); vm.cx(c, a); self.sel(vm, anc, table, a as i32, rest, base); vm.cx(c, a); self.sel(vm, anc, table, a as i32, rest, base + wt); vm.ccx(c, b, a); anc.push(a); } }
    // Keep just the downward dependency closure of the requested tables.
    fn with_anf<F: FnOnce(&mut Vm, &[u16])>(&self, vm: &mut Vm, addr: &[u16], tables: &[&[u32]], body: F) -> bool {
        let w = addr.len();
        if w == 0 || w > 4 { return false; }
        let mut live = [false; 16];
        for &tab in tables {
            let mut v = tab.to_vec();
            assert_eq!(v.len(), 1 << w);
            for bit in 0..w {
                for m in 0..v.len() {
                    if m & (1 << bit) != 0 { v[m] ^= v[m ^ (1 << bit)]; }
                }
            }
            for (m, &value) in v.iter().enumerate() {
                if value != 0 { live[m] = true; }
            }
        }
        let mut need = 0;
        for m in (1..(1usize << w)).rev() {
            if live[m] && !m.is_power_of_two() {
                live[m & (m - 1)] = true;
                need += 1;
            }
        }
        let mut anc: Vec<u16> = Vec::with_capacity(self.lk.len() + self.free.len());
        anc.extend_from_slice(&self.lk);
        anc.extend_from_slice(&self.free);
        if anc.len() < need { return false; }
        let mut wires = [0u16; 16];
        let mut ops: Vec<(u16, u16, u16)> = Vec::with_capacity(need);
        let mut used = 0usize;
        for mask in 1usize..(1usize << w) {
            let tz = mask.trailing_zeros() as usize;
            if mask.count_ones() == 1 {
                wires[mask] = addr[tz];
            } else if live[mask] {
                let prev = mask & (mask - 1);
                let a = anc[used];
                used += 1;
                vm.ccx(wires[prev], addr[tz], a);
                ops.push((wires[prev], addr[tz], a));
                wires[mask] = a;
            }
        }
        body(vm, &wires[..(1usize << w)]);
        for &(x, y, z) in ops.iter().rev() { vm.ccx(x, y, z); }
        true
    }
    fn xor_anf_table_into(&self, vm: &mut Vm, w: usize, wires: &[u16], table: &[u32], dst: &[u16]) {
        let mut anf = table.to_vec();
        for bit in 0..w {
            let step = 1usize << bit;
            for mask in 0..(1usize << w) {
                if (mask & step) != 0 { anf[mask] ^= anf[mask ^ step]; }
            }
        }
        // Each row is a bitset of ANF coefficients, including the constant.
        // Conjugate the translation, so even a dirty destination is valid.
        let mut rows = vec![0u16; dst.len()];
        for (m, &v) in anf.iter().enumerate() {
            for j in 0..dst.len() {
                if (v >> j) & 1 != 0 { rows[j] |= 1u16 << m; }
            }
        }
        let mut ops = Vec::new();
        loop {
            let mut best = (2u32, 0, 0);
            for i in 0..rows.len() {
                for j in 0..rows.len() {
                    if i == j { continue; }
                    let gain = rows[j].count_ones().saturating_sub((rows[j] ^ rows[i]).count_ones());
                    if gain > best.0 { best = (gain, i, j); }
                }
            }
            let (gain, i, j) = best;
            if gain <= 2 { break; }
            rows[j] ^= rows[i];
            ops.push((i, j));
            vm.cx(dst[i], dst[j]);
        }
        for (j, &r) in rows.iter().enumerate() {
            if r & 1 != 0 { vm.x(dst[j]); }
            for m in 1..wires.len() {
                if r & (1u16 << m) != 0 { vm.cx(wires[m], dst[j]); }
            }
        }
        for &(i, j) in ops.iter().rev() { vm.cx(dst[i], dst[j]); }
    }
    fn xor_anf_table(&self, vm: &mut Vm, w: usize, wires: &[u16], table: &[u32]) {
        self.xor_anf_table_into(vm, w, wires, table, &self.scr[..=self.k]);
    }
    fn lookup_into(&self, vm: &mut Vm, addr: &[u16], table: &[u32], dst: &[u16]) {
        let mut anc = self.lk.clone();
        self.sel_into(vm, &mut anc, table, -1, addr, 0, dst);
    }
    fn sel_into(&self, vm: &mut Vm, anc: &mut Vec<u16>, table: &[u32], ctl: i32, bits: &[u16], base: usize, dst: &[u16]) {
        if bits.is_empty() { let v = table[base]; for j in 0..dst.len() { if (v >> j) & 1 == 1 { if ctl >= 0 { vm.cx(ctl as u16, dst[j]); } else { vm.x(dst[j]); } } } return; }
        let b = bits[bits.len() - 1]; let rest = &bits[..bits.len() - 1]; let wt = 1usize << (bits.len() - 1);
        if ctl < 0 { vm.x(b); self.sel_into(vm, anc, table, b as i32, rest, base, dst); vm.x(b); self.sel_into(vm, anc, table, b as i32, rest, base + wt, dst); }
        else { let a = anc.pop().expect("lookup: no clean lane"); let c = ctl as u16; vm.ccx(c, b, a); vm.cx(c, a); self.sel_into(vm, anc, table, a as i32, rest, base, dst); vm.cx(c, a); self.sel_into(vm, anc, table, a as i32, rest, base + wt, dst); vm.ccx(c, b, a); anc.push(a); }
    }
    fn add_sel(&self, vm: &mut Vm, t: &[u16], addr: &[u16], table: &[u32]) { let te = self.te(t); let sk = &self.scr[..self.k]; let top = 2u32 << self.k; let l = self.l;
        let tm: Vec<u32> = table.iter().map(|&c| c + top - l).collect();
        let tc: Vec<u32> = table.iter().map(|&c| (1u32 << self.k) - c).collect();
        let w = addr.len();
        if self.with_anf(vm, addr, &[&tm, &tc], |vm, wires| {
            self.xor_anf_table(vm, w, wires, &tm); vm.add(&self.scr, &te, self.c0, -1, -1); self.xor_anf_table(vm, w, wires, &tm);
            vm.cx(self.ext, self.f); self.load_c(vm, l, self.f as i32, -1, l); vm.add(&self.scr, &te, self.c0, -1, -1); self.load_c(vm, l, self.f as i32, -1, l);
            self.xor_anf_table(vm, w, wires, &tc); vm.carry(sk, t, self.c0, self.f, -1); vm.cx(self.scr[self.k], self.f); self.xor_anf_table(vm, w, wires, &tc);
        }) { return; }
        self.lookup(vm, addr, &tm); vm.add(&self.scr, &te, self.c0, -1, -1); self.lookup(vm, addr, &tm);
        vm.cx(self.ext, self.f); self.load_c(vm, l, self.f as i32, -1, l); vm.add(&self.scr, &te, self.c0, -1, -1); self.load_c(vm, l, self.f as i32, -1, l);
        self.lookup(vm, addr, &tc); vm.carry(sk, t, self.c0, self.f, -1); vm.cx(self.scr[self.k], self.f); self.lookup(vm, addr, &tc); }
    /// t <- -t mod l if sig (arbitrary control wire disjoint from t, scr, ext, f, c0)
    fn cond_neg_sig(&self, vm: &mut Vm, t: &[u16], sig: u16) {
        vm.prime_neg(t,sig,self.l,&self.scr,self.c0);
    }
    /// t <- -t mod l if sigma
    fn cond_neg(&self, vm: &mut Vm, t: &[u16]) { self.cond_neg_sig(vm, t, self.sigma as u16); }
    /// Involution on k-bit x < l (odd l): leaves s = x[0] fixed and replaces h = x >> 1 by (l - 1)/2 - h when s = 1,
    /// so (2 h') = x when s = 0 and (2 h') = l - x == -x mod l when s = 1. Uses only self.scr[..k-1] and self.c0.
    fn sq_fold(&self, vm: &mut Vm, x: &[u16]) {
        let parity = x[0];
        let upper = &x[1..];
        let add = (self.l + 1) / 2;
        for &q in upper { vm.cx(parity, q); }
        for j in 0..upper.len() {
            if (add >> j) & 1 != 0 { vm.cx(parity, self.scr[j]); }
        }
        let first=add.trailing_zeros() as usize;
        if first<upper.len() {
            vm.add_z0(&self.scr[first..upper.len()],&upper[first..],self.c0);
        }
        for j in 0..upper.len() {
            if (add >> j) & 1 != 0 { vm.cx(parity, self.scr[j]); }
        }
    }
    /// Pure-NCT 3-basis ROM leaf (`0` Hmr, `<= 3` CCX, exact on arbitrary incoming target `target`).
    fn emit_rom_leaf_3basis(vm: &mut Vm, sel: u16, a: u16, b: u16, low_ab: u16, target: &[u16], values: [u32; 4]) {
        vm.scan_leaf(sel, a, b, low_ab, target, values);
    }
    fn poly_rom_tree(
        vm: &mut Vm, hi: &[u16], work: &[u16], a: u16, b: u16, low_ab: u16,
        target: &[u16], modulus: u32, limit: usize, prefix: usize, selector: Option<u16>,
        is_cube: bool, factor: u32, bias: u32,
    ) {
        if prefix >= limit { return; }
        if hi.is_empty() {
            let sel = selector.expect("nonempty upper address");
            let m = modulus as u64;
            let fac = factor as u64;
            let bi = bias as u64;
            let values = [0u64, 1, 2, 3].map(|i| {
                let h = prefix as u64 + i;
                let v = if is_cube {
                    ((((h * h) % m) * h % m) * fac + bi) % m
                } else {
                    (((h * h) % m) * fac + bi) % m
                };
                v as u32
            });
            Self::emit_rom_leaf_3basis(vm, sel, a, b, low_ab, target, values);
            return;
        }
        let (&bit, rest) = hi.split_last().unwrap();
        let one = prefix + (4usize << rest.len());
        match selector {
            None => {
                vm.x(bit);
                Self::poly_rom_tree(vm, rest, work, a, b, low_ab, target, modulus, limit, prefix, Some(bit), is_cube, factor, bias);
                vm.x(bit);
                Self::poly_rom_tree(vm, rest, work, a, b, low_ab, target, modulus, limit, one, Some(bit), is_cube, factor, bias);
            }
            Some(s) => {
                let (&anc, tail) = work.split_first().expect("poly_rom_tree: clean work lane");
                vm.ccx(s, bit, anc); vm.cx(s, anc);
                Self::poly_rom_tree(vm, rest, tail, a, b, low_ab, target, modulus, limit, prefix, Some(anc), is_cube, factor, bias);
                vm.cx(s, anc);
                Self::poly_rom_tree(vm, rest, tail, a, b, low_ab, target, modulus, limit, one, Some(anc), is_cube, factor, bias);
                vm.ccx(s, bit, anc);
            }
        }
    }
    /// Exact pure-NCT folded 3-basis ROM: `t ^= (x^2 + bias) mod l` (`0` Hmr, `0` `free` lanes; uses only `self.scr`!).
    pub(super) fn square_lut_bias(&self, vm: &mut Vm, t: &[u16], x: &[u16], bias: u32) {
        self.square_factor(vm, t, x, bias, 1);
    }
    fn square_factor(&self, vm: &mut Vm, t: &[u16], x: &[u16], bias: u32, factor: u32) {
        self.square_mode(vm,t,x,bias,factor,false);
    }
    fn square_mode(&self,vm:&mut Vm,t:&[u16],x:&[u16],bias:u32,factor:u32,last:bool){
        assert!(self.k >= 5 && self.l % 2 == 1, "square_lut_bias domain");
        self.sq_fold(vm, x);
        let addr = &x[1..];
        let (a, b) = (addr[0], addr[1]);
        let limit = (self.l as usize + 1) / 2;
        if (8..=10).contains(&self.k) && self.scr.len()>=self.k+1 {
            let mut work=[&self.scr[..], &[self.c0,self.ext,self.f]].concat();
            // Loan only free slots. Some terminal factors are borrowed
            // from the free list without removing them from the list.
            for &q in self.free.iter().chain(&self.lk).chain(&self.scrx) {
                if !work.contains(&q) && !x.contains(&q) && !t.contains(&q) {work.push(q);}
            }
            vm.scan_poly(addr,t,&work,self.l,false, (4*factor)%self.l, bias%self.l);
        } else {
            let low_ab = self.scr[0];
            let work = &self.scr[1..];
            vm.ccx(a, b, low_ab);
            Self::poly_rom_tree(vm, &addr[2..], work, a, b, low_ab, t, self.l, limit, 0, None, false, (4 * factor) % self.l, bias % self.l);
            vm.ccx(a, b, low_ab);
        }
        if !last{self.sq_fold(vm,x);}
    }
    /// Exact pure-NCT folded 3-basis ROM: `t = (+x^3 or -x^3) mod l` into clean `t == |0>` (`0` Hmr, `0` `free` lanes; uses only `self.scr`!).
    pub(super) fn cube_rom(&self, vm: &mut Vm, t: &[u16], x: &[u16], negate: bool) {
        self.cube_mode(vm,t,x,negate,false,None);
    }
    fn cube_mode(&self,vm:&mut Vm,t:&[u16],x:&[u16],negate:bool,last:bool,sign:Option<u16>){
        assert!(self.k >= 5 && self.l % 2 == 1, "cube_rom domain");
        self.sq_fold(vm, x);
        let addr = &x[1..];
        let (a, b) = (addr[0], addr[1]);
        let limit = (self.l as usize + 1) / 2;
        let factor = if negate { self.l - (8 % self.l) } else { 8 % self.l };
        if (8..=10).contains(&self.k) && self.scr.len()>=self.k+1 {
            let mut work=[&self.scr[..], &[self.c0,self.ext,self.f]].concat();
            // Loan only free slots. Some terminal factors are borrowed
            // from the free list without removing them from the list.
            for &q in self.free.iter().chain(&self.lk).chain(&self.scrx) {
                if !work.contains(&q) && !x.contains(&q) && !t.contains(&q) {work.push(q);}
            }
            vm.scan_poly(addr,t,&work,self.l,true, factor, 0);
        } else {
            let low_ab = self.scr[0];
            let work = &self.scr[1..];
            vm.ccx(a, b, low_ab);
            Self::poly_rom_tree(vm, &addr[2..], work, a, b, low_ab, t, self.l, limit, 0, None, true, factor, 0);
            vm.ccx(a, b, low_ab);
        }
        if !last{self.sq_fold(vm,x);}
        // In the B velocity product the alternative zero l is legal.
        // The product remains below l*2^k even in this case.
        if let Some(q)=sign{assert!(last);vm.cx(q,x[0]);}
        // For canonical x at an odd prime, odd x implies x^3 != 0.
        // In that branch l-t is already canonical. The constant l+1
        // is even, so its low zero bit needs no carry ladder.
        let k=self.k;
        if (3..=1021).contains(&self.l) && (2..=self.l.isqrt()).all(|d|self.l%d!=0) {
            vm.fan(x[0],t);
            for i in 1..k {if (self.l+1)>>i&1!=0 {vm.cx(x[0],self.scr[i]);}}
            let first=(self.l+1).trailing_zeros() as usize;
            if first<k {vm.add_z0(&self.scr[first..k],&t[first..],self.c0);}
            for i in 1..k {if (self.l+1)>>i&1!=0 {vm.cx(x[0],self.scr[i]);}}
        }else{self.cond_neg_sig(vm,t,x[0]);}
    }
    fn dbl(&self, vm: &mut Vm, t: &[u16]) { vm.rot1_up(&self.te(t)); self.reduce(vm, t); vm.cx(t[0], self.f); }
    fn mul_to(&self, vm: &mut Vm, t: &[u16], x: &[u16], y: &[u16]) {
        let k = self.k;
        for j in 0..k { vm.ccx(x[k - 1], y[j], t[j]); }
        for i in (0..k - 1).rev() { self.dbl(vm, t); self.add_reg(vm, t, y, x[i] as i32); }
    }
    fn sq_to(&self, vm: &mut Vm, t: &[u16], x: &[u16]) {
        let k = self.k;
        let g = self.lk[0];
        vm.cx(x[k - 1], t[k - 1]);
        for j in 0..k - 1 { vm.ccx(x[k - 1], x[j], t[j]); }
        for i in (0..k - 1).rev() { self.dbl(vm, t); vm.cx(x[i], g); self.add_reg(vm, t, x, g as i32); vm.cx(x[i], g); }
    }
    /// Fast exact integer squarer + ANF table-fold reduction mod `l`:
    /// computes `t = x^2 mod l` using `k + 3` clean garbage lanes (`hi[0..k]` + `ov[0..3]`).
    /// Only uses `scrx[0..2]` for `wide` (since `(2^k - 1) + 3*(l - 1) < 2^{k+2}`), so `gar` may borrow `scrx[2..]`.
    /// Caller MUST uncompute via captured `Block` replay before releasing `t` and `gar`.
    fn sq_to_fast(&self, vm: &mut Vm, t: &[u16], x: &[u16], gar: &[u16]) {
        let (k, l) = (self.k, self.l);
        assert!(gar.len() == k + 3 && self.scrx.len() >= 2);
        let hi = &gar[..k];
        let ov = &gar[k..k + 3];
        let mut acc2k: R = Vec::with_capacity(2 * k);
        acc2k.extend_from_slice(t);
        acc2k.extend_from_slice(hi);
        // 1. Exact 2k-bit integer x^2 into acc2k = [t, hi]:
        //    Before step i: acc2k[0..2i] = (x[0..i])^2 < 2^{2i}, acc2k[2i..2k] == 0.
        for i in 0..k {
            vm.cx(x[i], acc2k[2 * i]);
            if i > 0 {
                vm.ttk_ctrl_add(x[i], &x[..i], &acc2k[i + 1..2 * i + 1], self.c0, acc2k[2 * i + 1] as i32);
            }
        }
        // 2. Fold hi[0..k] * 2^k mod l into [t[0..k], ov[0..2]] (max sum < 4*2^k = 2^{k+2}, so cur_w <= k + 2!).
        let mut acc_ov: R = Vec::with_capacity(k + 3);
        acc_ov.extend_from_slice(t);
        acc_ov.extend_from_slice(ov);
        let mut wide: R = Vec::with_capacity(k + 2);
        wide.extend_from_slice(&self.scr[..k]);
        wide.extend_from_slice(&self.scrx[..2]);
        let cs = self.consts((1u32 << k) % l, k);
        let mut sum_max: u64 = (1u64 << k) - 1;
        let mut i = 0usize;
        while i < k {
            let w = 4usize.min(k - i);
            let addr = &hi[i..i + w];
            let table = self.table(&cs[i..i + w]);
            sum_max += (l - 1) as u64;
            let cur_w = (u64::BITS - sum_max.leading_zeros()) as usize;
            let cur_w = cur_w.max(k).min(k + 2);
            assert!(sum_max < (1u64 << (k + 2)), "sq_to_fast overflow");
            if !self.with_anf(vm, addr, &[&table], |vm, wires| {
                self.xor_anf_table(vm, w, wires, &table);
                vm.cuccaro_zero_slice_add(&wide[..cur_w], &acc_ov[..cur_w], self.c0, k, cur_w);
                self.xor_anf_table(vm, w, wires, &table);
            }) {
                self.lookup(vm, addr, &table);
                vm.cuccaro_zero_slice_add(&wide[..cur_w], &acc_ov[..cur_w], self.c0, k, cur_w);
                self.lookup(vm, addr, &table);
            }
            i += w;
        }
        // 3. Restoring reduction of acc_ov (< 5l < 8l; note ov[2]==0 before j=2 so te < 2l!) mod l:
        for j in (0..3).rev() {
            let te = &acc_ov[j..j + k + 1];
            let top = acc_ov[j + k];
            self.reduce_te(vm, te);
            vm.cx(self.f, top);
            vm.cx(top, self.f);
        }
    }
    /// t += m x mod l (m a classical constant: k controlled constant adds)
    fn acc_aff(&mut self, vm: &mut Vm, t: &[u16], x: &[u16], m: Cst) { match m {
            Cst::Rt => { let ks = self.rtq.pop_front().expect("run-time residues"); assert!(ks.len() == self.k); for j in 0..self.k { self.add_rt(vm, t, &ks[j], x[j] as i32); } }
            Cst::Num(v) => { let mut c = v % self.l; for j in 0..self.k { self.add_c1(vm, t, c, x[j] as i32); c = (2 * c) % self.l; } }
            Cst::None | Cst::PreAdd(_) => panic!("affine constant") } }
    /// z += x y mod l (y doubled in place and restored)
    fn mul_acc(&self, vm: &mut Vm, z: &[u16], x: &[u16], y: &[u16]) { let mut gd = Vec::new();
        for i in 0..self.k { self.add_reg(vm, z, y, x[i] as i32); if i < self.k - 1 { vm.cap_begin(); self.dbl(vm, y); let g = vm.cap_end(); vm.play(&g, false); gd.push(g); } }
        for g in gd.iter().rev() { vm.play(g, true); } }
    fn pop1(&mut self) -> Rtk { let mut v = self.rtq.pop_front().expect("run-time residue"); assert!(v.len() == 1); v.pop().unwrap() }
    fn consts(&self, coef: u32, n: usize) -> Vec<u32> { let mut c = coef % self.l; (0..n).map(|_| { let v = c; c = (2 * c) % self.l; v }).collect() }
    fn table(&self, cs: &[u32]) -> Vec<u32> { (0..1usize << cs.len()).map(|a| { let mut v = 0u32; for j in 0..cs.len() { if (a >> j) & 1 == 1 { v = (v + cs[j]) % self.l; } } v }).collect() }
    fn k0(&mut self, vm: &mut Vm, t: &[u16], k0: Cst) { match k0 { Cst::Rt => { let c = self.pop1(); self.add_rt(vm, t, &c, -1); } Cst::Num(v) => self.add_c1(vm, t, v % self.l, -1), Cst::None | Cst::PreAdd(_) => {} } }
    /// lazily reduced residue of a linear form: unreduced accumulation, then one restoring division
    fn lin_lazy(&mut self, vm: &mut Vm, form: &Form) -> R { let (k, m, l) = (self.k, self.m, self.l);
        let any_sig = form.terms.iter().any(|e| e.sig); assert!(form.terms.iter().all(|e| e.sig == any_sig), "lazy lin: mixed sign terms");
        let nn: usize = form.terms.iter().map(|e| (e.r.len() + m - 1) / m).sum(); let mut g_n = 1usize; while (1usize << g_n) < nn { g_n += 1; } assert!(g_n <= self.scrx.len(), "lazy lin: form too long");
        let t = self.alloc(); assert!(self.free.len() >= g_n, "lazy lin: out of lanes"); let g: R = self.free.drain(0..g_n).collect(); self.gar.insert(t[0], g.clone());
        let mut acc = t.clone(); acc.extend(&g); let mut wide: R = self.scr[..k].to_vec(); wide.extend(&self.scrx[..g_n]);
        let mut chunks = Vec::new();
        for e in &form.terms {
            let cs = self.consts(e.coef, e.r.len());
            for (a, c) in e.r.chunks(m).zip(cs.chunks(m)) {
                chunks.push((a.to_vec(), self.table(c), 0u64));
            }
        }
        let anc = [&self.lk[..], &self.free[..], &self.scr[k..=k]].concat();
        if vm.folded_lazy(&chunks, k, self.l, &acc, &wide, self.c0, &anc, 0).is_none() {
            let mut sum_max: u64 = 0;
            let mut first = true;
            for e in &form.terms { let cs = self.consts(e.coef, e.r.len()); let mut i = 0;
                while i < e.r.len() { let w = m.min(e.r.len() - i); let addr = &e.r[i..i + w]; let table = self.table(&cs[i..i + w]);
                    if first {
                        if !self.with_anf(vm, addr, &[&table], |vm, wires| {
                            self.xor_anf_table_into(vm, w, wires, &table, &acc[..k]);
                        }) {
                            self.lookup_into(vm, addr, &table, &acc[..k]);
                        }
                        sum_max = (l - 1) as u64;
                        first = false;
                    } else {
                        sum_max += (l - 1) as u64;
                        let cur_w = (u64::BITS - sum_max.leading_zeros()) as usize;
                        let cur_w = cur_w.max(k).min(k + g_n);
                        if !self.with_anf(vm, addr, &[&table], |vm, wires| {
                            self.xor_anf_table(vm, w, wires, &table);
                            vm.cuccaro_zero_slice_add(&wide[..cur_w], &acc[..cur_w], self.c0, k, cur_w);
                            self.xor_anf_table(vm, w, wires, &table);
                        }) {
                            self.lookup(vm, addr, &table); vm.cuccaro_zero_slice_add(&wide[..cur_w], &acc[..cur_w], self.c0, k, cur_w); self.lookup(vm, addr, &table);
                        }
                    }
                    i += m; } }
        }
        vm.scan_divide(&acc,k,self.l,&self.scr,self.c0);
        if let Cst::PreAdd(v) = form.k0 { let c = v % self.l; if c != 0 { self.add_c1(vm, &t, c, -1); } }
        if any_sig { self.cond_neg(vm, &t); }
        self.k0(vm, &t, form.k0); t }
    /// residue of a linear form into a fresh register, or accumulated into `into`
    fn lin(&mut self, vm: &mut Vm, form: &Form, into: Option<&[u16]>) -> R {
        if into.is_none() && form.lazy { return self.lin_lazy(vm, form); }
        let t: R = match into { Some(x) => x.to_vec(), None => self.alloc() }; let (m, l) = (self.m, self.l);
        let has_sig = form.terms.iter().any(|e| e.sig); let cn = has_sig && m > 1; if cn { assert!(into.is_none(), "sign terms into an accumulator"); }
        for pass in 0..2 { for e in form.terms.iter().filter(|e| e.sig == (pass == 0)) { let signed = e.sig && !cn; let cs = self.consts(e.coef, e.r.len()); let mut i = 0;
                while i < e.r.len() { let w = m.min(e.r.len() - i); let addr = &e.r[i..i + w];
                    if w == 1 || m == 1 { for j in 0..w { let c = cs[i + j]; if c != 0 { if signed { self.add_c(vm, &t, c, addr[j] as i32, self.sigma, (l - c) % l); } else { self.add_c1(vm, &t, c, addr[j] as i32); } } } }
                    else { let table = self.table(&cs[i..i + w]); self.add_sel(vm, &t, addr, &table); }
                    i += m; } }
            if pass == 0 {
                if let Cst::PreAdd(v) = form.k0 {
                    let c = v % l;
                    if c != 0 {
                        if cn || !has_sig { self.add_c1(vm, &t, c, -1); }
                        else { self.add_c(vm, &t, c, -1, self.sigma, l - c); }
                    }
                }
                if cn { self.cond_neg(vm, &t); }
            } }
        self.k0(vm, &t, form.k0); t }
    // t (fresh) <- f(t); undo = the inverse circuit, then the register goes back
    fn mk(&mut self, vm: &mut Vm, f: &dyn Fn(&mut Rns, &mut Vm, &[u16])) -> R { let t = self.alloc(); f(self, vm, &t); t }
    fn un(&mut self, vm: &mut Vm, t: &[u16], f: &dyn Fn(&mut Rns, &mut Vm, &[u16])) { vm.cap_begin(); f(self, vm, t); let g = vm.cap_end(); vm.play(&g, true); self.release(t); }
    fn rev(&mut self, vm: &mut Vm, f: &dyn Fn(&mut Rns, &mut Vm)) { vm.cap_begin(); f(self, vm); let g = vm.cap_end(); vm.play(&g, true); }
    fn addc(&mut self, vm: &mut Vm, t: &[u16], v: Cst, negate: bool) { match v { Cst::Rt => { let c = self.pop1(); self.add_rt(vm, t, &c, -1); }
            Cst::Num(x) => { let m = if negate { self.md(-(x as i64)) } else { x % self.l }; self.add_c1(vm, t, m, -1); } Cst::None | Cst::PreAdd(_) => panic!("program constant") } }
    fn cube(&mut self, vm: &mut Vm, h: &[u16], sr: &Form, nu: &[u16], a: Cst) { let z = self.lin(vm, sr, None); self.acc_aff(vm, &z, nu, a);            // z = s r + a v
        let sq = |r: &mut Rns, vm: &mut Vm, t: &[u16]| r.sq_to(vm, t, &z); let z2 = self.mk(vm, &sq); self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.mul_acc(vm, h, &z, &z2)); self.un(vm, &z2, &sq); }
    /// Allocate `t` (and optional `k+3` garbage lanes if `free` + optional `scrx[2..]` has room + `extra_keep` headroom),
    /// compute `t = x^2 mod l` + optional `post_f(t)` inside a capture `Block`, play forward, and return `(t, block)`.
    /// Temporarily hides `extra_keep` lanes at the front of `self.free` during capture so `with_anf` never aliases
    /// lanes that the caller allocates before `un_blk` replays `blk` in reverse!
    fn mk_sq_fast(&mut self, vm: &mut Vm, x: &[u16], extra_keep: usize, allow_scrx: bool, post_f: Option<&dyn Fn(&mut Rns, &mut Vm, &[u16])>) -> (R, super::walkscan_vm::Block) {
        let t = self.alloc();
        let need_gar = self.k + 3;
        let spare_sx = if allow_scrx && self.scrx.len() > 2 { self.scrx.len() - 2 } else { 0 };
        let use_fast = self.scrx.len() >= 2 && self.free.len() + spare_sx >= need_gar + extra_keep;
        if use_fast {
            let take_f = need_gar.min(self.free.len().saturating_sub(extra_keep));
            let take_sx = need_gar - take_f;
            let mut g: R = self.free.drain(0..take_f).collect();
            self.gar.insert(t[0], g.clone()); // ONLY return free-derived lanes to `self.free` on release!
            if take_sx > 0 { g.extend_from_slice(&self.scrx[2..2 + take_sx]); }
            let reserved: R = self.free.drain(0..extra_keep).collect();
            vm.cap_begin();
            self.sq_to_fast(vm, &t, x, &g);
            if let Some(pf) = post_f { pf(self, vm, &t); }
            let blk = vm.cap_end();
            self.free.splice(0..0, reserved);
            vm.play(&blk, false);
            (t, blk)
        } else {
            let reserved: R = self.free.drain(0..extra_keep.min(self.free.len())).collect();
            vm.cap_begin();
            self.sq_to(vm, &t, x);
            if let Some(pf) = post_f { pf(self, vm, &t); }
            let blk = vm.cap_end();
            self.free.splice(0..0, reserved);
            vm.play(&blk, false);
            (t, blk)
        }
    }
    fn un_blk(&mut self, vm: &mut Vm, t: &[u16], blk: &super::walkscan_vm::Block) {
        vm.play(blk, true);
        self.release(t);
    }
    /// the program of one prime: H (zero) <- the site's relation mod l; registers left allocated are cleaned by the caller's reverse pass
    pub fn prog(&mut self, vm: &mut Vm, h: &[u16], p: &Prog) { let f = &p.forms; let c = &p.c; let seven = Cst::Num(7);
        match p.kind {
            0 => {
                // B: v^3 ((w + b)^2 - 7) - (s r + a v)^3
                // Reordered schedule + sq_to_fast: drops 2x sq_to + 1x mul_to and uses 384-CCX sq_to_fast on v2 & t1!
                let nu = self.lin(vm, &f[0], None);
                let (v2, gv2) = self.mk_sq_fast(vm, &nu, self.k, true, None);
                let v3 = self.alloc();
                self.mul_to(vm, &v3, &nu, &v2);
                self.un_blk(vm, &v2, &gv2);
                let om = self.lin(vm, &f[1], None);
                let sub7 = |r: &mut Rns, vm: &mut Vm, t: &[u16]| r.addc(vm, t, seven, true);
                let (t1, gt1) = self.mk_sq_fast(vm, &om, 0, true, Some(&sub7));
                self.mul_acc(vm, h, &v3, &t1);
                self.un_blk(vm, &t1, &gt1);
                // Cube: z = f[2] + c[0] * nu; z2 = z^2 using remaining free + scrx + lk[1..] (uncomputed before exit!).
                let z = self.lin(vm, &f[2], None);
                self.acc_aff(vm, &z, &nu, c[0]);
                let take_f = self.free.len().min(self.k);
                let mut z2: R = self.free.drain(0..take_f).collect();
                let rem1 = self.k - take_f;
                let take_sx = self.scrx.len().min(rem1);
                z2.extend_from_slice(&self.scrx[..take_sx]);
                let rem2 = rem1 - take_sx;
                assert!(rem2 <= self.lk.len().saturating_sub(1), "kind=0 z2 lk");
                z2.extend_from_slice(&self.lk[1..1 + rem2]);
                vm.cap_begin();
                self.sq_to(vm, &z2, &z);
                let gz2 = vm.cap_end();
                vm.play(&gz2, false);
                self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.mul_acc(vm, h, &z, &z2));
                vm.play(&gz2, true);
                self.free.splice(0..0, z2[..take_f].iter().copied());
            }
            1 => { let nu = self.lin(vm, &f[0], None); let y1 = self.lin(vm, &f[1], None); self.acc_aff(vm, &y1, &nu, c[1]);      // D: v ((Y + b v)^2 - 7 v^2) - (s r + a v)^3
                let tf = |r: &mut Rns, vm: &mut Vm, q: &[u16]| { r.sq_to(vm, q, &y1); let sq = |r: &mut Rns, vm: &mut Vm, t: &[u16]| r.sq_to(vm, t, &nu); let v2 = r.mk(vm, &sq);
                    r.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.acc_aff(vm, q, &v2, seven)); r.un(vm, &v2, &sq); };
                let t = self.mk(vm, &tf); self.mul_acc(vm, h, &nu, &t); self.un(vm, &t, &tf);
                self.cube(vm, h, &f[2], &nu, c[0]); }
            2 => { let lam = self.lin(vm, &f[0], None); let nu = self.lin(vm, &f[1], None);                 // F: v^2 (c2 L - c3) + s r (v (L^2 - c1) - s r)
                let (c1, c2, c3) = (c[0], c[1], c[2]);
                let t2f = |r: &mut Rns, vm: &mut Vm, t: &[u16]| { r.acc_aff(vm, t, &lam, c2); r.addc(vm, t, c3, true); };
                let t2 = self.mk(vm, &t2f);
                let (v2, gv2) = self.mk_sq_fast(vm, &nu, 0, true, None);
                self.mul_acc(vm, h, &v2, &t2);
                self.un_blk(vm, &v2, &gv2);
                self.un(vm, &t2, &t2f);
                let sub_c1 = |r: &mut Rns, vm: &mut Vm, t: &[u16]| r.addc(vm, t, c1, true);
                let (t1, gt1) = self.mk_sq_fast(vm, &lam, self.k, true, Some(&sub_c1));
                let p1 = self.alloc();
                self.mul_to(vm, &p1, &nu, &t1);
                self.un_blk(vm, &t1, &gt1);
                let rho = self.lin(vm, &f[2], None); self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, &p1, &rho, -1)); self.mul_acc(vm, h, &rho, &p1); }
            3 => { let lam = self.lin(vm, &f[0], None); let mu = self.lin(vm, &f[1], None); let t = self.alloc();     // I: u (L^2 - c1 - u) + c2 L - c3
                self.sq_to(vm, &t, &lam); self.addc(vm, &t, c[0], true); self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, &t, &mu, -1)); self.mul_acc(vm, h, &mu, &t);
                self.acc_aff(vm, h, &lam, c[1]); self.addc(vm, h, c[2], true); }
            4 => {
                if self.free.len() < 42 {
                    // Tight-pool I' (e.g. Q=627 br=40, free=40): uncompute om before mu so BOTH forms stay lazy=true
                    // and m2 uses sq_to_fast strictly inside `free` (allow_scrx=false keeps sp[0..23] |0> for inject!).
                    vm.cap_begin();
                    let om = self.lin(vm, &f[0], None);
                    let gom = vm.cap_end();
                    vm.play(&gom, false);
                    let (t, gt) = self.mk_sq_fast(vm, &om, 0, true, None);
                    self.add_reg(vm, h, &t, -1);
                    self.un_blk(vm, &t, &gt);
                    vm.play(&gom, true);
                    self.release(&om);
                    let mu = self.lin(vm, &f[1], None);
                    let (m2, _gm2) = self.mk_sq_fast(vm, &mu, 0, false, None);
                    self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.mul_acc(vm, h, &mu, &m2));
                    self.addc(vm, h, seven, true);
                } else {
                    let om = self.lin(vm, &f[0], None);       // I': (w + b)^2 - (u + a)^3 - 7
                    let (t, gt) = self.mk_sq_fast(vm, &om, 0, true, None);
                    self.add_reg(vm, h, &t, -1);
                    self.un_blk(vm, &t, &gt);
                    let mu = self.lin(vm, &f[1], None); let m2 = self.alloc(); self.sq_to(vm, &m2, &mu); self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.mul_acc(vm, h, &mu, &m2)); self.addc(vm, h, seven, true);
                }
            }
            5 => { let c3 = self.alloc(); vm.cap_begin(); let nu = self.lin(vm, &f[0], None); let gv = vm.cap_end(); vm.play(&gv, false);      // BD: v^3 (2T w + k0)
                self.sq_to(vm, h, &nu); self.mul_to(vm, &c3, &nu, h); self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.sq_to(vm, h, &nu)); vm.play(&gv, true); self.release(&nu);
                let om = self.lin(vm, &f[1], None); self.mul_acc(vm, h, &c3, &om); }
            6 => { let t = self.alloc(); vm.cap_begin(); self.lin(vm, &f[0], Some(h)); let gl = vm.cap_end(); vm.play(&gl, false);          // RAWSQ: (raw lanes) (x^2 + c)
                self.sq_to(vm, &t, h); if c[0] != Cst::None { self.addc(vm, &t, c[0], false); } vm.play(&gl, true);
                for m in 0..p.raw.len() { self.add_reg(vm, h, &t, p.raw[m] as i32); if m + 1 < p.raw.len() { self.dbl(vm, &t); } }
                if p.sig { self.cond_neg(vm, h); } }
            7 => { let x = self.lin(vm, &f[0], None); self.sq_to(vm, h, &x); }                           // SQ
            8 => { let x = self.lin(vm, &f[0], None); for m in 0..p.raw.len() { self.add_reg(vm, h, &x, p.raw[m] as i32); if m + 1 < p.raw.len() { self.dbl(vm, &x); } } }     // RAWLIN
            9 => { let x = self.lin(vm, &f[0], None); let y = self.lin(vm, &f[1], None); self.mul_to(vm, h, &x, &y); }                // MULLIN
            10 => { let x = self.lin(vm, &f[0], None); let t = self.alloc(); self.sq_to(vm, &t, &x); if c[0] != Cst::None { self.addc(vm, &t, c[0], false); }     // RHOSQ
                let rho = self.lin(vm, &f[1], None); self.mul_acc(vm, h, &rho, &t); }
            _ => panic!("residue program kind") }
        assert!(self.rtq.is_empty(), "unused run-time residues"); }

    /// Exact lazy linear form with mixed `w = 2/3/4` ANF chunking (keeping `g_n <= baseline` so `scrx` never overflows)
    /// and exact per-table `max(table)` carry-width tracking.
    fn lin_lazy_fast(&mut self, vm: &mut Vm, form: &Form) -> R {
        let (k, m, l) = (self.k, self.m, self.l);
        let any_sig = form.terms.iter().any(|e| e.sig);
        assert!(form.terms.iter().all(|e| e.sig == any_sig), "lazy lin: mixed sign terms");
        let nn_base: usize = form.terms.iter().map(|e| (e.r.len() + m - 1) / m).sum();
        let mut g_cap = 1usize;
        while (1usize << g_cap) < nn_base { g_cap += 1; }
        // If w=4 ANF (11 ancillas) won't fit after allocating (k + g_cap), prefer w=3 ANF (only 4 ancillas!) when scrx allows:
        let force_w3 = m == 4
            && self.lk.len() + self.free.len().saturating_sub(k + g_cap) < 11
            && self.lk.len() + self.free.len().saturating_sub(k + g_cap + 1) >= 4
            && self.scrx.len() > g_cap;
        if force_w3 {
            let nn3: usize = form.terms.iter().map(|e| (e.r.len() + 2) / 3).sum();
            while (1usize << g_cap) < nn3 { g_cap += 1; }
        }
        assert!(g_cap <= self.scrx.len(), "lazy lin_fast: form too long");
        let max_chunks = 1usize << g_cap;

        // Build optimal chunks (preferring w=2 on chunk 0 and w=3 on early chunks while keeping total chunks <= max_chunks):
        let mut chunks: Vec<(Vec<u16>, Vec<u32>, u64)> = Vec::with_capacity(max_chunks);
        let mut rem_other_terms_min: usize = if force_w3 {
            form.terms.iter().map(|e| (e.r.len() + 2) / 3).sum()
        } else {
            nn_base
        };
        for e in &form.terms {
            let term_min = if force_w3 { (e.r.len() + 2) / 3 } else { (e.r.len() + m - 1) / m };
            rem_other_terms_min -= term_min;
            let cs = self.consts(e.coef, e.r.len());
            let mut i = 0usize;
            while i < e.r.len() {
                let rem = e.r.len() - i;
                let w = if force_w3 {
                    3usize.min(rem)
                } else if m == 4 && rem > 4 {
                    if chunks.is_empty() && chunks.len() + 1 + (rem - 2 + 3) / 4 + rem_other_terms_min <= max_chunks {
                        2
                    } else if chunks.len() + 1 + (rem - 3 + 3) / 4 + rem_other_terms_min <= max_chunks {
                        3
                    } else {
                        4
                    }
                } else {
                    m.min(rem)
                };
                let addr = e.r[i..i + w].to_vec();
                let table = self.table(&cs[i..i + w]);
                let tmax = table.iter().copied().max().unwrap_or(0) as u64;
                chunks.push((addr, table, tmax));
                i += w;
            }
        }
        let total_max: u64 = chunks.iter().map(|c| c.2).sum();
        let mut g_n = 1usize;
        while g_n < g_cap && (total_max >= ((1u64 << g_n) * (l as u64)) || total_max >= (1u64 << (k + g_n))) {
            g_n += 1;
        }
        assert!(total_max < ((1u64 << g_n) * (l as u64)) && total_max < (1u64 << (k + g_n)));
        let t = self.alloc();
        assert!(self.free.len() >= g_n, "lazy lin_fast: out of lanes");
        let g: R = self.free.drain(0..g_n).collect();
        self.gar.insert(t[0], g.clone());
        let mut acc = t.clone(); acc.extend(&g);
        let mut wide: R = self.scr[..k].to_vec(); wide.extend(&self.scrx[..g_n]);
        // With folding, four input bits need at most four clean monomials.
        let mut folded = Vec::new();
        for e in &form.terms {
            let cs = self.consts(e.coef, e.r.len());
            for (a, c) in e.r.chunks(4).zip(cs.chunks(4)) {
                folded.push((a.to_vec(), self.table(c), 0u64));
            }
        }
        let anc = [&self.lk[..], &self.free[..], &self.scr[k..=k]].concat();
        if vm.folded_lazy(&folded, k, self.l, &acc, &wide, self.c0, &anc, 0).is_none() {
            let mut sum_max: u64 = 0;
            for (ci, (addr, table, tmax)) in chunks.iter().enumerate() {
                let w = addr.len();
                if ci == 0 {
                    if !self.with_anf(vm, addr, &[&table], |vm, wires| {
                        self.xor_anf_table_into(vm, w, wires, table, &acc[..k]);
                    }) {
                        self.lookup_into(vm, addr, table, &acc[..k]);
                    }
                    sum_max = *tmax;
                } else {
                    sum_max += *tmax;
                    let cur_w = (u64::BITS - sum_max.leading_zeros()) as usize;
                    let cur_w = cur_w.max(k).min(k + g_n);
                    if !self.with_anf(vm, addr, &[&table], |vm, wires| {
                        self.xor_anf_table(vm, w, wires, table);
                        vm.cuccaro_zero_slice_add(&wide[..cur_w], &acc[..cur_w], self.c0, k, cur_w);
                        self.xor_anf_table(vm, w, wires, table);
                    }) {
                        self.lookup(vm, addr, table);
                        vm.cuccaro_zero_slice_add(&wide[..cur_w], &acc[..cur_w], self.c0, k, cur_w);
                        self.lookup(vm, addr, table);
                    }
                }
            }
        }
        vm.scan_divide(&acc,k,self.l,&self.scr,self.c0);
        if let Cst::PreAdd(v) = form.k0 { let c = v % self.l; if c != 0 { self.add_c1(vm, &t, c, -1); } }
        if any_sig { self.cond_neg(vm, &t); }
        self.k0(vm, &t, form.k0);
        t
    }

    /// Fused `lin_lazy_fast(form) + m_cst * x mod l` with a single restoring reduction (saves `k` separate mod-l reductions!).
    fn lin_lazy_plus_aff(&mut self, vm: &mut Vm, form: &Form, x: &[u16], m_cst: Cst) -> R {
        assert!(matches!(m_cst, Cst::Rt), "lin_lazy_plus_aff expects Cst::Rt");
        assert!(form.k0 == Cst::None && form.terms.iter().all(|e| !e.sig), "lin_lazy_plus_aff domain");
        let ks = self.rtq.pop_front().expect("run-time residues");
        assert_eq!(ks.len(), self.k);
        assert!(ks.iter().all(|r| !r.neg), "lin_lazy_plus_aff expects positive rt residues");
        let (k, m, l) = (self.k, self.m, self.l);
        let nn_base: usize = form.terms.iter().map(|e| (e.r.len() + m - 1) / m).sum::<usize>() + k;
        let mut g_cap = 1usize;
        while (1usize << g_cap) < nn_base { g_cap += 1; }
        assert!(g_cap <= self.scrx.len(), "lin_lazy_plus_aff: form too long");
        let max_chunks = (1usize << g_cap) - k;

        let mut chunks: Vec<(Vec<u16>, Vec<u32>, u64)> = Vec::with_capacity(max_chunks);
        let mut rem_other_terms_min: usize = nn_base - k;
        for e in &form.terms {
            let term_min = (e.r.len() + m - 1) / m;
            rem_other_terms_min -= term_min;
            let cs = self.consts(e.coef, e.r.len());
            let mut i = 0usize;
            while i < e.r.len() {
                let rem = e.r.len() - i;
                let w = if m == 4 && rem > 4 {
                    if chunks.is_empty() && chunks.len() + 1 + (rem - 2 + 3) / 4 + rem_other_terms_min <= max_chunks {
                        2
                    } else if chunks.len() + 1 + (rem - 3 + 3) / 4 + rem_other_terms_min <= max_chunks {
                        3
                    } else {
                        4
                    }
                } else {
                    m.min(rem)
                };
                let addr = e.r[i..i + w].to_vec();
                let table = self.table(&cs[i..i + w]);
                let tmax = table.iter().copied().max().unwrap_or(0) as u64;
                chunks.push((addr, table, tmax));
                i += w;
            }
        }
        let total_max: u64 = chunks.iter().map(|c| c.2).sum::<u64>() + (k as u64) * ((l - 1) as u64);
        let mut g_n = 1usize;
        while g_n < g_cap && (total_max >= ((1u64 << g_n) * (l as u64)) || total_max >= (1u64 << (k + g_n))) {
            g_n += 1;
        }
        assert!(total_max < ((1u64 << g_n) * (l as u64)) && total_max < (1u64 << (k + g_n)));
        let t = self.alloc();
        assert!(self.free.len() >= g_n, "lin_lazy_plus_aff: out of lanes");
        let g: R = self.free.drain(0..g_n).collect();
        self.gar.insert(t[0], g.clone());
        let mut acc = t.clone(); acc.extend(&g);
        let mut wide: R = self.scr[..k].to_vec(); wide.extend(&self.scrx[..g_n]);
        let mut sum_max: u64 = 0;
        // With folding, four input bits need at most four clean monomials.
        let mut folded = Vec::new();
        for e in &form.terms {
            let cs = self.consts(e.coef, e.r.len());
            for (a, c) in e.r.chunks(4).zip(cs.chunks(4)) {
                folded.push((a.to_vec(), self.table(c), 0u64));
            }
        }
        let anc = [&self.lk[..], &self.free[..], &self.scr[k..=k]].concat();
        let reserve = k as u64 * (l - 1) as u64;
        if let Some(bound) = vm.folded_lazy(&folded, k, self.l, &acc, &wide, self.c0, &anc, reserve) {
            sum_max = bound;
        } else {
            for (ci, (addr, table, tmax)) in chunks.iter().enumerate() {
                let w = addr.len();
                if ci == 0 {
                    if !self.with_anf(vm, addr, &[&table], |vm, wires| {
                        self.xor_anf_table_into(vm, w, wires, table, &acc[..k]);
                    }) {
                        self.lookup_into(vm, addr, table, &acc[..k]);
                    }
                    sum_max = *tmax;
                } else {
                    sum_max += *tmax;
                    let cur_w = (u64::BITS - sum_max.leading_zeros()) as usize;
                    let cur_w = cur_w.max(k).min(k + g_n);
                    if !self.with_anf(vm, addr, &[&table], |vm, wires| {
                        self.xor_anf_table(vm, w, wires, table);
                        vm.cuccaro_zero_slice_add(&wide[..cur_w], &acc[..cur_w], self.c0, k, cur_w);
                        self.xor_anf_table(vm, w, wires, table);
                    }) {
                        self.lookup(vm, addr, table);
                        vm.cuccaro_zero_slice_add(&wide[..cur_w], &acc[..cur_w], self.c0, k, cur_w);
                        self.lookup(vm, addr, table);
                    }
                }
            }
        }
        for j in 0..k {
            sum_max += (l - 1) as u64;
            let cur_w = (u64::BITS - sum_max.leading_zeros()) as usize;
            let cur_w = cur_w.max(k).min(k + g_n);
            self.load_rt(vm, &ks[j], x[j] as i32);
            vm.add(&wide[..cur_w], &acc[..cur_w], self.c0, -1, -1);
            self.load_rt(vm, &ks[j], x[j] as i32);
        }
        vm.scan_divide(&acc,k,self.l,&self.scr,self.c0);
        t
    }

    /// Lazy `t = (c_aff * x - c_sub) mod l` (`Cst::Rt`) inside a captured `Block` (saves `k` separate mod-l reductions, fwd + rev!).
    fn mk_aff_lazy(&mut self, vm: &mut Vm, x: &[u16], c_aff: Cst, c_sub: Cst) -> (R, super::walkscan_vm::Block) {
        self.mk_aff_center(vm,x,c_aff,c_sub,false)
    }
    fn mk_aff_center(&mut self, vm: &mut Vm, x: &[u16], c_aff: Cst, c_sub: Cst, center:bool) -> (R, super::walkscan_vm::Block) {
        assert!(matches!(c_aff, Cst::Rt));
        let ks = self.rtq.pop_front().expect("mk_aff_lazy: c_aff");
        assert_eq!(ks.len(), self.k);
        assert!(ks.iter().all(|r| !r.neg));
        let (k, l) = (self.k, self.l);
        let mut g_n = 1usize;
        while (1usize << g_n) < k { g_n += 1; } // g_n = 4 for k = 9..10
        assert!(self.scrx.len() >= g_n && self.free.len() >= k + g_n);
        let t = self.alloc();
        let g: R = self.free.drain(0..g_n).collect();
        self.gar.insert(t[0], g.clone());
        let mut acc = t.clone(); acc.extend(&g);
        let mut wide: R = self.scr[..k].to_vec(); wide.extend(&self.scrx[..g_n]);
        vm.cap_begin();
        let biased=(9..=10).contains(&k) && c_sub==Cst::Rt && self.scr.len()>k
            && self.rtq.front().is_some_and(|c|c.len()==1 && c[0].neg);
        let mut sum_max;
        if biased{
            let c=self.pop1();
            self.load_rt(vm,&c,-1);
            for i in 0..k{vm.cx(self.scr[i],acc[i]);vm.x(acc[i]);}
            self.load_rt(vm,&c,-1);
            sum_max=1u64<<k;
            vm.x(self.c0);
        }else{
            let ids0: Vec<u32> = (0..k).map(|i| if i < ks[0].ids.len() { ks[0].ids[i] } else { 1 }).collect();
            vm.krt(&acc[..k], &ids0, x[0] as i32);
            sum_max=(l-1)as u64;
        }
        for j in usize::from(!biased)..k{
            sum_max+=(l-1)as u64;
            let w=(64-sum_max.leading_zeros()as usize).clamp(k,k+g_n);
            self.load_rt(vm,&ks[j],x[j]as i32);
            vm.add(&wide[..w],&acc[..w],self.c0,-1,-1);
            self.load_rt(vm,&ks[j],x[j]as i32);
            if j==0{vm.x(self.c0);}
        }
        if center {
            assert!(biased && l>=456);
            // First step leaves S-c+H-4*l in [-8*l,8*l).
            let due=(1u64<<(k+4))+(1<<(k-1))-4*l as u64;
            vm.finish_divide(&acc,k,l,&self.scr,self.c0,false,0,due);
        }else{vm.shift_divide(&acc,k,self.l,&self.scr,self.c0,biased);}
        if !biased{self.addc(vm,&t,c_sub,true);}
        let blk = vm.cap_end();
        vm.play(&blk, false);
        (t, blk)
    }

    // For the final 128-bit form only, the five quotient digits
    // may stay in the high scratch slots until inverse playback.
    fn final_rho(&mut self, vm: &mut Vm, form: &Form) -> R {
        let k = self.k;
        let r = &form.terms[0].r;
        assert!((124..=132).contains(&r.len()) && form.terms.len() == 1 && form.terms[0].coef == 1
            && !form.terms[0].sig && form.k0 == Cst::None);
        let t = self.alloc();
        let acc = [&t[..], &self.scrx[4..6], &self.lk[..3]].concat();
        let wide = [&self.scr[..=k], &self.scrx[..4]].concat();
        let anc = [self.f, self.ext, self.scrx[2], self.scrx[3]];
        let cs = self.consts(1, r.len());
        let chunks = r.chunks(4).zip(cs.chunks(4))
            .map(|(a,c)| (a.to_vec(), self.table(c), 0)).collect::<Vec<_>>();
        if vm.folded_lazy(&chunks, k, self.l, &acc, &wide, self.c0, &anc, 0).is_none() {
            self.release(&t);
            return self.lin(vm, form, None);
        }
        vm.scan_divide(&acc,k,self.l,&self.scr,self.c0);
        t
    }

    // Cube and square evaluation use scr, never lk or scrx.
    // Reserve the tail through the associated shortened injection.
    fn final_operand(&self, allowed: usize) -> R {
        assert!(self.k <= self.free.len()+allowed);
        self.free.iter().chain(self.lk.iter().rev()).chain(self.scrx.iter().rev())
            .take(self.k).copied().collect()
    }

    // Leave the last operand scaled. The enclosing prime program is
    // inverted in full after injection, so this checkpoint costs no
    // forward cleanup. Neither operand may be needed again before then.
    fn finish_product(&self, vm: &mut Vm, h: &[u16], x: &[u16], y: &[u16]) {
        for i in 0..self.k {
            self.add_reg(vm, h, y, x[i] as i32);
            if i + 1 != self.k { self.dbl(vm, y); }
        }
    }

    // Hold two extension lanes through the enclosing inverse.
    // h is still clean on every call to this helper.
    fn seed_input(&mut self,vm:&mut Vm,h:&[u16],form:&Form)->R{
        let raw=&form.terms[0].r;
        let q618_cliffs = DEV_RNS_Q618_CLIFFS.load(std::sync::atomic::Ordering::Relaxed) != 0;
        let count=if matches!(raw.len(), 237 | 238) || (q618_cliffs && raw.len() == 236){
            (self.free.len()+self.scrx.len()+usize::from(self.k==10)).saturating_sub(2*self.k).clamp(2,6)
        }else{2};
        let top=self.free.drain(..count).collect::<R>();
        let pool=[h,&self.scr[..],&[self.c0,self.f,self.ext]].concat();
        vm.scan_seeded(raw,self.k,self.l,&top,&pool);
        let r=raw[..self.k].to_vec();
        if let Cst::PreAdd(v) = form.k0 { let c = v % self.l; if c != 0 { self.add_c1(vm, &r, c, -1); } }
        if form.terms[0].sig && !matches!(raw.len(), 124 | 125 | 127 | 128){self.cond_neg(vm,&r);}
        self.k0(vm,&r,form.k0);
        r
    }

    // Each selected form owns a disjoint raw word through the prime inverse.
    fn fold_form(&mut self,vm:&mut Vm,form:&Form,x:Option<&[u16]>,slots:usize)->R{
        self.offset_form(vm,form,x,slots,false)
    }
    fn offset_form(&mut self,vm:&mut Vm,form:&Form,x:Option<&[u16]>,slots:usize,centered:bool)->R{
        let runtime=centered && form.k0==Cst::Rt;
        assert!(!centered || !form.terms[0].sig && (form.k0==Cst::None || runtime && x.is_none()));
        let (k,l)=(self.k,self.l);
        assert_eq!(form.terms.len(),1);
        let a=&form.terms[0];
        assert!(a.coef==1 || a.coef==l-1);
        let top=self.free.drain(..slots).collect::<R>();
        let pool=[&self.scr[..],&[self.c0,self.f,self.ext],&self.lk[..],&self.scrx[..]].concat();
        // Keep one guard for the final accumulator if its quotient
        // and the optional runtime terms fit. Price both full deposits.
        // Keep paired prefixes on the high end of the reserved bank.
        let count=if slots>7{7}else{slots};
        let (raw,deposit,carried,used)=vm.common_prefix(&a.r,l,&top[slots-count..],&pool);
        let top=&top[..top.len()-used];
        let mut best=None;
        let mut score=(usize::MAX,usize::MAX);
        let mut previous=0;
        for (spare,mode) in [(2,0),(1,0),(1,1),(2,1),(1,2),(2,2),(1,3),(2,3),(3,2),(3,3),(1,4),(2,4),(3,4),(1,5),(2,5)]{
            let local=mode!=0;
            let mix=mode>=2;
            if spare>top.len(){continue;}
            vm.cap_begin();
            let (word,mut bias,mut extra)=if mode>=3{vm.tail_fold(&raw,l,&top[spare..],&pool,mode)}else if mix{vm.mixed_fold(&raw,l,&top[spare..],&pool)}else if local{vm.local_fold(&raw,l,&top[spare..],pool[0])}
                else{let (w,b)=vm.fold_word(&raw,l,&top[spare..],&pool);(w,b,vec![])};
            if local && extra.is_empty() && !mix{vm.cap_end();continue;}
            if spare==2{previous=word.len();}
            else if !local && previous==word.len(){vm.cap_end();continue;}
            extra.extend_from_slice(&carried);
            bias=(bias+deposit)%l as u64;
            if a.coef!=1{
                vm.xs(&word);
                for (_,r) in &mut extra{*r=l-*r;}
                bias=((0..word.len()).fold(0u64,|v,_|(2*v+1)%l as u64)+l as u64-bias)%l as u64;
            }
            if let Cst::PreAdd(v) = form.k0 {
                assert_eq!(a.coef, 1);
                let c = v % l;
                if c != 0 { bias = (bias + (l - c) as u64) % l as u64; }
            }
            let plus=if x.is_some(){k}else{usize::from(runtime)};
            let start_at=|g| (1u64<<(k+g-spare))-1;
            let g=(2usize..=9).find(|&g|{
                if k+g-spare>=word.len() || k+g+3>pool.len(){return false;}
                let terms=(word.len()-(k+g-spare)+3)/4+1+plus+extra.len();
                start_at(g)+terms as u64*((l-1)as u64)<(l as u64)<<g
            });
            let folded=vm.cap_end();
            let Some(max_g)=g else{continue;};
            // The actual signed column bounds can be tighter than
            // the full four-bit bound. Test two smaller quotients too.
            for g in max_g.saturating_sub(2).max(2)..=max_g {
            vm.cap_begin();
            vm.play(&folded,false);
            let n=k+g;
            let head=n-spare;
            let acc=[&word[..head],&top[..spare]].concat();
            let cs=self.consts(1,word.len());
            let mut chunks=word[head..].chunks(4).zip(cs[head..].chunks(4))
                .map(|(a,c)|(a.to_vec(),self.table(c),0u64)).collect::<Vec<_>>();
            for &(q,r) in &extra{chunks.push((vec![q],vec![0,r],0));}
            let start=start_at(g);
            let reserve=start+plus as u64*(l-1)as u64;
            let mut anc=pool[n+1..].to_vec();
            anc.extend_from_slice(&pool[n-2..n]);
            let mut due=0;
            let trial=vm.seed_due(&chunks,k,l,&acc,&pool[..n],pool[n],&anc,reserve,start,bias,Some(&mut due));
            let blk=vm.cap_end();
            let Some(bound)=trial else{continue;};
            let mut tail=g*(2*k-3);
            for j in 1..=plus {
                let upper=start+bound+j as u64*(l-1)as u64;
                tail+=2*n.min(64-upper.leading_zeros() as usize)-3;
            }
            if due!=0{tail+=2*(g-1);}
            let rank=blk.guard_cost(tail);
            if rank<score{score=rank;best=Some((blk,acc,n,start,bound,due));}
            }
        }
        let (blk,acc,n,start,bound,due)=best.unwrap_or_else(||panic!("prime {l} raw {} head {} held {}",raw.len(),top.len(),carried.len()));
        vm.play(&blk,false);
        if let Some(bits)=x{
            let ks=self.rtq.pop_front().unwrap();
            assert!(ks.len()==k && ks.iter().all(|a|!a.neg));
            let mut upper=start+bound;
            for j in 0..k{
                upper+=(l-1)as u64;
                let w=n.min((64-upper.leading_zeros())as usize);
                self.load_rt(vm,&ks[j],bits[j] as i32);
                vm.cuccaro_zero_slice_add(&pool[..w],&acc[..w],pool[n],k,w);
                self.load_rt(vm,&ks[j],bits[j] as i32);
            }
        }
        if runtime{
            let c=self.pop1();
            assert!(!c.neg);
            self.load_rt(vm,&c,-1);
            let w=n.min((64-(start+bound+(l-1)as u64).leading_zeros())as usize);
            vm.cuccaro_zero_slice_add(&pool[..w],&acc[..w],pool[n],k,w);
            self.load_rt(vm,&c,-1);
        }
        let origin=if centered{(1<<k)-(l+1)/2}else{0};
        vm.finish_divide(&acc,k,l,&pool[..n],pool[n],false,origin,due);
        if acc[k-1]!=a.r[k-1]{vm.swap(acc[k-1],a.r[k-1]);}
        let r=a.r[..k].to_vec();
        // Signed nu feeds products and residue-weighted bit sums.
        // Zero may be represented by l here. Folding l for a square
        // gives address zero and its odd cube is represented by l.
        if a.sig{
            if m6b_wl_on() && matches!(a.r.len(),104..=116|124|125|127|128|129|131|132) && matches!(form.k0, Cst::None | Cst::PreAdd(_)){
                vm.negate_factor(&r,self.sigma as u16,l,&self.scr,self.c0);
            }else{self.cond_neg(vm,&r);}
        }
        if !runtime{self.k0(vm,&r,form.k0);}
        r
    }

    // For x in [0,l), x - (l+1)/2 ranges from -(l+1)/2 to
    // (l-3)/2. A negative word is complemented on the low digits.
    // The resulting address j represents +/- ((l+1)/2+j) mod l.
    // This is the last read before inverse playback.
    fn centered_power(&self,vm:&mut Vm,t:&[u16],x:&[u16],cube:bool,neg:bool,bias:u32){
        let k=self.k;
        let mut work=[&self.scr[..], &[self.c0,self.ext,self.f]].concat();
        for &q in self.free.iter().chain(&self.lk).chain(&self.scrx) {
            if !work.contains(&q) && !x.contains(&q) && !t.contains(&q){work.push(q);}
        }
        let sign=x[k-1];
        let addr=&x[..k-1];
        vm.fan(sign,addr);
        // At x=0 the sign bit is one. Choose the base cube
        // with reversed polarity, correcting only nonzero inputs.
        let factor=if cube && !neg {self.l-1}else{1};
        vm.poly_origin(addr,t,&work,self.l,cube,factor,bias,(self.l+1)/2);
        if cube{
            vm.x(sign);vm.fan(sign,t);
            let first=(self.l+1).trailing_zeros()as usize;
            let load=|v:&mut Vm|{
                for i in first..k{if (self.l+1)>>i&1!=0{v.cx(sign,self.scr[i]);}}
            };
            load(vm);
            if first<k{vm.add_z0(&self.scr[first..k],&t[first..],self.c0);}
            load(vm);vm.x(sign);
        }
    }

    // The E1 / Fp17 emitter places h at 24. Keep the low 20 slots
    // clear for injection. After the linear forms, lk and the tail
    // of scrx can store a final operand through inverse playback.
    fn resident_prime(&mut self, vm: &mut Vm, h: &[u16], p: &Prog) {
        let f = &p.forms;
        let k = self.k;
        // Move the a-shifts ahead of b. Fp17 had two identical copies
        // of the b residue because the old schedule rebuilt omega.
        let a = self.rtq.pop_back().unwrap();
        if p.kind == 11 { self.rtq.pop_back().unwrap(); }
        self.rtq.push_front(a);
        let keep=m6b_wl_on() && (8..=10).contains(&k) && self.l>=1<<(k-1)
            && f[0].terms.len()==1 && f[2].terms.len()==1
            && matches!(f[0].terms[0].r.len(), 124 | 125 | 127 | 128 | 129 | 131 | 132) && matches!(f[2].terms[0].r.len(), 104..=116)
            && f[0].terms[0].coef==1 && f[2].terms[0].coef==1
            && f[0].k0==Cst::None && f[2].k0==Cst::None;
        let extra=(self.free.len()+3-usize::from(p.kind==1 && keep)).saturating_sub(3*k+18).min(5);
        let nu=if keep {self.fold_form(vm,&f[0],None,6)}else{self.lin_lazy_fast(vm,&f[0])};
        let mut early=None;
        if keep {
            let z=self.offset_form(vm,&f[2],Some(&nu),6,true);
            early=Some(self.offset_form(vm,&f[1],if p.kind==1{Some(&nu)}else{None},6+extra,true));
            self.centered_power(vm,h,&z,true,true,0);
        }else{
            vm.cap_begin();
            let z = self.lin_lazy_plus_aff(vm, &f[2], &nu, p.c[0]);
            let gz = vm.cap_end();
            vm.play(&gz, false);
            self.cube_rom(vm, h, &z, true);
            self.un_blk(vm, &z, &gz);
        }

        let y = if keep {early.unwrap()}else if p.kind == 1 {
            self.lin_lazy_plus_aff(vm, &f[1], &nu, p.c[1])
        } else {
            self.lin_lazy_fast(vm, &f[1])
        };
        let t = self.alloc();
        let mut last = self.free.clone();
        last.extend(self.lk.iter().rev().copied());
        last.extend(self.scrx.iter().rev().copied());
        assert!(last.len() >= k && self.free.len()+4 >= k);
        let finish=|this:&Self,vm:&mut Vm,x:&[u16],y:&[u16]|{
            if keep {
                assert!(this.free.len()+this.lk.len()>=2*k);
                vm.signed_product(&[h,&last[k..2*k]].concat(),y,x,this.l,&this.scr,this.c0);
            }else{this.finish_product(vm,h,x,y);}
        };
        let last = &last[..k];
        if p.kind == 1 {
            if keep{self.centered_power(vm,&t,&y,false,false,1<<(k-1));}else{self.square_lut_bias(vm, &t, &y, 0);}
            self.square_factor(vm, last, &nu, 0, 7);
            if keep && self.free.len()+self.lk.len()>=2*k+11-k{
                self.last_difference(vm,&t,last,*self.free.iter().chain(self.lk.iter().rev()).nth(2*k).unwrap());
            }else{self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, &t, last, -1));}
            finish(self,vm, &nu, &t);
        } else {
            if keep{self.centered_power(vm,&t,&y,false,false,(1<<(k-1))-7);}else{self.square_lut_bias(vm, &t, &y, self.l - 7 % self.l);}
            self.cube_mode(vm,last,&nu,false,keep,None);
            finish(self,vm, last, &t);
        }
    }



    // h + x*y <= l*(l-1). Each upper carry lands on a fresh
    // digit. Leave the quotient outside the injection interval.
    // A final subtraction can leave its borrow in a private
    // slot until the enclosing prime program runs in reverse.
    fn last_difference(&self,vm:&mut Vm,h:&[u16],y:&[u16],flag:u16){
        vm.sub(y,h,self.c0,-1,flag as i32);
        let load=|v:&mut Vm|{for i in 0..self.k{
            if self.l>>i&1!=0{v.cx(flag,self.scr[i]);}
        }};
        load(vm);vm.add_z0(&self.scr[..self.k],h,self.c0);load(vm);
    }

    fn wide_product(&self,vm:&mut Vm,h:&[u16],x:&[u16],y:&[u16],upper:&[u16]){
        let k=self.k;
        let acc=[h,upper].concat();
        vm.prefix_product(&acc,x,y,self.scr[0],self.c0);
        vm.scan_divide(&acc,k,self.l,&self.scr,self.c0);
    }

    /// Exact `0-Hmr` `627 Q` residue program (`WS-02`); falls back bit-for-bit to `prog` when `!WS02_RNS_ENABLED`.
    pub fn prog_627(&mut self, vm: &mut Vm, h: &[u16], p: &Prog) {
        self.prog_tail(vm,h,p,false);
    }

    /// Tight-pool `Scan I'` linear RNS kernel (`47` total clean wires: `c0,f,ext,scr[11],lk[3],scrx[6],h[k],free[24-k]`):
    /// computes `h += t1 * ((b - m_0)^2 - (a + u)^3 - 7) mod l` with `offset_form` + `centered_power` + `scan_divide` + `finish_product`!
    /// Forms: `f[0] = b - m_0` (`coef = l-1`, `k0 = Rt`), `f[1] = a + u` (`coef = 1`, `k0 = Rt`), `f[2] = t1_keep` (`20` bits).
    /// Leaves `sp[0..14]` (`c0, f, ext, scr[11]`) completely clean `|0>` for `prime_inject`.
    pub fn prog_ip_linear(&mut self, vm: &mut Vm, h: &[u16], f: &[Form]) {
        self.prog_ip_linear_slots(vm, h, f, 6);
    }
    pub fn prog_ip_linear_slots(&mut self, vm: &mut Vm, h: &[u16], f: &[Form], slots: usize) {
        assert_eq!(f.len(), 3);
        assert_eq!(h.len(), self.k);
        let need_free = 2 * slots + 1 + usize::from(self.k == 10);
        assert!(slots >= 2 && self.free.len() >= need_free, "prog_ip_linear_slots(slots={slots}) needs >= {need_free} free wires, got {}", self.free.len());
        // 1. Fold (b - m_0) and (a + u) in-place (centered) + reduce t1_keep in-place via scan_divide!
        let om = self.offset_form(vm, &f[0], None, slots, true);
        let mu = self.offset_form(vm, &f[1], None, slots, true);
        let pad = self.free.pop().unwrap();
        let mut t1_acc = f[2].terms[0].r.clone();
        t1_acc.push(pad);
        vm.scan_divide(&t1_acc, self.k, self.l, &self.scr, self.c0);
        let t1_m = &t1_acc[..self.k];

        // 2. Claim d[k] from remaining (free ++ lk ++ scrx), then clear them so centered_power uses only scr+c0+f+ext (14 wires)!
        let d = self.final_operand(9);
        self.free.clear();
        self.lk.clear();
        self.scrx.clear();

        // 3. d = ((b - m_0)^2 - 7) mod l
        self.centered_power(vm, &d, &om, false, false, self.l - (7 % self.l));

        // 4. d -= (a + u)^3 mod l using h (currently |0>) for centered cube, then uncompute h -> |0>
        vm.cap_begin();
        self.centered_power(vm, h, &mu, true, false, 0);
        let gc3 = vm.cap_end();
        vm.play(&gc3, false);
        self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, &d, h, -1));
        vm.play(&gc3, true);

        // 5. h += t1_m * d mod l (d left scaled; enclosing prime_play(..., true) uncomputes everything!)
        self.finish_product(vm, h, t1_m, &d);
    }
    pub fn prog_tail(&mut self, vm: &mut Vm, h: &[u16], p: &Prog, tail: bool) {
        if !WS02_RNS_ENABLED {
            self.prog(vm, h, p);
            return;
        }
        let q618_cliffs = DEV_RNS_Q618_CLIFFS.load(std::sync::atomic::Ordering::Relaxed) != 0;
        let min_free_1_11 = if q618_cliffs { 45usize } else { 47usize };
        let min_free_0 = if q618_cliffs { 3 * self.k + 20 } else { 57usize };
        let min_free_2 = if q618_cliffs { 4 * self.k + 6 } else { 49usize };
        let f = &p.forms; let c = &p.c; let seven = Cst::Num(7);
        match p.kind {
            1 | 11 if self.free.len() >= min_free_1_11 && self.scrx.len() == 7 && self.lk.len() == 3
                && (8..=10).contains(&self.k) => self.resident_prime(vm, h, p),
            0 if tail && (8..=10).contains(&self.k) && self.l>=1<<(self.k-1)
                && self.free.len()>=min_free_0 && self.scrx.len()==6 && self.lk.len()==3
                && f.len()==3 && f.iter().all(|a|a.terms.len()==1 && a.terms[0].coef==1)
                && matches!(f[0].terms[0].r.len(), 124 | 125 | 127 | 128)
                && (matches!(f[1].terms[0].r.len(), 237 | 238) || (q618_cliffs && f[1].terms[0].r.len() == 236))
                && matches!(f[2].terms[0].r.len(), 128 | 129 | 131 | 132) => {
                // All three low input words remain available until the inverse.
                let spare=(self.free.len()-3*self.k-20).min(7);
                let nu=self.fold_form(vm,&f[0],None,7+spare/3);
                let om=self.offset_form(vm,&f[1],None,7+spare-spare/3,true);
                let z=self.offset_form(vm,&f[2],Some(&nu),6,true);
                self.centered_power(vm,h,&z,true,true,0);
                let v3=self.alloc();
                self.cube_mode(vm,&v3,&nu,false,true,None);
                let t=self.alloc();
                self.centered_power(vm,&t,&om,false,false,(1<<(self.k-1))-7);
                vm.signed_product(&[h,&self.free[..self.k]].concat(),&t,&v3,self.l,&self.scr,self.c0);
            }
            3 if tail && (9..=10).contains(&self.k) && self.free.len()>=39 && self.scrx.len()==6
                && self.l>=456 && f.len()==2 && f.iter().all(|a|a.terms.len()==1 && a.terms[0].coef==1)
                && (matches!(f[0].terms[0].r.len(), 237 | 238) || (q618_cliffs && f[0].terms[0].r.len() == 236)) && f[1].terms[0].r.len()==256 => {
                let spare=(self.free.len()-2*self.k-4-14).min(10);
                let lam=self.fold_form(vm,&f[0],None,7+spare/2);
                let mu=self.fold_form(vm,&f[1],None,7+spare-spare/2);
                let t=self.alloc();
                self.square_lut_bias(vm,&t,&lam,1<<(self.k-1));
                self.addc(vm,&t,c[0],true);
                if self.free.len()>self.k+4{
                    let flag=self.free.pop().unwrap();
                    self.last_difference(vm,&t,&mu,flag);
                }else{self.rev(vm,&|r:&mut Rns,vm:&mut Vm|r.add_reg(vm,&t,&mu,-1));}
                // Start h with the affine term so its quotient stays outside injection.
                self.free.splice(0..0,h.iter().copied());
                let (start,_)=self.mk_aff_lazy(vm,&lam,c[1],c[2]);
                assert_eq!(start,h);
                vm.signed_product(&[h,&self.free[..self.k]].concat(),&t,&mu,self.l,&self.scr,self.c0);
            }
            0 if tail && self.k <= 10 && self.free.len() >= 58 && self.lk.len() == 3
                && self.scrx.len() == 6 => {
                // B. Keep the four inputs across injection, plus the
                // scaled last factor in the upper workspace.
                let nu = self.lin_lazy_fast(vm, &f[0]);
                let om = self.lin_lazy_fast(vm, &f[1]);
                let z = self.lin_lazy_plus_aff(vm, &f[2], &nu, c[0]);
                self.cube_rom(vm, h, &z, true);
                let v3 = self.alloc();
                self.cube_rom(vm, &v3, &nu, false);
                let t = self.final_operand(9);
                self.square_lut_bias(vm, &t, &om, self.l - 7 % self.l);
                self.finish_product(vm, h, &v3, &t);
            }
            0 => {
                // B: v^3 ((w + b)^2 - 7) - (r + a v)^3
                let nu = self.lin_lazy_fast(vm, &f[0]);
                let v3 = self.alloc();
                self.cube_rom(vm, &v3, &nu, false);
                let om = self.lin_lazy_fast(vm, &f[1]);
                let sub7 = |r: &mut Rns, vm: &mut Vm, t: &[u16]| r.addc(vm, t, seven, true);
                let (t1, gt1) = self.mk_sq_fast(vm, &om, 0, true, Some(&sub7));
                self.mul_to(vm, h, &v3, &t1);
                self.un_blk(vm, &t1, &gt1);
                let z = self.lin_lazy_plus_aff(vm, &f[2], &nu, c[0]);
                if self.free.len() >= self.k {
                    let z3 = self.alloc();
                    self.cube_rom(vm, &z3, &z, false);
                    self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, h, &z3, -1));
                } else {
                    let take_f = self.free.len().min(self.k);
                    let mut z3: R = self.free.drain(0..take_f).collect();
                    let rem1 = self.k - take_f;
                    let take_sx = self.scrx.len().min(rem1);
                    z3.extend_from_slice(&self.scrx[..take_sx]);
                    let rem2 = rem1 - take_sx;
                    assert!(rem2 <= self.lk.len(), "kind=0 z3 lk");
                    z3.extend_from_slice(&self.lk[..rem2]);
                    vm.cap_begin();
                    self.cube_rom(vm, &z3, &z, false);
                    let gz3 = vm.cap_end();
                    vm.play(&gz3, false);
                    self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, h, &z3, -1));
                    vm.play(&gz3, true);
                    self.free.splice(0..0, z3[..take_f].iter().copied());
                }
            }
            1 => {
                // E1ScanD_626: v ((Y + b v)^2 - 7 v^2) - (r_0 + a v)^3 (0 Hmr, peak free <= 42!)
                let nu = self.lin_lazy_fast(vm, &f[0]);
                // Allocate `t` BEFORE capturing `gy1` so `gy1`'s `with_anf` NEVER aliases `t`!
                let t = self.alloc();
                vm.cap_begin();
                let y1 = self.lin_lazy_plus_aff(vm, &f[1], &nu, c[1]);
                let gy1 = vm.cap_end();
                vm.play(&gy1, false);
                self.square_lut_bias(vm, &t, &y1, 0);
                vm.play(&gy1, true);
                self.release(&y1);
                // Now subtract `7 * nu^2` from `t`:
                let v2 = self.alloc();
                self.square_lut_bias(vm, &v2, &nu, 0);
                self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.acc_aff(vm, &t, &v2, seven));
                self.square_lut_bias(vm, &v2, &nu, 0);
                self.release(&v2);
                // Accumulate `h = nu * t`, then uncompute `t`:
                self.mul_to(vm, h, &nu, &t);
                let v2b = self.alloc();
                self.square_lut_bias(vm, &v2b, &nu, 0);
                self.acc_aff(vm, &t, &v2b, seven);
                self.square_lut_bias(vm, &v2b, &nu, 0);
                self.release(&v2b);
                vm.play(&gy1, false);
                self.square_lut_bias(vm, &t, &y1, 0);
                vm.play(&gy1, true);
                self.release(&t);
                // Now only `nu` (`15`) is live -> `z` (`16`) + `z3` (`10`) = `41` peak!
                let z = self.lin_lazy_plus_aff(vm, &f[2], &nu, c[0]);
                let z3 = self.alloc();
                self.cube_rom(vm, &z3, &z, false);
                self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, h, &z3, -1));
            }
            11 => {
                // Fp17_626: v^3 ((b - m)^2 - 7) - (r_0 + a v)^3 (0 Hmr, peak free <= 42!)
                let t1 = self.alloc();
                vm.cap_begin();
                let om = self.lin_lazy_fast(vm, &f[1]);
                let gom = vm.cap_end();
                vm.play(&gom, false);
                self.square_lut_bias(vm, &t1, &om, self.l - (7 % self.l));
                vm.play(&gom, true);
                self.release(&om);
                // Now only `t1` (`10`) is live! Compute `nu` (`15`) + `v3` (`10`), multiply into `h`, uncompute `v3`, then uncompute `t1`!
                let nu = self.lin_lazy_fast(vm, &f[0]);
                let v3 = self.alloc();
                self.cube_rom(vm, &v3, &nu, false);
                self.mul_to(vm, h, &v3, &t1);
                self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.cube_rom(vm, &v3, &nu, false));
                self.release(&v3);
                vm.cap_begin();
                let om2 = self.lin_lazy_fast(vm, &f[1]);
                let gom2 = vm.cap_end();
                vm.play(&gom2, false);
                self.square_lut_bias(vm, &t1, &om2, self.l - (7 % self.l));
                vm.play(&gom2, true);
                self.release(&om2);
                self.release(&t1);
                // Now only `nu` (`15`) is live -> `z` (`16`) + `z3` (`10`) = `41` peak!
                let z = self.lin_lazy_plus_aff(vm, &f[2], &nu, c[0]);
                let z3 = self.alloc();
                self.cube_rom(vm, &z3, &z, false);
                self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, h, &z3, -1));
            }
            2 if m6b_wl_on() && tail && (9..=10).contains(&self.k) && self.free.len()>=min_free_2 && self.l>=456
                && f.len()==3 && f.iter().enumerate().all(|(i,a)|a.terms.len()==1 && a.terms[0].coef==1 && (a.k0==Cst::None || ((i==0 || i==1) && matches!(a.k0, Cst::PreAdd(_)))))
                && (matches!((f[0].terms[0].r.len(),f[1].terms[0].r.len(),f[2].terms[0].r.len()),
                         (237|238,124|125|127|128,128|129|131|132)|(256,104..=116,124|125|127|128|129|131|132))
                    || (q618_cliffs && matches!((f[0].terms[0].r.len(),f[1].terms[0].r.len(),f[2].terms[0].r.len()),
                         (236,124|125|127|128,128|129|131|132)))) => {
                // Reclaim the affine register after the shared division.
                let k=self.k;
                let count=self.free.len()+self.lk.len()+5-(4*k+5);
                let a=(count-4).min(6);
                let b=((count-a)/2).min(5);
                let d=(count-a-b).min(5);
                let lam=self.fold_form(vm,&f[0],None,a);
                let nu=self.fold_form(vm,&f[1],None,b);
                let rho=self.fold_form(vm,&f[2],None,d);
                let (t2,clear)=self.mk_aff_center(vm,&lam,c[1],c[2],true);
                // nu * (nu*t2 + rho*t1) - rho^2
                self.rtq.pop_front().unwrap();
                self.rtq.pop_front().unwrap();
                let t1=self.alloc();
                self.free.extend_from_slice(h);
                self.square_lut_bias(vm,&t1,&lam,1<<(k-1));
                self.free.truncate(self.free.len()-k);
                self.addc(vm,&t1,c[0],true);
                // Delay the negative square. The high dot quotient
                // can now use H until the affine register is released.
                let slots=[&self.free[..],&self.lk[..],&self.scrx[5..],&h[..4]].concat();
                let sum=&slots[..2*k+1];
                assert!(!sum[..k].iter().any(|q|h.contains(q)));
                vm.offset_dot(sum,&t2,&nu,&t1,&rho,self.l,&self.scr,self.c0);
                vm.play(&clear,true);
                for (i,&q) in h[..4].iter().enumerate(){
                    if sum.contains(&q){vm.swap(q,self.gar[&t2[0]][i]);}
                }
                let hold=std::mem::replace(&mut self.free,t2.clone());
                let lk=std::mem::take(&mut self.lk);
                let sx=self.scrx.split_off(5);
                self.square_mode(vm,h,&rho,0,self.l-1,true);
                self.scrx.extend(sx);self.lk=lk;self.free=hold;
                vm.signed_product(&[h,&t2[..]].concat(),&sum[..k],&nu,self.l,&self.scr,self.c0);
            }
            2 => {
                // B': v^2 (c2 L - c3) + rho (v (L^2 - c1) - rho)
                let lam = self.lin_lazy_fast(vm, &f[0]);
                let nu = self.lin_lazy_fast(vm, &f[1]);
                let (c1, c2, c3) = (c[0], c[1], c[2]);
                let short = tail && self.k == 10 && self.scrx.len() == 6 && self.lk.len() == 3
                    && self.free.len() >= 2*self.k;
                if short || self.free.len() >= 2 * self.k + 4 {
                    let (t2, gt2) = self.mk_aff_lazy(vm, &lam, c2, c3);
                    let v2 = self.final_operand(4);
                    self.square_lut_bias(vm, &v2, &nu, 0);
                    self.mul_to(vm, h, &v2, &t2);
                    self.square_lut_bias(vm, &v2, &nu, 0);
                    self.un_blk(vm, &t2, &gt2);
                    // Discard the duplicate (c2, c3) entries pushed by caller for the legacy uncompute path.
                    let _ = self.rtq.pop_front().expect("kind=2 dup c2");
                    let _ = self.rtq.pop_front().expect("kind=2 dup c3");
                } else {
                    let t2f = |r: &mut Rns, vm: &mut Vm, t: &[u16]| { r.acc_aff(vm, t, &lam, c2); r.addc(vm, t, c3, true); };
                    let t2 = self.mk(vm, &t2f);
                    let v2 = self.alloc();
                    self.square_lut_bias(vm, &v2, &nu, 0);
                    self.mul_to(vm, h, &v2, &t2);
                    self.square_lut_bias(vm, &v2, &nu, 0);
                    self.release(&v2);
                    self.un(vm, &t2, &t2f);
                }
                let t1 = self.alloc();
                vm.cap_begin();
                self.square_lut_bias(vm, &t1, &lam, 0);
                self.addc(vm, &t1, c1, true);
                let gt1 = vm.cap_end();
                vm.play(&gt1, false);
                let p1 = self.alloc();
                self.mul_to(vm, &p1, &nu, &t1);
                vm.play(&gt1, true);
                self.release(&t1);
                let rho = if short && !f[2].lazy { self.final_rho(vm, &f[2]) } else if f[2].lazy { self.lin_lazy_fast(vm, &f[2]) } else { self.lin(vm, &f[2], None) };
                self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, &p1, &rho, -1));
                self.finish_product(vm, h, &rho, &p1);
            }
            3 => {
                // I: u (L^2 - c1 - u) + c2 L - c3 (h is |0> during lam/t/mu, so loan h to lk for with_anf!)
                let lam = self.lin_lazy_fast(vm, &f[0]);
                let t = self.alloc();
                self.square_lut_bias(vm, &t, &lam, 0);
                self.addc(vm, &t, c[0], true);
                // I reverse. Loan the last lookup slots to the
                // quotient, using h instead for the folded lookup.
                let need = (self.k + 6).saturating_sub(self.free.len());
                let loan = tail && !f[1].lazy && self.k == 10 && need <= self.lk.len()
                    && self.scrx.len() >= 6;
                if loan {
                    for _ in 0..need { self.free.push(self.lk.pop().unwrap()); }
                }
                let lk_save = self.lk.len();
                self.lk.extend_from_slice(h);
                let mu = if f[1].lazy || loan { self.lin_lazy_fast(vm, &f[1]) } else { self.lin(vm, &f[1], None) };
                self.lk.truncate(lk_save);
                self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, &t, &mu, -1));
                self.mul_to(vm, h, &mu, &t);
                self.acc_aff(vm, h, &lam, c[1]);
                self.addc(vm, h, c[2], true);
            }
            4 if tail && self.k == 10 && self.free.len() >= 37 && self.lk.len() == 3
                && self.scrx.len() == 6 => {
                // I-prime. The last cube remains live until the inverse.
                let spare=(self.free.len()-self.k-14).min(12);
                let om = self.offset_form(vm,&f[0],None,7+spare/2,true);
                let mu = self.offset_form(vm,&f[1],None,7+spare-spare/2,true);
                self.centered_power(vm,h,&om,false,false,self.l-7%self.l);
                let m3 = self.final_operand(5);
                self.centered_power(vm,&m3,&mu,true,false,0);
                if self.free.len()>self.k{
                    self.last_difference(vm,h,&m3,self.free[self.k]);
                }else{self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, h, &m3, -1));}
            }
            4 => {
                // I': (w + b)^2 - (u + a)^3 - 7
                let om = self.lin_lazy_fast(vm, &f[0]);
                self.square_lut_bias(vm, h, &om, self.l - (7 % self.l));
                let mu = self.lin_lazy_fast(vm, &f[1]);
                if self.free.len() >= self.k {
                    let m3 = self.alloc();
                    self.cube_rom(vm, &m3, &mu, false);
                    self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, h, &m3, -1));
                } else {
                    let take_f = self.free.len().min(self.k);
                    let mut m3: R = self.free.drain(0..take_f).collect();
                    let rem = self.k - take_f;
                    assert!(rem <= self.scrx.len(), "kind=4 m3 scrx");
                    m3.extend_from_slice(&self.scrx[..rem]);
                    vm.cap_begin();
                    self.cube_rom(vm, &m3, &mu, false);
                    let gm3 = vm.cap_end();
                    vm.play(&gm3, false);
                    self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, h, &m3, -1));
                    vm.play(&gm3, true);
                    self.free.splice(0..0, m3[..take_f].iter().copied());
                }
            }
            5 if tail && (9..=10).contains(&self.k) && self.l>=1<<(self.k-1)
                && self.free.len()>=self.k+4 && self.lk.is_empty()
                && f.len()==2 && f.iter().all(|a|a.terms.len()==1 && a.terms[0].coef==1)
                && (matches!(f[0].terms[0].r.len(), 125 | 127 | 128) || (q618_cliffs && f[0].terms[0].r.len() == 124))
                && (matches!(f[1].terms[0].r.len(), 237 | 238) || (q618_cliffs && f[1].terms[0].r.len() == 236)) => {
                let nu=self.seed_input(vm,h,&f[0]);
                let om=self.seed_input(vm,h,&f[1]);
                let c3=self.alloc();
                assert!(f[0].k0==Cst::None);
                let sig=f[0].terms[0].sig.then_some(self.sigma as u16);
                self.cube_mode(vm,&c3,&nu,false,true,sig);
                let mut slots=[&self.free[..],&self.scrx[..]].concat();
                if self.k==10 {slots.push(self.scr[self.k]);}
                if slots.len()>=self.k {self.wide_product(vm,h,&c3,&om,&slots[..self.k]);}
                else {self.mul_to(vm,h,&c3,&om);}
            }
            5 => {
                // Scan B V-RNS: v^3 * (w0 + 2^255 + b).
                // 128 input bits need 32 four-bit windows, hence only five
                // quotient lanes. The remaining five free lanes cover
                // either the folded table or the fallback lookup.
                vm.cap_begin();
                let lk_save_nu = self.lk.len();
                let tight = !f[0].lazy && self.k == 10 && self.m == 4
                    && self.scrx.len() == 5 && self.free.len() >= self.k + 10
                    && f[0].terms.len() == 1
                    && (matches!(f[0].terms[0].r.len(), 125 | 127 | 128) || (q618_cliffs && f[0].terms[0].r.len() == 124));
                if !tight && !f[0].lazy && self.lk.len() + self.free.len().saturating_sub(self.k) < 11 && !self.scrx.is_empty() {
                    let need = (11 - (self.lk.len() + self.free.len().saturating_sub(self.k))).min(self.scrx.len());
                    self.lk.extend_from_slice(&self.scrx[..need]);
                }
                let nu = if f[0].lazy || tight { self.lin_lazy_fast(vm, &f[0]) } else { self.lin(vm, &f[0], None) };
                self.lk.truncate(lk_save_nu);
                let gv = vm.cap_end();
                vm.play(&gv, false);
                self.cube_rom(vm, h, &nu, false);
                vm.play(&gv, true);
                self.release(&nu);
                let c3 = self.alloc();
                for j in 0..self.k { vm.swap(h[j], c3[j]); }
                // B velocity. h is still zero. Use it as the high
                // half of the lookup pad and the product workspace.
                // Retain the quotient past multiplication in the six
                // high scratch digits excluded from the injection.
                let k = self.k;
                if tail && (9..=10).contains(&k) && self.lk.is_empty()
                    && self.free.len() >= k && self.free.len() + k >= 20
                    && self.scrx.len() + k == 15 {
                    let r = &f[1].terms[0].r;
                    assert!(f[1].terms.len() == 1 && f[1].terms[0].coef == 1
                        && matches!(r.len(), 236 | 237 | 238) && !f[1].terms[0].sig && f[1].k0 == Cst::Rt);
                    let t = self.alloc();
                    let mut quotient = self.scrx.clone();
                    if k == 10 { quotient.push(self.scr[k]); }
                    let acc = [&t[..], &quotient].concat();
                    let wide = [&self.scr[..k], &h[..6]].concat();
                    let anc = [&h[6..], &self.free].concat();
                    let cs = self.consts(1, r.len());
                    let chunks = r.chunks(4).zip(cs.chunks(4))
                        .map(|(a,c)| (a.to_vec(), self.table(c), 0)).collect::<Vec<_>>();
                    if vm.folded_lazy(&chunks, k, self.l, &acc, &wide, self.c0, &anc, 0).is_some() {
                        vm.scan_divide(&acc,k,self.l,&self.scr,self.c0);
                        let c = self.pop1();
                        assert!(c.ids.len() <= k);
                        self.add_rt(vm, &t, &c, -1);
                        self.mul_to(vm, h, &c3, &t);
                        assert!(self.rtq.is_empty());
                        return;
                    }
                    self.release(&t);
                }
                let lk_save = self.lk.len();
                self.lk.extend_from_slice(h);
                if self.lk.len() < 11 {
                    let need = (11 - self.lk.len()).min(self.scrx.len());
                    self.lk.extend_from_slice(&self.scrx[..need]);
                }
                let om = self.lin(vm, &f[1], None);
                self.lk.truncate(lk_save);
                self.mul_to(vm, h, &c3, &om);
            }
            _ => self.prog(vm, h, p),
        }
        assert!(self.rtq.is_empty(), "unused run-time residues");
    }
}
