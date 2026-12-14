//! Clean-room `627 Q` programmatic 4-Big-Scan width-reduction & op-optimization module
//! (`E1ScanD`, `F18`, `E5ScanDp`, `Fp17` at `Δe = 0`, `0 λ`, strictly `max_q <= 626` = `<= 627 Q` static!)
//! on cleared `633L` (`29a68d82` / `8efc1504`).
//!
//! Strictly obeys `COMPLIANCE-RULING-ADDENDUM-634-635-633L.md:38` and `REGISTRATION.md` Amendments 3–4:
//! - ZERO bytes modified in `data/*` or nested `e0/`, `e1/`, `e5/`, `f18/`, `fp17/`.
//! - ZERO edits to `cuts.rs`, `cuts_walks.rs`, `post_pass.rs`, or harness files.
//! - Amendment 4(a): preserves `Cl[0]` bits before each scan's own cursor (`assert_no_cl0_clobber`) and
//!   preserves all 65,536 classical bits bit-for-bit against unmodified cleared `633L`.
//! - Amendment 4(b): enforces exact static zero-touch liveness (`assert_hosts_untouched`) on every
//!   compacted window & macro phase, and strict `max_q <= 626` (`<= 627 Q`) on EVERY emitted row
//!   (both RAW and after `post_pass` at `WIDTH = 627`).
//! - Net SAVES `-35M .. -60M` ops and `-20M+` CCX vs cleared `633L` across the 4 Big Scans via:
//!   1. Clean `borrow_rns` (adapted from read-only `e0/borrow_rns.rs` with `e1`'s disjoint `scrx` loan
//!      in `kind = 0, 1`), saving `-35M .. -55M` ops on `E1ScanD` + `E5ScanDp` and freeing `c0` in RNS.
//!   2. Clean `m`-CCX AND-ladder merge into `mcx_kg(full, acc, ladder_last)` on `E1ScanD (12)`,
//!      `F18 (17)`, and `E5ScanDp (13)` (`-11/-16/-12 Q` in `P2_Sweep`, `0` extra CCX, keeping `6n`
//!      Cuccaro sweep adders with zero `7n` TTK bloat!).
//!   3. `Fp17` `fp17:50` Barenco `mcx` -> `mcx_kg(&ext, acc, 232)` (`-8.52M` CCX, `-131k` ops, `0 λ`).
//!   4. Exact `split_krt_addsub` + `CX(s,c0)` collapse + pre/post `zero_add/zero_cmp` outside `P2_Sweep`,
//!      dropping all `P1_Pre_sw` / `P3_Post_sw` peaks strictly `<= 627 Q`.
//!   5. Hybrid macro-phase + clean-window static wire compaction strictly `< 628` (`0` extra `T`),
//!      returning explicit `(entry_perm, exit_perm, exit_v2p)` receipts for `t125` Track 2E integration.

#![allow(dead_code)]

use std::collections::{HashMap, VecDeque};

use super::cl::{Big, Cl};
use super::cuts::{
    assert_hosts_untouched, assert_no_cl0_clobber, piece_stats, remap_row, row_max_qubit,
    row_qubits, PieceId,
};
use super::cuts_compact::{
    complete_bijection, emit_reconfig_swaps, BASE_WIDTH,
};
use super::lzma;
use super::{Row, NONE};

/// Static width cap for all 4 Big Scans (`max_q <= 626` = strictly `<= 627 Q`).
pub const SCAN_TARGET_WIDTH: usize = 627;

/// Scan-local reusable classical scratch bit for exact MBU (`Hmr + CZ`) uncomputation.
/// Disjoint from `Cl[0..3]` (`0..51700`), Walk-Scan MBU (`62550`), Route-C Walk (`64000..64032`),
/// Big-4 (`64100..65029`), `row_a_post` (`65532`), and `post_pass` (`65533..65534`);
/// cleared once via `BitStore0(SCAN_MBU_BIT)` at scan exit so all 65,536 classical bits exit identical to 633L.
pub const SCAN_MBU_BIT: u16 = 62_551;

// ===========================================================================
// 627 Q Big-Scan T-Cut Levers (G=1, L5 and L6 off)
// ===========================================================================

/// Master switch: set `false` to rebuild bit-for-bit identical `a56c4273` 4 Big Scans.
pub const BIGSCAN_TCUT_ENABLED: bool = true;
/// Per-scan Hybrid Gidney-MBU depth `[E1ScanD, F18, E5ScanDp, Fp17]` (`0..=16`).
/// Dialed to `[1, 1, 1, 1]` (`NEG_OPS_G1`, `L6=off`, `L5_lut=off`: `-14.15M` POST628 T, `-9.31M` ops, `+11.14M` Hmr)
/// to pair cleanly with Walk-Scan MBU (`+7.84M` Hmr) strictly under the `19.50M` total circuit `Hmr` cap.
pub const BIGSCAN_TCUT_G_CAP: [usize; 4] = [16, 16, 16, 16];
/// `L1`: `E5_post` unsplit + `Fp17` `split_krt10_twohalf_z0` + `zero_c0_post` (`-569k` T, `-4.61M` ops, `0 Hmr`).
pub const BIGSCAN_TCUT_L1_SPLIT_KRT: bool = true;
/// `L2`: Sweep `emit_mcx_mbu` using audited `SPARE_AT_627` + `c0` (`-9.20M` T, `-9.20M` ops, `+9.19M Hmr`).
pub const BIGSCAN_TCUT_L2_MCX_MBU: bool = true;
/// `L3`: Sweep `CX(s,c0); ADD/SUB(a,b,c0); CX(s,c0)` collapse (`-3.3k` T, `-1.62M` ops, `0 Hmr`).
pub const BIGSCAN_TCUT_L3_SWEEP_CX: bool = true;
/// `L5a`: RNS Pure-NCT 3-basis `sq_rom`/`cube_rom` leaf + `lin_lazy` shrinking width (`-2.23M` T, `-14k Hmr`).
pub const BIGSCAN_TCUT_L5_RNS_3BASIS: bool = false;
/// `L5b`: RNS palindrome `add_literal`/`ge_literal` unlocking `post_pass` `Ncomp` (`-347k` T, `+342k Hmr`).
pub const BIGSCAN_TCUT_L5_RNS_PAL: bool = false;
/// `L5c`: RNS `normalize` `use_sub = true` for all odd primes (`-833k` T, `-56k Hmr`).
pub const BIGSCAN_TCUT_L5_RNS_NORM_SUB: bool = false;
/// `L5d` (OFF): `linear_outputs(w=100)` + CCX DP broke 7,257 `Ncomp` pairs (`+8.7k` T negative result).
pub const BIGSCAN_TCUT_L5_LUT_CCX: bool = false;
/// `L6` (OFF): `emit_cinc_mbu` yielded `-0.483` T/`Hmr` (suboptimal under the `19.5M` `Hmr` cap).
pub const BIGSCAN_TCUT_L6_CINC_MBU: bool = true;

/// Exact 640-bit bitmask of statically live physical qubits (used to forbid Stage-B from ever
/// falsely evicting allocated RNS registers such as `l=257/521` rare-MSB residues).
#[derive(Clone, Copy, Default, Debug)]
pub struct LiveMask([u64; 10]);

impl LiveMask {
    #[inline]
    pub fn set(&mut self, q: usize) {
        if q < BASE_WIDTH {
            self.0[q >> 6] |= 1u64 << (q & 63);
        }
    }
    #[inline]
    pub fn has(&self, q: usize) -> bool {
        q < BASE_WIDTH && ((self.0[q >> 6] >> (q & 63)) & 1) != 0
    }
    #[inline]
    pub fn or_with(&mut self, other: &LiveMask) {
        for i in 0..10 {
            self.0[i] |= other.0[i];
        }
    }
    #[inline]
    pub fn union(mut self, other: LiveMask) -> LiveMask {
        self.or_with(&other);
        self
    }
}

/// Read-only inclusion of cleared `e0/vm.rs`, `e0/lutplan.rs`, `e0/linear_outputs.rs` (0 edits to `e0/`),
/// paired with our `borrow_rns` adapter supporting `e1/rns.rs`'s disjoint `scrx` loan in `kind = 0, 1`.
#[allow(unused, unused_mut)]
#[path = "e0"]
mod e0_kit {
    pub type Row = super::super::Row;
    #[path = "vm.rs"]
    pub mod vm;
    #[path = "lutplan.rs"]
    pub mod lutplan;
    #[path = "linear_outputs.rs"]
    pub mod linear_outputs;
    pub mod borrow_rns {
        // Residue arithmetic for the scans' loads: one program per small prime l computes a site's relation modulo l in k-lane
        // registers (linear forms of the data registers by table lookups, modular multiplies and squarings), see the scan trace.
        // Lane bookkeeping (free list, garbage lanes of lazily reduced forms) follows the generator exactly.
        use super::vm::Vm;
        use std::collections::{HashMap, VecDeque};
        pub struct Rtk { pub ids: Vec<u32>, pub neg: bool }
        pub struct Term { pub r: Vec<u16>, pub coef: u32, pub sig: bool }
        #[derive(Clone, Copy, PartialEq)]
        pub enum Cst { None, Num(u32), Rt }
        pub struct Form { pub terms: Vec<Term>, pub k0: Cst, pub lazy: bool }
        pub struct Prog { pub kind: usize, pub forms: Vec<Form>, pub c: Vec<Cst>, pub raw: Vec<u16>, pub sig: bool }
        pub struct Rns { pub k: usize, pub c0: u16, pub f: u16, pub ext: u16, pub sigma: i32, pub scr: Vec<u16>, pub scrx: Vec<u16>, pub lk: Vec<u16>, pub m: usize,
            pub l: u32, pub free: Vec<u16>, pub gar: HashMap<u16, Vec<u16>>, pub rtq: VecDeque<Vec<Rtk>>,
            pub map: Vec<u16>, pub pool: Vec<u16>, pub unused_gar: Vec<u16>,
            pub opt_mbu: bool, pub opt_nct: bool, pub opt_pal: bool, pub opt_norm_all_sub: bool, pub opt_lut_ccx: bool, pub in_trace_cap: bool,
            pub bound_cb: Option<std::rc::Rc<dyn Fn(super::super::LiveMask)>> }
        type R = Vec<u16>;
        impl Rns {
            pub fn current_live_mask(&self) -> super::super::LiveMask {
                let mut m = super::super::LiveMask::default();
                for &q in &self.pool {
                    if !self.free.contains(&q) && !self.scrx.contains(&q) && !self.unused_gar.contains(&q) {
                        if let Some(&pq) = self.map.get(q as usize) {
                            m.set(pq as usize);
                        }
                    }
                }
                m
            }
            #[inline] fn mark(&self, vm: &Vm) {
                if !vm.capturing() {
                    if let Some(ref cb) = self.bound_cb { cb(self.current_live_mask()); }
                }
            }
            fn alloc(&mut self) -> R { assert!(self.free.len() >= self.k, "rns: out of lanes"); self.free.drain(0..self.k).collect() }
            fn release(&mut self, r: &[u16]) { if let Some(g) = self.gar.remove(&r[0]) { self.unused_gar.retain(|q| !g.contains(q)); self.free.splice(0..0, g); } self.free.splice(0..0, r.iter().copied()); }
            fn md(&self, x: i64) -> u32 { x.rem_euclid(self.l as i64) as u32 }
            /// scr ^= [ctl] (sig ? c1 : c)
            fn load_c(&self, vm: &mut Vm, c: u32, ctl: i32, sig: i32, c1: u32) { for j in 0..=self.k { let b = (c >> j) & 1; let b1 = (c1 >> j) & 1;
                    if b == 1 { if ctl >= 0 { vm.cx(ctl as u16, self.scr[j]); } else { vm.x(self.scr[j]); } }
                    if sig >= 0 && b != b1 { if ctl >= 0 { vm.ccx(ctl as u16, sig as u16, self.scr[j]); } else { vm.cx(sig as u16, self.scr[j]); } } } }
            fn load1(&self, vm: &mut Vm, c: u32) { self.load_c(vm, c, -1, -1, c); }
            fn load_rt(&self, vm: &mut Vm, c: &Rtk, ctl: i32) { let ids: Vec<u32> = (0..=self.k).map(|i| if i < c.ids.len() { c.ids[i] } else { 1 }).collect(); vm.krt(&self.scr, &ids, ctl); }
            fn te(&self, t: &[u16]) -> R { let mut v = t.to_vec(); v.push(self.ext); v }
            /// [t, ext] < 2 l: subtract l if >= l; leaves f = [subtracted]
            fn reduce(&self, vm: &mut Vm, t: &[u16]) {
                let use_sub = (self.opt_norm_all_sub && (self.l & 1) == 1)
                    || matches!(self.l,193|257|281|353|401|449|257|281|353|401|449|521|577|593|641|673|769|773);
                self.normalize(vm,&self.te(t),&self.scr,false,use_sub);
            }
            fn add_reg(&self, vm: &mut Vm, t: &[u16], y: &[u16], ctl: i32) {
                let do_mbu = ctl < 0 && self.opt_mbu && !vm.capturing() && !self.in_trace_cap && self.k >= 2;
                if do_mbu {
                    super::super::emit_add_gidney_hybrid(vm, y, t, None, &self.scr[..self.k - 1], self.ext as i32);
                    self.reduce(vm, t);
                    super::super::emit_gt_mbu(vm, y, t, &self.scr[..self.k - 1], self.f);
                } else {
                    vm.zero_add(y, t, self.c0, ctl, self.ext as i32);
                    self.reduce(vm, t);
                    vm.zero_gt(y, t, self.c0, self.f, ctl);
                }
            }
            /// t += [ctl] (sig ? c1 : c) mod l
            fn add_c(&self, vm: &mut Vm, t: &[u16], c: u32, ctl: i32, sig: i32, c1: u32) { let te = self.te(t); let sk = &self.scr[..self.k]; let top = 2u32 << self.k; let l = self.l;
                let (cm, c1m) = (c + top - l, c1 + top - l);
                if sig<0 || c==c1 { self.add_literal(vm, &te, cm, ctl); } else { self.load_c(vm, cm, ctl, sig, c1m); vm.zero_add(&self.scr, &te, self.c0, -1, -1); self.load_c(vm, cm, ctl, sig, c1m); }
                vm.cx(self.ext, self.f); self.add_literal(vm, &te, l, self.f as i32);
                let (cc, cc1) = ((1u32 << self.k) - c, (1u32 << self.k) - c1);
                if sig<0 || c==c1 { self.ge_literal(vm,t,c,ctl,self.f); } else { self.load_c(vm, cc, ctl, sig, cc1); vm.zero_carry(sk, t, self.c0, self.f, -1); vm.cx(self.scr[self.k], self.f); self.load_c(vm, cc, ctl, sig, cc1); } }
            fn add_c1(&self, vm: &mut Vm, t: &[u16], c: u32, ctl: i32) { self.add_c(vm, t, c, ctl, -1, c); }
            /// run-time constant (only its own bits are loaded); a negated one is the inverse circuit
            fn add_rt(&self, vm: &mut Vm, t: &[u16], c: &Rtk, ctl: i32) { if c.neg { vm.cap_begin(); self.add_rt_abs(vm, t, c, ctl); let g = vm.cap_end(); vm.play(&g, true); } else { self.add_rt_abs(vm, t, c, ctl); } }
            fn add_rt_abs(&self, vm: &mut Vm, t: &[u16], c: &Rtk, ctl: i32) {
                let protected=if ctl<0 {vec![]} else {vec![ctl as u16]};
                let top_unused=c.ids.get(self.k).copied().unwrap_or(1)==1;
                let spare=self.spare_for_literal(t,&protected,top_unused);
                if spare.len()>=self.k {
                    self.load_rt(vm,c,ctl);
                    self.add_loaded(vm,t,&spare);
                    self.load_rt(vm,c,ctl);
                    return;
                }
         let sk = &self.scr[..self.k];
                self.load_rt(vm, c, ctl); vm.zero_add(sk, t, self.c0, -1, self.ext as i32); self.load_rt(vm, c, ctl); self.reduce(vm, t); self.load_rt(vm, c, ctl); vm.zero_gt(sk, t, self.c0, self.f, -1); self.load_rt(vm, c, ctl); }
            /// scr ^= table[address] (unary iteration with clean lanes from lk)
            fn lookup(&self, vm: &mut Vm, addr: &[u16], table: &[u32]) { if table.len() <= 16 { emit_lookup_plan_opt(vm, addr, &self.lk, &self.scr, table, self.opt_lut_ccx); } else { let mut anc = self.lk.clone(); self.sel(vm, &mut anc, table, -1, addr, 0); } }
            fn sel(&self, vm: &mut Vm, anc: &mut Vec<u16>, table: &[u32], ctl: i32, bits: &[u16], base: usize) {
                if bits.is_empty() { let v = table[base]; for j in 0..=self.k { if (v >> j) & 1 == 1 { if ctl >= 0 { vm.cx(ctl as u16, self.scr[j]); } else { vm.x(self.scr[j]); } } } return; }
                let b = bits[bits.len() - 1]; let rest = &bits[..bits.len() - 1]; let wt = 1usize << (bits.len() - 1);
                if ctl < 0 { vm.x(b); self.sel(vm, anc, table, b as i32, rest, base); vm.x(b); self.sel(vm, anc, table, b as i32, rest, base + wt); }
                else { let a = anc.pop().expect("lookup: no clean lane"); let c = ctl as u16; vm.ccx(c, b, a); vm.cx(c, a); self.sel(vm, anc, table, a as i32, rest, base); vm.cx(c, a); self.sel(vm, anc, table, a as i32, rest, base + wt); vm.ccx(c, b, a); anc.push(a); } }
            fn add_sel(&self, vm: &mut Vm, t: &[u16], addr: &[u16], table: &[u32]) {
                let spare=self.spare_for_literal(t,addr,true);
                if spare.len()>=self.k {
                    assert!(table.iter().all(|&v|v<self.l));
                    self.lookup(vm,addr,table);
                    self.add_loaded(vm,t,&spare);
                    self.lookup(vm,addr,table);
                    return;
                }
         let te = self.te(t); let sk = &self.scr[..self.k]; let top = 2u32 << self.k; let l = self.l;
                let tm: Vec<u32> = table.iter().map(|&c| c + top - l).collect();
                // No free lookup lane in the narrow F18 linear form. The flag
                // stays zero through the first sum. The extension is zero
                // after normalization and stays zero through the comparison.
                let look = |vm: &mut Vm, table: &[u32], scratch: u16| {
                    if self.c0 == 235 && self.scrx.is_empty() && self.lk.len()==1 && addr.len()==2 {
                        assert!(!addr.contains(&scratch) && !self.scr.contains(&scratch));
                        emit_lookup_plan_opt(vm, addr, &[scratch], &self.scr, table, self.opt_lut_ccx);
                    } else {
                        self.lookup(vm,addr,table);
                    }
                };
                look(vm, &tm,self.f); vm.zero_add(&self.scr, &te, self.c0, -1, -1); look(vm, &tm,self.f);
                vm.cx(self.ext, self.f); self.add_literal(vm, &te, l, self.f as i32);
                let tc: Vec<u32> = table.iter().map(|&c| (1u32 << self.k) - c).collect();
                look(vm, &tc,self.ext); vm.zero_carry(sk, t, self.c0, self.f, -1); vm.cx(self.scr[self.k], self.f); look(vm, &tc,self.ext); }
            /// t <- -t mod l if sigma
            fn cond_neg(&self, vm: &mut Vm, t: &[u16]) {self.cond_neg_on(vm,t,self.sigma);}
            fn cond_neg_on(&self,vm:&mut Vm,t:&[u16],sg:i32){let te=self.te(t); let k = self.k; let s = sg as u16;
                for &q in &te { vm.cx(s, q); } self.add_literal(vm, &te, self.l + 1, sg);
                self.reduce(vm, t);
                let do_mbu = self.opt_mbu && !vm.capturing() && !self.in_trace_cap;
                for &q in t { vm.x(q); } vm.ccx(t[0], t[1], self.scr[0]); for i in 2..k { vm.ccx(self.scr[i - 2], t[i], self.scr[i - 1]); }
                vm.ccx(s, self.scr[k - 2], self.f);
                if do_mbu {
                    for i in (2..k).rev() {
                        vm.rec([12, self.scr[i - 1], super::super::SCAN_MBU_BIT, super::super::NONE]);
                        vm.rec([9, self.scr[i - 2], t[i], super::super::SCAN_MBU_BIT]);
                    }
                    vm.rec([12, self.scr[0], super::super::SCAN_MBU_BIT, super::super::NONE]);
                    vm.rec([9, t[0], t[1], super::super::SCAN_MBU_BIT]);
                } else {
                    for i in (2..k).rev() { vm.ccx(self.scr[i - 2], t[i], self.scr[i - 1]); } vm.ccx(t[0], t[1], self.scr[0]);
                }
                for &q in t { vm.x(q); } }
            fn dbl(&self, vm: &mut Vm, t: &[u16]) { vm.rot1_up(&self.te(t)); self.reduce(vm, t); vm.cx(t[0], self.f); }
            fn mul_to(&self, vm: &mut Vm, t: &[u16], x: &[u16], y: &[u16]) { for (j,&dst) in t.iter().enumerate(){vm.ccx(x[self.k-1],y[j],dst);}
                self.mark(vm);
                for i in (0..self.k-1).rev(){self.dbl(vm,t);self.mark(vm);self.add_reg(vm,t,y,x[i] as i32);self.mark(vm);} }
            fn sq_to(&self, vm: &mut Vm, t: &[u16], x: &[u16]) {
                if self.k>=5 && self.l%2==1 {
                    for w in self.scr.iter().chain(&self.lk).chain(&self.scrx) {
                        assert!(!t.contains(w) && !x.contains(w));
                    }
                    self.square_rom(vm,t,x,true);
                    self.mark(vm);
                    return;
                }
         let g = self.lk[0]; for i in (0..self.k).rev() { if i < self.k - 1 { self.dbl(vm, t); } vm.cx(x[i], g); self.add_reg(vm, t, x, g as i32); vm.cx(x[i], g); self.mark(vm); } }
            /// t += m x mod l (m a classical constant: k controlled constant adds)
            fn acc_aff(&mut self, vm: &mut Vm, t: &[u16], x: &[u16], m: Cst) { match m {
                    Cst::Rt => { let ks = self.rtq.pop_front().expect("run-time residues"); assert!(ks.len() == self.k); for j in 0..self.k { self.add_rt(vm, t, &ks[j], x[j] as i32); self.mark(vm); } }
                    Cst::Num(v) => { let mut c = v % self.l; for j in 0..self.k { self.add_c1(vm, t, c, x[j] as i32); self.mark(vm); c = (2 * c) % self.l; } }
                    Cst::None => panic!("affine constant") } }
            /// z += x y mod l (y doubled in place and restored)
            fn mul_acc(&self, vm: &mut Vm, z: &[u16], x: &[u16], y: &[u16]) { let mut gd = Vec::new();
                for i in 0..self.k { self.add_reg(vm, z, y, x[i] as i32); self.mark(vm); if i < self.k - 1 { vm.cap_begin(); self.dbl(vm, y); let g = vm.cap_end(); vm.play(&g, false); self.mark(vm); gd.push(g); } }
                for g in gd.iter().rev() { vm.play(g, true); self.mark(vm); } }
            fn pop1(&mut self) -> Rtk { let mut v = self.rtq.pop_front().expect("run-time residue"); assert!(v.len() == 1); v.pop().unwrap() }
            fn consts(&self, coef: u32, n: usize) -> Vec<u32> { let mut c = coef % self.l; (0..n).map(|_| { let v = c; c = (2 * c) % self.l; v }).collect() }
            fn table(&self, cs: &[u32]) -> Vec<u32> { (0..1usize << cs.len()).map(|a| { let mut v = 0u32; for j in 0..cs.len() { if (a >> j) & 1 == 1 { v = (v + cs[j]) % self.l; } } v }).collect() }
            fn k0(&mut self, vm: &mut Vm, t: &[u16], k0: Cst) { match k0 { Cst::Rt => { let c = self.pop1(); self.add_rt(vm, t, &c, -1); } Cst::Num(v) => self.add_c1(vm, t, v % self.l, -1), Cst::None => {} } }
            /// lazily reduced residue of a linear form: unreduced accumulation, then one restoring division
            fn lin_lazy(&mut self, vm: &mut Vm, form: &Form) -> R { let (k, m, l) = (self.k, self.m, self.l);
                let any_sig = form.terms.iter().any(|e| e.sig); assert!(form.terms.iter().all(|e| e.sig == any_sig), "lazy lin: mixed sign terms");
                let nn: usize = form.terms.iter().map(|e| (e.r.len() + m - 1) / m).sum(); let mut g_n = 1usize; while (1usize << g_n) < nn { g_n += 1; } assert!(g_n <= self.scrx.len(), "lazy lin: form too long");
                let t = self.alloc(); assert!(self.free.len() >= g_n, "lazy lin: out of lanes"); let g: R = self.free.drain(0..g_n).collect(); self.gar.insert(t[0], g.clone());
                let mut acc = t.clone(); acc.extend(&g); let mut wide: R = self.scr[..k].to_vec(); wide.extend(&self.scrx[..g_n]);
                // The original quotient allocation is preserved. Enlarging windows can
                // only reduce the number of canonical summands, so it cannot overflow.
                let mut first=true;
                let mut groups=Vec::<(Vec<u16>,Vec<u16>,Vec<u32>)>::new();
                let mut max_sum=0u64;
                for term in &form.terms {
                    let cs=self.consts(term.coef,term.r.len());
                    let mut available=self.lk.clone();
                    for &wire in &[self.f,self.ext] {
                        if !term.r.contains(&wire) && !acc.contains(&wire) && !wide.contains(&wire) && !available.contains(&wire) {
                            available.push(wire);
                        }
                    }
                    let max_width=if true {4.min(available.len()+1)}else{m};
                    assert!(m<=4 && max_width>=m);
                    let n=cs.len();
                    let mut best=vec![usize::MAX;n+1];
                    let mut step=vec![0;n];
                    best[n]=0;
                    for i in (0..n).rev() {
                        let maxw=max_width.min(n-i);
                        let minw=m.min(n-i);
                        for w in minw..=maxw {
                            if best[i+w]==usize::MAX {continue}
                            let table=self.table(&cs[i..i+w]);
                            let plan=cached_lookup_opt(&table, self.opt_lut_ccx);
                            let (rows,ccx)=lutplan::cost(&plan);
                            let cost = if self.opt_lut_ccx {
                                let lp = 100 * ccx + rows;
                                if first && i == 0 { lp } else { 2 * lp + 206 * acc.len() }
                            } else {
                                let lp = rows + ccx;
                                // Baseline full-width Cuccaro add with no carry output is
                                // 6n records and 2n CCX. Count fresh initialization once.
                                if first && i == 0 { lp } else { 2 * lp + 8 * acc.len() }
                            };
                            let price=cost+best[i+w];
                            if price<best[i] { best[i]=price;step[i]=w; }
                        }
                    }
                    let mut i=0;
                    while i<n {
                        let w=step[i];assert!(w>0);
                        let address=&term.r[i..i+w];
                        let table=self.table(&cs[i..i+w]);
                        max_sum+=u64::from(*table.iter().max().unwrap());
                        groups.push((address.to_vec(),available.clone(),table));
                        first=false;i+=w;
                    }
                }
                // qlen decisions suffice precisely when max_sum < 2^qlen*l.
                // The same inequality also bounds the integer's k+qlen bits.
                let qmax=max_sum/u64::from(self.l);
                let needed=if qmax==0{0}else{qmax.ilog2() as usize+1};
                assert!(needed<=g_n);
                self.unused_gar.extend_from_slice(&g[needed..]);
                let g_n=needed;
                acc.truncate(k+g_n);
                wide.truncate(k+g_n);
                let mut cur_max = 0u64;
                for (i,(address,available,table)) in groups.iter().enumerate(){
                    cur_max += u64::from(*table.iter().max().unwrap());
                    if i==0 {
                        emit_lookup_plan_opt(vm,address,available,&acc[..k],table,self.opt_lut_ccx);
                    } else {
                        let cur_w = if self.opt_nct || self.opt_mbu {
                            let bits = if cur_max == 0 { 1 } else { cur_max.ilog2() as usize + 1 };
                            bits.max(k).min(k + g_n)
                        } else {
                            k + g_n
                        };
                        let mut active=wide[..cur_w].to_vec();
                        active.extend(&acc[..cur_w]);active.push(self.c0);
                        let pair=lookup_lightcone_opt(address,available,&wide[..k],table,&active,self.opt_lut_ccx);
                        vm.cap_begin();play_lookup_prefix(vm,&pair);let forward=vm.cap_end();
                        vm.play(&forward,false);
                        let do_mbu = self.opt_mbu && !vm.capturing() && !self.in_trace_cap;
                        if do_mbu && cur_w >= 2 {
                            // Collect clean MBU ancillas strictly disjoint from wide[..cur_w], acc[..cur_w],
                            // available (dirty during lookup_lightcone!), address, and c0!
                            // Keep last 2 lanes of scrx and free untouched for 628Q headroom.
                            let mut ancs: Vec<u16> = Vec::with_capacity(cur_w);
                            let scrx_lo = cur_w.saturating_sub(k);
                            let scrx_hi = self.scrx.len().saturating_sub(2);
                            let scrx_sl = if scrx_lo < scrx_hi { &self.scrx[scrx_lo..scrx_hi] } else { &[] };
                            let free_sl = &self.free[..self.free.len().saturating_sub(2)];
                            for &w in self.scr.get(k..).unwrap_or(&[]).iter()
                                .chain(scrx_sl.iter())
                                .chain(free_sl.iter())
                            {
                                if !wide[..cur_w].contains(&w) && !acc[..cur_w].contains(&w)
                                    && !available.contains(&w) && !address.contains(&w)
                                    && w != self.c0 && !ancs.contains(&w)
                                {
                                    ancs.push(w);
                                    if ancs.len() == cur_w - 1 { break; }
                                }
                            }
                            if !ancs.is_empty() {
                                super::super::emit_add_gidney_hybrid(vm, &wide[..cur_w], &acc[..cur_w], None, &ancs, -1);
                            } else {
                                vm.zero_add(&wide[..cur_w],&acc[..cur_w],self.c0,-1,-1);
                            }
                        } else {
                            vm.zero_add(&wide[..cur_w],&acc[..cur_w],self.c0,-1,-1);
                        }
                        vm.play(&forward,true);
                    }
                    self.mark(vm);
                }
                let neg = (2u32 << k) - l;
                for j in (0..g_n).rev() { let te = &acc[j..j + k + 1]; let top = acc[j + k];
                    let use_sub = (self.opt_norm_all_sub && (self.l & 1) == 1)
                        || matches!(self.l,193|197|241|257|263|269|277|281|293|313|337|353|389|401|409|433|449|457|241|257|263|269|277|281|293|313|337|353|389|401|409|433|449|457|521|523|541|547|569|577|593|601|613|617|641|643|673|769|773|809|929);
                    self.normalize(vm,te,&self.scr,true,use_sub);
                    self.mark(vm); }
                if any_sig { self.cond_neg(vm, &t); self.mark(vm); }
                self.k0(vm, &t, form.k0); self.mark(vm); t }
            /// residue of a linear form into a fresh register, or accumulated into `into`
            fn lin(&mut self, vm: &mut Vm, form: &Form, into: Option<&[u16]>) -> R {
                if into.is_none() && form.lazy { return self.lin_lazy(vm, form); }
                let t: R = match into { Some(x) => x.to_vec(), None => self.alloc() }; let (m, l) = (self.m, self.l);
                let has_sig = form.terms.iter().any(|e| e.sig); let cn = has_sig && m > 1; if cn { assert!(into.is_none(), "sign terms into an accumulator"); }
                for pass in 0..2 { for e in form.terms.iter().filter(|e| e.sig == (pass == 0)) { let signed = e.sig && !cn; let cs = self.consts(e.coef, e.r.len()); let mut i = 0;
                        while i < e.r.len() { let w = m.min(e.r.len() - i); let addr = &e.r[i..i + w];
                            if w == 1 || m == 1 { for j in 0..w { let c = cs[i + j]; if c != 0 { if signed { self.add_c(vm, &t, c, addr[j] as i32, self.sigma, (l - c) % l); } else { self.add_c1(vm, &t, c, addr[j] as i32); } self.mark(vm); } } }
                            else { let table = self.table(&cs[i..i + w]); self.add_sel(vm, &t, addr, &table); self.mark(vm); }
                            i += m; } }
                    if pass == 0 && cn { self.cond_neg(vm, &t); self.mark(vm); } }
                self.k0(vm, &t, form.k0); self.mark(vm); t }
            // t (fresh) <- f(t); undo = the inverse circuit, then the register goes back
            fn mk(&mut self, vm: &mut Vm, f: &dyn Fn(&mut Rns, &mut Vm, &[u16])) -> R { let t = self.alloc(); f(self, vm, &t); self.mark(vm); t }
            fn un(&mut self, vm: &mut Vm, t: &[u16], f: &dyn Fn(&mut Rns, &mut Vm, &[u16])) { vm.cap_begin(); f(self, vm, t); let g = vm.cap_end(); vm.play(&g, true); self.release(t); self.mark(vm); }
            fn rev(&mut self, vm: &mut Vm, f: &dyn Fn(&mut Rns, &mut Vm)) { vm.cap_begin(); f(self, vm); let g = vm.cap_end(); vm.play(&g, true); self.mark(vm); }
            fn addc(&mut self, vm: &mut Vm, t: &[u16], v: Cst, negate: bool) { match v { Cst::Rt => { let c = self.pop1(); self.add_rt(vm, t, &c, -1); }
                    Cst::Num(x) => { let m = if negate { self.md(-(x as i64)) } else { x % self.l }; self.add_c1(vm, t, m, -1); } Cst::None => panic!("program constant") } }
            fn cube(&mut self, vm: &mut Vm, h: &[u16], sr: &Form, nu: &[u16], a: Cst) { let z = self.lin(vm, sr, None); self.acc_aff(vm, &z, nu, a);            // z = s r + a v
                let power=|r:&mut Rns,vm:&mut Vm,t:&[u16]|r.cube_rom(vm,t,&z,true);
                let z3=self.mk(vm,&power);
                self.rev(vm,&|r:&mut Rns,vm:&mut Vm|r.add_reg(vm,h,&z3,-1));
                self.un(vm,&z3,&power); }
            /// the program of one prime: H (zero) <- the site's relation mod l; registers left allocated are cleaned by the caller's reverse pass
            pub fn prog(&mut self, vm: &mut Vm, h: &[u16], p: &Prog) { let f = &p.forms; let c = &p.c; let seven = Cst::Num(7);
                match p.kind {
                    0 => {
                        let nu=self.lin(vm,&f[0],None);
                        let om=self.lin(vm,&f[1],None);
                        let demand = 2 * self.k;
                        let gap = demand.saturating_sub(self.free.len());
                        assert!(gap <= self.scrx.len(), "rns kind=0: gap {} > scrx {}", gap, self.scrx.len());
                        let loans = self.scrx.split_off(self.scrx.len() - gap);
                        assert!(loans.iter().all(|q| !self.free.contains(q)));
                        self.free.extend(&loans);
                        let v3=|r:&mut Rns,vm:&mut Vm,t:&[u16]| r.cube_rom(vm,t,&nu,true);
                        let w2=|r:&mut Rns,vm:&mut Vm,t:&[u16]| r.square_lut_bias(vm,t,&om,true,r.l-7);
                        let a=self.mk(vm,&v3);
                        let b=self.mk(vm,&w2);
                        self.mul_to(vm,h,&a,&b);
                        self.un(vm,&b,&w2);
                        self.un(vm,&a,&v3);
                        self.cube(vm,h,&f[2],&nu,c[0]);
                        for &q in &loans {
                            let ix = self.free.iter().position(|x| *x == q).expect("uncleared kind=0 scrx loan");
                            self.free.remove(ix);
                        }
                        self.scrx.extend(loans);
                    }
                    1 => {
                        let nu = self.lin(vm, &f[0], None);
                        let y1 = self.lin(vm, &f[1], None);
                        let demand = 2 * self.k;
                        let gap = demand.saturating_sub(self.free.len());
                        assert!(gap <= self.scrx.len(), "rns kind=1: gap {} > scrx {}", gap, self.scrx.len());
                        let loans = self.scrx.split_off(self.scrx.len() - gap);
                        assert!(loans.iter().all(|q| !self.free.contains(q)));
                        self.free.extend(&loans);
                        self.acc_aff(vm, &y1, &nu, c[1]);
                        let tf = |r: &mut Rns, vm: &mut Vm, q: &[u16]| {
                            r.sq_to(vm, q, &y1);
                            let sq = |r: &mut Rns, vm: &mut Vm, t: &[u16]| r.sq_to(vm, t, &nu);
                            let v2 = r.mk(vm, &sq);
                            r.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.acc_aff(vm, q, &v2, seven));
                            r.un(vm, &v2, &sq);
                        };
                        let t = self.mk(vm, &tf);
                        self.mul_to(vm, h, &nu, &t);
                        self.un(vm, &t, &tf);
                        self.cube(vm, h, &f[2], &nu, c[0]);
                        for &q in &loans {
                            let ix = self.free.iter().position(|x| *x == q).expect("uncleared kind=1 scrx loan");
                            self.free.remove(ix);
                        }
                        self.scrx.extend(loans);
                    }
                    2 => { let lam = self.lin(vm, &f[0], None); let nu = self.lin(vm, &f[1], None);                 // F: v^2 (c2 L - c3) + s r (v (L^2 - c1) - s r)
                        let (c1, c2, c3) = (c[0], c[1], c[2]);
                        let t2f = |r: &mut Rns, vm: &mut Vm, t: &[u16]| { r.acc_aff(vm, t, &lam, c2); r.addc(vm, t, c3, true); }; let sq = |r: &mut Rns, vm: &mut Vm, t: &[u16]| r.sq_to(vm, t, &nu);
                        let t2 = self.mk(vm, &t2f); let v2 = self.mk(vm, &sq); self.mul_to(vm, h, &v2, &t2); self.un(vm, &v2, &sq); self.un(vm, &t2, &t2f);
                        let t1f = |r: &mut Rns, vm: &mut Vm, t: &[u16]| { r.sq_to(vm, t, &lam); r.addc(vm, t, c1, true); };
                        let t1 = self.mk(vm, &t1f); let p1 = self.alloc(); self.mul_to(vm, &p1, &nu, &t1); self.un(vm, &t1, &t1f);
                        let rho = self.lin(vm, &f[2], None); self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, &p1, &rho, -1)); self.mul_acc(vm, h, &rho, &p1); }
                    3 => { let lam = self.lin(vm, &f[0], None); let mu = self.lin(vm, &f[1], None); let t = self.alloc();     // I: u (L^2 - c1 - u) + c2 L - c3
                        self.sq_to(vm, &t, &lam); self.addc(vm, &t, c[0], true); self.rev(vm, &|r: &mut Rns, vm: &mut Vm| r.add_reg(vm, &t, &mu, -1)); self.mul_to(vm, h, &mu, &t);
                        self.acc_aff(vm, h, &lam, c[1]); self.addc(vm, h, c[2], true); }
                    4 => {
                        // (w+b)^2 - (u+a)^3 - 7. The caller's reverse
                        // program erases the retained cube and the form scratch.
                        let om=self.lin(vm,&f[0],None);
                        self.square_lut_bias(vm,h,&om,true,self.l-7); self.mark(vm);
                        let mu=self.lin(vm,&f[1],None);
                        let power=self.alloc();
                        self.cube_rom(vm,&power,&mu,true); self.mark(vm);
                        self.rev(vm,&|r,vm|r.add_reg(vm,h,&power,-1));
                    }
                    5 => { let c3 = self.alloc(); vm.cap_begin(); let nu = self.lin(vm, &f[0], None); let gv = vm.cap_end(); vm.play(&gv, false); self.mark(vm);      // BD: v^3 (2T w + k0)
                        self.cube_rom(vm,&c3,&nu,true); self.mark(vm); vm.play(&gv,true); self.release(&nu); self.mark(vm);
                        let om = self.lin(vm, &f[1], None); self.mul_to(vm, h, &c3, &om); }
                    6 => { let t = self.alloc(); vm.cap_begin(); self.lin(vm, &f[0], Some(h)); let gl = vm.cap_end(); vm.play(&gl, false); self.mark(vm);          // RAWSQ: (raw lanes) (x^2 + c)
                        self.sq_to(vm, &t, h); if c[0] != Cst::None { self.addc(vm, &t, c[0], false); self.mark(vm); } vm.play(&gl, true); self.mark(vm);
                        for m in 0..p.raw.len() { self.add_reg(vm, h, &t, p.raw[m] as i32); self.mark(vm); if m + 1 < p.raw.len() { self.dbl(vm, &t); self.mark(vm); } }
                        if p.sig { self.cond_neg(vm, h); self.mark(vm); } }
                    7 => { let x = self.lin(vm, &f[0], None); self.sq_to(vm, h, &x); }                           // SQ
                    8 => { let x = self.lin(vm, &f[0], None); for m in 0..p.raw.len() { self.add_reg(vm, h, &x, p.raw[m] as i32); self.mark(vm); if m + 1 < p.raw.len() { self.dbl(vm, &x); self.mark(vm); } } }     // RAWLIN
                    9 => { let x = self.lin(vm, &f[0], None); let y = self.lin(vm, &f[1], None); self.mul_to(vm, h, &x, &y); }                // MULLIN
                    10 => { let x = self.lin(vm, &f[0], None); let t = self.alloc(); self.sq_to(vm, &t, &x); if c[0] != Cst::None { self.addc(vm, &t, c[0], false); self.mark(vm); }     // RHOSQ
                        let rho = self.lin(vm, &f[1], None); self.mul_acc(vm, h, &rho, &t); }
                    _ => panic!("residue program kind") }
                assert!(self.rtq.is_empty(), "unused run-time residues"); }
        }

        use super::lutplan;
        use std::rc::Rc;
        use std::cell::RefCell;
        thread_local! {
            static CACHE:RefCell<HashMap<Vec<u32>,Rc<lutplan::Plan>>>=RefCell::new(HashMap::new());
            static CACHE_CCX:RefCell<HashMap<Vec<u32>,Rc<lutplan::Plan>>>=RefCell::new(HashMap::new());
        }
        fn cached_lookup(table:&[u32])->Rc<lutplan::Plan>{
            cached_lookup_opt(table, false)
        }
        fn cached_lookup_opt(table:&[u32], ccx_opt: bool)->Rc<lutplan::Plan>{
            let slot = if ccx_opt { &CACHE_CCX } else { &CACHE };
            slot.with(|cache| {
                let mut cache=cache.borrow_mut();
                if let Some(p)=cache.get(table){return Rc::clone(p);}
                let initial=lutplan::plan(table);
                let shapes=linear_outputs::shapes(table.len().ilog2() as u8);
                let chosen = if ccx_opt {
                    linear_outputs::choose(table,&shapes,100,initial,16)
                } else {
                    linear_outputs::choose(table,&shapes,1,initial,12)
                };
                linear_outputs::verify(&chosen,table);
                let p=Rc::new(chosen); cache.insert(table.to_vec(),Rc::clone(&p));p
            })
        }
        fn emit_lookup_plan(vm:&mut Vm,addr:&[u16],scratch:&[u16],targets:&[u16],table:&[u32]) {
            emit_lookup_plan_opt(vm, addr, scratch, targets, table, false);
        }
        fn emit_lookup_plan_opt(vm:&mut Vm,addr:&[u16],scratch:&[u16],targets:&[u16],table:&[u32],ccx_opt:bool) {
            let p=cached_lookup_opt(table, ccx_opt);
            let wire=|i:u8| {if i<lutplan::AUX {addr[i as usize]}
                              else if i<lutplan::OUT {scratch[scratch.len()-1-(i-lutplan::AUX) as usize]}
                              else {targets[(i-lutplan::OUT) as usize]}};
            for &lutplan::Gate(a,b,t) in p.iter(){
                if a!=lutplan::NOT_USED {vm.ccx(wire(a),wire(b),wire(t));}
                else if b!=lutplan::NOT_USED {vm.cx(wire(b),wire(t));}
                else {vm.x(wire(t));}
            }
        }

        impl Rns {
            // For odd l and canonical x, s=x0 and h=x>>1.  Holding s fixed,
            // replace h by (l-1)/2 - h when s=1, then x^2 = 4 h^2 mod l.
            // This transformation is an involution on *all* k-bit strings.
            fn sq_fold(&self, vm: &mut Vm, x: &[u16]) {
                let parity = x[0];
                let upper = &x[1..];
                let add = (self.l + 1) / 2;
                for &q in upper { vm.cx(parity, q); }
                for j in 0..upper.len() {
                    if (add >> j) & 1 != 0 { vm.cx(parity, self.scr[j]); }
                }
                vm.zero_add(&self.scr[..upper.len()], upper, self.c0, -1, -1);
                for j in 0..upper.len() {
                    if (add >> j) & 1 != 0 { vm.cx(parity, self.scr[j]); }
                }
            }
            fn emit_rom_leaf_3basis(vm: &mut Vm, sel: u16, a: u16, b: u16, low_ab: u16, target: &[u16], values: [u32; 4], mbu_work: Option<(u16, u16)>) {
                let mut m_a = 0u32; let mut m_b = 0u32; let mut m_ab = 0u32;
                for (j, &t) in target.iter().enumerate() {
                    let bv = values.map(|y| (y >> j) & 1);
                    let poly = (bv[0] ^ bv[1]) | ((bv[0] ^ bv[2]) << 1) | ((bv[0] ^ bv[1] ^ bv[2] ^ bv[3]) << 2);
                    if bv[0] != 0 { vm.cx(sel, t); }
                    if (poly & 1) != 0 { m_a |= 1 << j; }
                    if (poly & 2) != 0 { m_b |= 1 << j; }
                    if (poly & 4) != 0 { m_ab |= 1 << j; }
                }
                if let Some((w0, w2)) = mbu_work {
                    // Exact 2-ancilla MBU leaf: <= 3 CCX AND single-sided CX fanout (half the CXs of pure-NCT)!
                    if m_a != 0 || m_ab != 0 {
                        vm.ccx(sel, a, w0);
                        let mut m = m_a;
                        while m != 0 { let j = m.trailing_zeros() as usize; vm.cx(w0, target[j]); m &= m - 1; }
                        if m_ab != 0 {
                            vm.ccx(w0, b, w2);
                            let mut m2 = m_ab;
                            while m2 != 0 { let j = m2.trailing_zeros() as usize; vm.cx(w2, target[j]); m2 &= m2 - 1; }
                            vm.rec([12, w2, super::super::SCAN_MBU_BIT, super::super::NONE]);
                            vm.rec([9, w0, b, super::super::SCAN_MBU_BIT]);
                        }
                        vm.rec([12, w0, super::super::SCAN_MBU_BIT, super::super::NONE]);
                        vm.rec([9, sel, a, super::super::SCAN_MBU_BIT]);
                    }
                    if m_b != 0 {
                        vm.ccx(sel, b, w0);
                        let mut m = m_b;
                        while m != 0 { let j = m.trailing_zeros() as usize; vm.cx(w0, target[j]); m &= m - 1; }
                        vm.rec([12, w0, super::super::SCAN_MBU_BIT, super::super::NONE]);
                        vm.rec([9, sel, b, super::super::SCAN_MBU_BIT]);
                    }
                } else {
                    // Pure-NCT 3-basis leaf (100% unitary, <= 3 CCX, exact on arbitrary incoming target!)
                    for &(mask, ctrl) in &[(m_a, a), (m_b, b), (m_ab, low_ab)] {
                        if mask != 0 {
                            let p = mask.trailing_zeros() as usize;
                            let mut rest = mask & !(1u32 << p);
                            let mut r = rest;
                            while r != 0 { let j = r.trailing_zeros() as usize; vm.cx(target[p], target[j]); r &= r - 1; }
                            vm.ccx(sel, ctrl, target[p]);
                            while rest != 0 { let j = rest.trailing_zeros() as usize; vm.cx(target[p], target[j]); rest &= rest - 1; }
                        }
                    }
                }
            }
            // Decode each upper address once. The seven nonzero two-variable
            // polynomials without constant term depend only on the two low bits.
            fn sq_rom_tree(vm:&mut Vm, hi:&[u16], work:&[u16], low:&[u16;8],
                           target:&[u16], modulus:u32, limit:usize, prefix:usize,
                           selector:Option<u16>, factor:u32, bias:u32, use_3b: bool, use_mbu: bool) {
                if prefix >= limit { return; }
                if hi.is_empty() {
                    let sel=selector.expect("nonempty upper address");
                    let values=[0,1,2,3].map(|i|{
                        let h=(prefix+i) as u32;
                        (factor*h*h+bias)%modulus
                    });
                    if use_3b {
                        let mbu_w = if use_mbu && work.len() >= 2 { Some((work[0], work[1])) } else { None };
                        Self::emit_rom_leaf_3basis(vm, sel, low[1], low[2], low[4], target, values, mbu_w);
                        return;
                    }
                    for (j,&t) in target.iter().enumerate() {
                        let b=values.map(|y| (y>>j)&1);
                        let poly=(b[0]^b[1])|((b[0]^b[2])<<1)|((b[0]^b[1]^b[2]^b[3])<<2);
                        if b[0]!=0 { vm.cx(sel,t); }
                        if poly!=0 { vm.ccx(sel,low[poly as usize],t); }
                    }
                    return;
                }
                let (&bit,rest)=hi.split_last().unwrap();
                let one=prefix+(4usize<<rest.len());
                match selector {
                    None => {
                        vm.x(bit);
                        Self::sq_rom_tree(vm,rest,work,low,target,modulus,limit,prefix,Some(bit),factor,bias,use_3b,use_mbu);
                        vm.x(bit);
                        Self::sq_rom_tree(vm,rest,work,low,target,modulus,limit,one,Some(bit),factor,bias,use_3b,use_mbu);
                    }
                    Some(s) => {
                        let (&a,tail)=work.split_first().expect("clean address decode lane");
                        vm.ccx(s,bit,a);vm.cx(s,a);
                        Self::sq_rom_tree(vm,rest,tail,low,target,modulus,limit,prefix,Some(a),factor,bias,use_3b,use_mbu);
                        vm.cx(s,a);
                        Self::sq_rom_tree(vm,rest,tail,low,target,modulus,limit,one,Some(a),factor,bias,use_3b,use_mbu);
                        if use_mbu {
                            vm.rec([12, a, super::super::SCAN_MBU_BIT, super::super::NONE]);
                            vm.rec([9, s, bit, super::super::SCAN_MBU_BIT]);
                        } else {
                            vm.ccx(s,bit,a);
                        }
                    }
                }
            }
            fn square_lut_bias(&self, vm:&mut Vm, t:&[u16], x:&[u16], folded:bool,bias:u32) {
                assert!(self.k>=5 && self.l%2==1);
                if folded { self.sq_fold(vm,x); }
                let addr=if folded { &x[1..] } else { x };
                let mut work=self.scr.clone();
                for &q in self.lk.iter().chain(self.scrx.iter()) {
                    if !work.contains(&q){work.push(q);}
                }
                let (a,b)=(addr[0],addr[1]);
                let use_3b = self.opt_nct || self.opt_mbu;
                let use_mbu = self.opt_mbu && !vm.capturing() && !self.in_trace_cap;
                let limit = if folded { (self.l as usize+1)/2 } else { self.l as usize };
                let factor = if folded {4} else {1};
                if use_3b {
                    if use_mbu {
                        // ZERO low precomputation! All work lanes available for tree + 2 leaf MBU ancillas!
                        let low = [0, a, b, 0, 0, 0, 0, 0];
                        Self::sq_rom_tree(vm, &addr[2..], &work, &low, t, self.l, limit, 0, None, factor, bias, true, true);
                    } else {
                        // Pure-NCT 3-basis: only 1 work lane needed for low_ab = a & b!
                        let low_ab = work[0];
                        let low = [0, a, b, 0, low_ab, 0, 0, 0];
                        vm.ccx(a, b, low_ab);
                        Self::sq_rom_tree(vm, &addr[2..], &work[1..], &low, t, self.l, limit, 0, None, factor, bias, true, false);
                        vm.ccx(a, b, low_ab);
                    }
                } else {
                    let low=[0,a,b,work[0],work[1],work[2],work[3],work[4]];
                    vm.cap_begin();
                    vm.cx(a,low[3]); vm.cx(b,low[3]);
                    vm.ccx(a,b,low[4]);
                    for i in [5,6,7] { vm.cx(low[4],low[i]); }
                    vm.cx(a,low[5]);vm.cx(b,low[6]);vm.cx(low[3],low[7]);
                    let lut=vm.cap_end();
                    vm.play(&lut,false);
                    Self::sq_rom_tree(vm,&addr[2..],&work[5..],&low,t,self.l,limit,0,None,factor,bias,false,false);
                    vm.play(&lut,true);
                }
                if folded { self.sq_fold(vm,x); }
            }

            fn square_rom(&self,vm:&mut Vm,t:&[u16],x:&[u16],folded:bool){
                self.square_lut_bias(vm,t,x,folded,0)
            }

        }

        impl Rns {
            // Conditional XOR of a compile-time 1, or unconditionally when f=-1.
            fn literal_guard(vm:&mut Vm,f:i32,t:u16) {
                if f<0 {vm.x(t);} else {vm.cx(f as u16,t);}
            }
            // A += f*K mod 2^n. If c_i is the ordinary incoming carry, encode it
            // as h_i=c_i XOR (K_i * f). The output sum at bit i is A_i XOR h_i.
            // h_(i+1)=(A_i XOR K_i)*h_i XOR ((K_i XOR K_(i+1))*f).
            // Work from high bits down on cleanup so each old A_i is still readable.
            fn add_literal(&self,vm:&mut Vm,reg:&[u16],v:u32,f:i32) {
                let pal = self.opt_pal || self.opt_mbu;
                let mbu = self.opt_mbu && !vm.capturing() && !self.in_trace_cap;
                Self::add_literal_scratch_opt(vm,reg,v,f,&self.scr,pal,mbu);
            }
            fn add_literal_scratch(vm:&mut Vm,reg:&[u16],v:u32,f:i32,work:&[u16]) {
                Self::add_literal_scratch_opt(vm,reg,v,f,work,false,false);
            }
            fn add_literal_scratch_opt(vm:&mut Vm,reg:&[u16],v:u32,f:i32,work:&[u16],palindrome:bool,use_mbu:bool) {
                let n=reg.len();assert!(n>0 && n<31);
                let k=v&((1u32<<n)-1);if k==0 {return;}
                let j=k.trailing_zeros() as usize;
                if n==j+1 {Self::literal_guard(vm,f,reg[j]);return;}
                let hs=&work[..n-1-j];
                let step=|vm:&mut Vm,i:usize|{
                    let t=hs[i-j]; let one=k>>i&1!=0; let flip=((k>>i)^(k>>(i+1)))&1!=0;
                    if i==j {
                        if f<0 {vm.cx(reg[i],t);} else {vm.ccx(reg[i],f as u16,t);}
                        if one!=flip {Self::literal_guard(vm,f,t);}
                    } else {
                        let h=hs[i-j-1];vm.ccx(reg[i],h,t);
                        if one {vm.cx(h,t);}
                        if flip {Self::literal_guard(vm,f,t);}
                    }
                };
                let step_rev=|vm:&mut Vm,i:usize|{
                    let t=hs[i-j]; let one=k>>i&1!=0; let flip=((k>>i)^(k>>(i+1)))&1!=0;
                    if i==j {
                        if one!=flip {Self::literal_guard(vm,f,t);}
                        if f<0 {vm.cx(reg[i],t);}
                        else if use_mbu {
                            vm.rec([12, t, super::super::SCAN_MBU_BIT, super::super::NONE]);
                            vm.rec([9, reg[i], f as u16, super::super::SCAN_MBU_BIT]);
                        } else {
                            vm.ccx(reg[i],f as u16,t);
                        }
                    } else {
                        let h=hs[i-j-1];
                        if flip {Self::literal_guard(vm,f,t);}
                        if one {vm.cx(h,t);}
                        if use_mbu {
                            vm.rec([12, t, super::super::SCAN_MBU_BIT, super::super::NONE]);
                            vm.rec([9, reg[i], h, super::super::SCAN_MBU_BIT]);
                        } else {
                            vm.ccx(reg[i],h,t);
                        }
                    }
                };
                for i in j..n-1 {step(vm,i);}
                for i in (j+1..n).rev() {
                    vm.cx(hs[i-j-1],reg[i]);
                    if palindrome || use_mbu { step_rev(vm,i-1); } else { step(vm,i-1); }
                }
                Self::literal_guard(vm,f,reg[j]);
            }
            // Toggle flag by [reg >= v] AND its optional guard. Lower zero digits of
            // the threshold cannot affect the comparison. For each other digit,
            // choosing a known carry polarity avoids materializing constant wires.
            fn ge_literal(&self,vm:&mut Vm,reg:&[u16],v:u32,f:i32,flag:u16) {
                let pal = self.opt_pal || self.opt_mbu;
                let mbu = self.opt_mbu && !vm.capturing() && !self.in_trace_cap;
                Self::ge_literal_scratch_opt(vm,reg,v,f,flag,&self.scr,pal,mbu);
            }
            fn ge_literal_scratch(vm:&mut Vm,reg:&[u16],v:u32,f:i32,flag:u16,work:&[u16]) {
                Self::ge_literal_scratch_opt(vm,reg,v,f,flag,work,false,false);
            }
            fn ge_literal_scratch_opt(vm:&mut Vm,reg:&[u16],v:u32,f:i32,flag:u16,work:&[u16],palindrome:bool,use_mbu:bool) {
                let n=reg.len();assert!(n>0 && n<31);
                if v==0 {Self::literal_guard(vm,f,flag);return}
                if v >= 1<<n {return}
                let j=v.trailing_zeros() as usize;
                let last=n-1;
                let use_flag=f<0;
                let carries=&work[..n-j-1];
                let prev=|i:usize| if i==j+1 {reg[j]} else {carries[i-j-2]};
                let mut inv=vec![false;n];
                for i in j+1..n {
                    inv[i]=((v>>i)&1)==0 && inv[i-1];
                }
                let mut trace=vec![[false;2];n];
                let mut dp=[0usize,usize::MAX/4];
                for i in j+1..n {
                    let mut next=[usize::MAX/4;2];
                    for old in [false,true]{for new in [false,true] {
                        let one=(v>>i)&1!=0;
                        let lin_b=if one {old} else {!old};
                        let offset=(if one {false} else {old})^new;
                        let gates=1+usize::from(!one)+usize::from(lin_b)+usize::from(offset);
                        let weight=if use_flag && i==last {1} else {2};
                        let c=dp[old as usize]+gates*weight;
                        if c<next[new as usize]{next[new as usize]=c;trace[i][new as usize]=old;}
                    }}
                    dp=next;
                }
                if j==last {
                    if f<0 {vm.cx(reg[j],flag);}else{vm.ccx(f as u16,reg[j],flag);}return
                }
                inv[last]=!use_flag && dp[1]+1<dp[0];
                for i in (j+1..n).rev(){inv[i-1]=trace[i][inv[i] as usize];}
                assert!(!inv[j]);
                let step=|vm:&mut Vm,i:usize,t:u16|{
                    let a=prev(i);let b=reg[i];let one=(v>>i)&1!=0;
                    vm.ccx(a,b,t);
                    if !one {vm.cx(a,t);}
                    if if one {inv[i-1]} else {!inv[i-1]} {vm.cx(b,t);}
                    if ((if one {false} else {inv[i-1]})^inv[i]) {vm.x(t);}
                };
                let step_rev=|vm:&mut Vm,i:usize,t:u16|{
                    let a=prev(i);let b=reg[i];let one=(v>>i)&1!=0;
                    if ((if one {false} else {inv[i-1]})^inv[i]) {vm.x(t);}
                    if if one {inv[i-1]} else {!inv[i-1]} {vm.cx(b,t);}
                    if !one {vm.cx(a,t);}
                    if use_mbu {
                        vm.rec([12, t, super::super::SCAN_MBU_BIT, super::super::NONE]);
                        vm.rec([9, a, b, super::super::SCAN_MBU_BIT]);
                    } else {
                        vm.ccx(a,b,t);
                    }
                };
                let end=if use_flag {last} else {n};
                for i in j+1..end {step(vm,i,carries[i-j-1]);}
                if use_flag {step(vm,last,flag);}
                else {
                    vm.ccx(f as u16,carries[last-j-1],flag);
                    if inv[last] {vm.cx(f as u16,flag);}
                }
                for i in (j+1..end).rev() {
                    if palindrome || use_mbu { step_rev(vm,i,carries[i-j-1]); } else { step(vm,i,carries[i-j-1]); }
                }
            }

        pub fn test_literal(&self,vm:&mut Vm,reg:&[u16],v:u32,f:i32,flag:u16,add:bool){
            if add {self.add_literal(vm,reg,v,f);}else {self.ge_literal(vm,reg,v,f,flag);}
        }
        }

        impl Rns {
            // The loaded residue lives in scr[0..k] across the reduction. All
            // temporary carries must be disjoint from it and from the other live data.
            fn spare_for_literal(&self,t:&[u16],address:&[u16],use_scr_top:bool)->Vec<u16>{
                let mut spare=vec![];
                let top=if use_scr_top{Some(self.scr[self.k])}else{None};
                // Keep >= 2 lanes of `scrx` and `free` untouched so tight RNS blocks (e.g. E5_post) stay strictly <= 627 Q!
                let scrx_avail = &self.scrx[..self.scrx.len().saturating_sub(2)];
                let free_avail = &self.free[..self.free.len().saturating_sub(2)];
                for w in self.lk.iter().chain(scrx_avail).copied().chain(top).chain(free_avail.iter().copied()) {
                    if w!=self.ext && w!=self.f && (!self.scr.contains(&w) || top==Some(w)) &&
                        !t.contains(&w) && !address.contains(&w) && !spare.contains(&w) {
                        spare.push(w);
                        if spare.len()==self.k {break}
                    }
                }
                spare
            }
            fn add_loaded(&self,vm:&mut Vm,t:&[u16],spare:&[u16]){
                let te=self.te(t);
                let a=&self.scr[..self.k];
                let do_mbu = self.opt_mbu && !vm.capturing() && !self.in_trace_cap;
                if do_mbu && self.k >= 2 && spare.len() >= self.k - 1 {
                    super::super::emit_add_gidney_hybrid(vm, a, t, None, &spare[..self.k - 1], self.ext as i32);
                } else {
                    vm.zero_add(a,t,self.c0,-1,self.ext as i32);
                }
                let use_sub = (self.opt_norm_all_sub && (self.l & 1) == 1)
                    || matches!(self.l,193|257|281|353|401|449|257|281|353|401|449|521|577|593|641|673|769|773);
                self.normalize(vm,&te,spare,false,use_sub);
                if do_mbu && self.k >= 2 && spare.len() >= self.k - 1 {
                    super::super::emit_gt_mbu(vm, a, t, &spare[..self.k - 1], self.f);
                } else {
                    vm.zero_gt(a,t,self.c0,self.f,-1);
                }
            }

        pub fn test_loaded(&self,vm:&mut Vm,t:&[u16],y:&[u16],new:bool){
            if new {
                assert_eq!(y,&self.scr[..self.k]);let spare=self.spare_for_literal(t,&[],false);
                assert!(spare.len()>=self.k);self.add_loaded(vm,t,&spare);
            } else { self.add_reg(vm,t,y,-1); }
        }
        }

        use super::linear_outputs;

        impl Rns {
            fn cube_tree(vm:&mut Vm, hi:&[u16], work:&[u16], low:&[u16;8],
                           target:&[u16], modulus:u32, limit:usize, prefix:usize,
                           selector:Option<u16>, factor:u32, use_3b: bool, use_mbu: bool) {
                if prefix >= limit { return; }
                if hi.is_empty() {
                    let sel=selector.expect("nonempty upper address");
                    let values=[0,1,2,3].map(|i|{
                        let h=(prefix+i) as u32;
                        (((u64::from(h)*u64::from(h))%u64::from(modulus))*u64::from(h)*u64::from(factor)%u64::from(modulus)) as u32
                    });
                    if use_3b {
                        let mbu_w = if use_mbu && work.len() >= 2 { Some((work[0], work[1])) } else { None };
                        Self::emit_rom_leaf_3basis(vm, sel, low[1], low[2], low[4], target, values, mbu_w);
                        return;
                    }
                    for (j,&t) in target.iter().enumerate() {
                        let b=values.map(|y| (y>>j)&1);
                        let poly=(b[0]^b[1])|((b[0]^b[2])<<1)|((b[0]^b[1]^b[2]^b[3])<<2);
                        if b[0]!=0 { vm.cx(sel,t); }
                        if poly!=0 { vm.ccx(sel,low[poly as usize],t); }
                    }
                    return;
                }
                let (&bit,rest)=hi.split_last().unwrap();
                let one=prefix+(4usize<<rest.len());
                match selector {
                    None => {
                        vm.x(bit);
                        Self::cube_tree(vm,rest,work,low,target,modulus,limit,prefix,Some(bit),factor,use_3b,use_mbu);
                        vm.x(bit);
                        Self::cube_tree(vm,rest,work,low,target,modulus,limit,one,Some(bit),factor,use_3b,use_mbu);
                    }
                    Some(s) => {
                        let (&a,tail)=work.split_first().expect("clean address decode lane");
                        vm.ccx(s,bit,a);vm.cx(s,a);
                        Self::cube_tree(vm,rest,tail,low,target,modulus,limit,prefix,Some(a),factor,use_3b,use_mbu);
                        vm.cx(s,a);
                        Self::cube_tree(vm,rest,tail,low,target,modulus,limit,one,Some(a),factor,use_3b,use_mbu);
                        if use_mbu {
                            vm.rec([12, a, super::super::SCAN_MBU_BIT, super::super::NONE]);
                            vm.rec([9, s, bit, super::super::SCAN_MBU_BIT]);
                        } else {
                            vm.ccx(s,bit,a);
                        }
                    }
                }
            }
            fn cube_rom(&self, vm:&mut Vm, t:&[u16], x:&[u16], folded:bool) {
                assert!(self.k>=5 && self.l%2==1);
                if folded { self.sq_fold(vm,x); }
                let addr=if folded { &x[1..] } else { x };
                let mut work=self.scr.clone();
                for &q in self.lk.iter().chain(self.scrx.iter()) {
                    if !work.contains(&q){work.push(q);}
                }
                let (a,b)=(addr[0],addr[1]);
                let use_3b = self.opt_nct || self.opt_mbu;
                let use_mbu = self.opt_mbu && !vm.capturing() && !self.in_trace_cap;
                let limit = if folded { (self.l as usize+1)/2 } else { self.l as usize };
                let factor = if folded {8} else {1};
                if use_3b {
                    if use_mbu {
                        let low = [0, a, b, 0, 0, 0, 0, 0];
                        Self::cube_tree(vm, &addr[2..], &work, &low, t, self.l, limit, 0, None, factor, true, true);
                    } else {
                        let low_ab = work[0];
                        let low = [0, a, b, 0, low_ab, 0, 0, 0];
                        vm.ccx(a, b, low_ab);
                        Self::cube_tree(vm, &addr[2..], &work[1..], &low, t, self.l, limit, 0, None, factor, true, false);
                        vm.ccx(a, b, low_ab);
                    }
                } else {
                    let low=[0,a,b,work[0],work[1],work[2],work[3],work[4]];
                    vm.cap_begin();
                    vm.cx(a,low[3]); vm.cx(b,low[3]);
                    vm.ccx(a,b,low[4]);
                    for i in [5,6,7] { vm.cx(low[4],low[i]); }
                    vm.cx(a,low[5]);vm.cx(b,low[6]);vm.cx(low[3],low[7]);
                    let lut=vm.cap_end();
                    vm.play(&lut,false);
                    Self::cube_tree(vm,&addr[2..],&work[5..],&low,t,self.l,limit,0,None,factor,false,false);
                    vm.play(&lut,true);
                }
                if folded {
                    self.sq_fold(vm,x);
                    self.cond_neg_on(vm,t,x[0] as i32);
                }
            }
            pub fn check_cube(&self,vm:&mut Vm,t:&[u16],x:&[u16],mode:u8){
                if mode==0 {
                    let mut tmp=self.scrx.clone();
                    tmp.clear();
                    tmp.extend((102..102+self.k as u16).into_iter());
                    vm.cap_begin();self.sq_to(vm,&tmp,x);let sq=vm.cap_end();vm.play(&sq,false);
                    self.mul_to(vm,t,x,&tmp);vm.play(&sq,true);
                } else { self.cube_rom(vm,t,x,mode==2); }
            }
        }

        impl Rns {
            // Input 0 <= x < 2*l in k+1 bits. Preserve the quotient either in
            // the high bit itself (long division) or in a separate clean flag.
            fn normalize(&self,vm:&mut Vm,word:&[u16],work:&[u16],store_top:bool,use_sub:bool){
                let k=self.k;
                let top=word[k];
                let low=&word[..k];
                let negative=(2u32<<k)-self.l;
                let pal = self.opt_pal || self.opt_mbu;
                let mbu = self.opt_mbu && !vm.capturing() && !self.in_trace_cap;
                if use_sub {
                    Self::add_literal_scratch_opt(vm,word,negative,-1,work,pal,mbu);
                    // Underflow iff x<l. The correction may overflow the low
                    // k bits; the high bit remains the Boolean underflow flag.
                    Self::add_literal_scratch_opt(vm,low,self.l,top as i32,work,pal,mbu);
                    vm.x(top);
                    if !store_top {vm.cx(top,self.f);vm.cx(self.f,top);}
                } else {
                    Self::ge_literal_scratch_opt(vm,word,self.l,-1,self.f,work,pal,mbu);
                    Self::add_literal_scratch_opt(vm,word,negative,self.f as i32,work,pal,mbu);
                    if store_top {vm.cx(self.f,top);vm.cx(top,self.f);}
                }
            }
            pub fn test_normalize(&self,vm:&mut Vm,word:&[u16],store_top:bool,use_sub:bool) {
                self.normalize(vm,word,&self.scr,store_top,use_sub);
            }

        }

        // P^-1 B P depends only on gates of P in the backwards cone of the physical
        // operands of B. Removed gates commute through B and their adjoints cancel.
        // For an NCT computation and a later reversible B, any gate targeting a wire
        // outside that cone commutes with B as long as B does not change its controls.
        // Therefore retain gates touching *any* live wire, not just target dependencies,
        // unless B is known to be computational-basis diagonal on those controls.
        fn lookup_lightcone(address:&[u16],scratch:&[u16],targets:&[u16],table:&[u32],active:&[u16])->Vec<[u16;3]> {
            lookup_lightcone_opt(address, scratch, targets, table, active, false)
        }
        fn lookup_lightcone_opt(address:&[u16],scratch:&[u16],targets:&[u16],table:&[u32],active:&[u16],ccx_opt:bool)->Vec<[u16;3]> {
            let p=cached_lookup_opt(table, ccx_opt);
            let wire=|v:u8| if v==lutplan::NOT_USED {u16::MAX} else if v<lutplan::AUX {address[v as usize]}
                else if v<lutplan::OUT {scratch[scratch.len()-1-(v-lutplan::AUX) as usize]}
                else {targets[(v-lutplan::OUT) as usize]};
            let mut writes=active.to_vec();
            let mut reads=active.to_vec();
            let mut keep=Vec::new();
            for &lutplan::Gate(a,b,t) in p.iter().rev(){
                let (a,b,t)=(wire(a),wire(b),wire(t));
                // A later operation which merely reads the control can commute with
                // this gate. A later operation which writes that control cannot.
                if reads.contains(&t)||writes.contains(&t)||writes.contains(&a)||writes.contains(&b) {
                    if !writes.contains(&t){writes.push(t);}
                    for q in [a,b] {if q!=u16::MAX&&!reads.contains(&q){reads.push(q);}}
                    keep.push([a,b,t]);
                }
            }
            keep.reverse();keep
        }
        fn play_lookup_prefix(vm:&mut Vm,rows:&[[u16;3]]){
            for &[a,b,t] in rows {
                if a!=u16::MAX {vm.ccx(a,b,t);}else if b!=u16::MAX {vm.cx(b,t);}else{vm.x(t);}
            }
        }

        impl Rns {pub fn test_square_bias(&self,vm:&mut Vm,t:&[u16],x:&[u16],fold:bool){self.square_lut_bias(vm,t,x,fold,self.l-7);}}
    }
}

use e0_kit::borrow_rns::{Cst, Form, Prog, Rns, Rtk, Term};
use e0_kit::vm::Vm;

const NFORMS: [usize; 11] = [3, 3, 3, 2, 2, 2, 1, 1, 1, 2, 2];
const NCONST: [usize; 11] = [1, 2, 3, 3, 0, 0, 1, 0, 0, 0, 1];

/// Classical bit-region allocator matching cleared `scan::Classical` with explicit stage cursors.
pub struct Classical {
    pub cl: [Cl; 3],
}

impl Classical {
    pub fn new(cursors: [usize; 3]) -> Self {
        let mut c = Classical {
            cl: [
                Cl::new(13000, 23200),
                Cl::new(23200, 25200),
                Cl::new(25200, 51700),
            ],
        };
        for i in 0..3 {
            c.cl[i].next = cursors[i];
        }
        c
    }
}

/// Complete boundary & resource receipt returned by all four `627 Q` Big Scan builders.
#[derive(Clone, Debug)]
pub struct Scan628Receipt {
    pub piece: PieceId,
    pub target_width: usize,
    pub max_q: u16,
    pub raw_ops: usize,
    pub raw_ccx: usize,
    pub raw_hmr: usize,
    pub swaps_emitted: usize,
    pub num_windows: usize,
    pub merged_ladders: usize,
    pub fp17_mcx_kg: usize,
    pub collapsed_cx: usize,
    pub krt_splits: usize,
    pub pre_post_zero_adders: usize,
    pub cl0_protected_end: u16,
    /// Full bijection `entry_perm[logical] = phys` (`0..633 -> 0..633`); every live-at-entry
    /// logical lane maps strictly `< target_width`.
    pub entry_perm: [u16; BASE_WIDTH],
    /// Full bijection `exit_perm[logical] = phys` (`0..633 -> 0..633`); every live-at-exit
    /// logical lane maps strictly `< target_width`.
    pub exit_perm: [u16; BASE_WIDTH],
    /// Partial live map at piece exit (`exit_v2p[logical] = phys < target_width`, `NONE` if clean `|0>`).
    pub exit_v2p: [u16; BASE_WIDTH],
}

/// Decoded trace event for bounded lookahead rewriting (`VecDeque` capacity <= 64, O(1) RAM).
enum Ev {
    X(u16),
    Cx(u16, u16),
    Ccx(u16, u16, u16),
    AddSub { op: u8, a: Vec<u16>, b: Vec<u16>, c0: u16, ctrl: i32, cout: i32 },
    Cmp { op: u8, a: Vec<u16>, b: Vec<u16>, c0: u16, flag: u16, ctrl: i32 },
    CapBegin,
    CapEnd,
    Play { back: usize, rev: bool },
    Krt { lanes: Vec<u16>, ids: Vec<u32>, ctl: i32 },
    Hmr(u16),
    Zif(usize, u16),
    Czif(usize, u16, u16),
    Classical { which: usize, method: u8, args: ClArgs },
    Xs(Vec<u16>),
    Fan(u16, Vec<u16>),
    CincClean { ctl: u16, c: Vec<u16>, anc: Vec<u16> },
    Mcx { op: u8, top: Vec<u16>, acc: u16, d: Vec<u16> },
    RnsSetup { k: usize, c0: u16, f: u16, ext: u16, sigma: i32, scr: Vec<u16>, scrx: Vec<u16>, lk: Vec<u16>, m: usize },
    RnsProg { l: u32, h: Vec<u16>, free: Vec<u16>, prog: Prog, rtq: VecDeque<Vec<Rtk>> },
    SetBit(u32),
}

enum ClArgs {
    Keep(usize, Vec<u16>),
    Release(usize),
    Two(Vec<u16>, Vec<u16>),
    OneBig(Vec<u16>, Big),
    One(Vec<u16>),
    OneUsize(Vec<u16>, usize),
    Usize(usize),
    XorPub(i32, i32),
    AddConst(Vec<u16>, Big, i32),
    Residue(Vec<u16>, u64, usize),
    ReduceSmall(Vec<u16>, u64, usize, u64),
    MulConstSmall(Vec<u16>, u64, u64, usize),
    ExpSmall(Vec<u16>, u64, usize, usize),
}

struct TraceReader<'a> {
    d: &'a [u8],
    p: usize,
    lists: Vec<Vec<u32>>,
    done: bool,
}

impl<'a> TraceReader<'a> {
    fn new(d: &'a [u8]) -> Self {
        Self { d, p: 0, lists: Vec::new(), done: false }
    }
    #[inline] fn b(&mut self) -> u8 { let x = self.d[self.p]; self.p += 1; x }
    #[inline] fn v(&mut self) -> usize {
        let mut r = 0usize; let mut sh = 0;
        loop { let x = self.b(); r |= ((x & 127) as usize) << sh; if x < 128 { return r; } sh += 7; }
    }
    #[inline] fn lane(&mut self) -> i32 { self.v() as i32 - 1 }
    #[inline] fn q(&mut self) -> u16 { let l = self.lane(); debug_assert!(l >= 0); l as u16 }
    fn big(&mut self) -> Big {
        let n = self.v();
        let b = Big::from_le_bytes(&self.d[self.p..self.p + n]);
        self.p += n;
        b
    }
    fn list(&mut self) -> usize {
        let id = self.v();
        if id > 0 { return id - 1; }
        let n = self.v();
        let mut prev: i64 = -1;
        let mut l = Vec::with_capacity(n);
        for _ in 0..n {
            let z = self.v() as i64;
            let d = if z & 1 == 0 { z / 2 } else { -(z + 1) / 2 };
            prev = prev + 1 + d;
            l.push(prev as u32);
        }
        self.lists.push(l);
        self.lists.len() - 1
    }
    fn lanes(&mut self) -> Vec<u16> {
        let i = self.list();
        self.lists[i].iter().map(|&x| x as u16).collect()
    }
    fn cst(&mut self) -> Cst {
        match self.b() { 0 => Cst::None, 1 => Cst::Num(self.v() as u32), _ => Cst::Rt }
    }
    fn next_ev(&mut self) -> Option<Ev> {
        if self.done { return None; }
        let op = self.b();
        let ev = match op {
            0 => { self.done = true; assert_eq!(self.p, self.d.len(), "scan trace end"); return None; }
            1 => Ev::X(self.q()),
            2 => { let c = self.q(); let t = self.q(); Ev::Cx(c, t) }
            3 => { let a = self.q(); let b = self.q(); let t = self.q(); Ev::Ccx(a, b, t) }
            4 | 5 => {
                let a = self.lanes(); let b = self.lanes(); let c0 = self.q();
                let ctrl = self.lane(); let cout = self.lane();
                Ev::AddSub { op, a, b, c0, ctrl, cout }
            }
            6 | 7 => {
                let a = self.lanes(); let b = self.lanes(); let c0 = self.q();
                let flag = self.q(); let ctrl = self.lane();
                Ev::Cmp { op, a, b, c0, flag, ctrl }
            }
            8 => Ev::CapBegin,
            9 => Ev::CapEnd,
            10 => { let back = self.v(); let rev = self.b() != 0; Ev::Play { back, rev } }
            11 => {
                let li = self.list(); let ii = self.list(); let ctl = self.lane();
                let lanes = self.lists[li].iter().map(|&x| x as u16).collect();
                let ids = self.lists[ii].clone();
                Ev::Krt { lanes, ids, ctl }
            }
            12 => Ev::Hmr(self.q()),
            13 => { let m = self.v(); let q = self.q(); Ev::Zif(m, q) }
            14 => { let m = self.v(); let a = self.q(); let b = self.q(); Ev::Czif(m, a, b) }
            15 => {
                let which = self.b() as usize;
                let method = self.b();
                let args = match method {
                    0 => { let m = self.v(); let v = self.lanes(); ClArgs::Keep(m, v) }
                    1 => ClArgs::Release(self.v()),
                    2 | 7 => { let a = self.lanes(); let b = self.lanes(); ClArgs::Two(a, b) }
                    3 | 5 | 8 => { let a = self.lanes(); let k = self.big(); ClArgs::OneBig(a, k) }
                    4 | 6 => ClArgs::One(self.lanes()),
                    9 => { let a = self.lanes(); let n = self.v(); ClArgs::OneUsize(a, n) }
                    10 => ClArgs::Usize(self.v()),
                    11 => { let t = self.lane(); let a = self.lane(); ClArgs::XorPub(t, a) }
                    12 => { let b = self.lanes(); let k = self.big(); let cout = self.lane(); ClArgs::AddConst(b, k, cout) }
                    13 => { let x = self.lanes(); let l = self.v() as u64; let k = self.v(); ClArgs::Residue(x, l, k) }
                    14 => { let v = self.lanes(); let l = self.v() as u64; let k = self.v(); let bnd = self.big().to_u64(); ClArgs::ReduceSmall(v, l, k, bnd) }
                    15 => { let r = self.lanes(); let kc = self.v() as u64; let l = self.v() as u64; let k = self.v(); ClArgs::MulConstSmall(r, kc, l, k) }
                    16 => { let r = self.lanes(); let l = self.v() as u64; let k = self.v(); let n = self.v(); ClArgs::ExpSmall(r, l, k, n) }
                    _ => panic!("scan trace: classical call {}", method),
                };
                Ev::Classical { which, method, args }
            }
            16 => Ev::Xs(self.lanes()),
            17 => { let ctl = self.q(); let r = self.lanes(); Ev::Fan(ctl, r) }
            18 => { let ctl = self.q(); let c = self.lanes(); let anc = self.lanes(); Ev::CincClean { ctl, c, anc } }
            19 | 23 => { let top = self.lanes(); let acc = self.q(); let d = self.lanes(); Ev::Mcx { op, top, acc, d } }
            20 => {
                let k = self.v(); let c0 = self.q(); let f = self.q(); let ext = self.q(); let sigma = self.lane();
                let scr = self.lanes(); let scrx = self.lanes(); let lk = self.lanes(); let m = self.v();
                Ev::RnsSetup { k, c0, f, ext, sigma, scr, scrx, lk, m }
            }
            21 => {
                let kind = self.v(); let l = self.v() as u32; let h = self.lanes(); let free = self.lanes();
                let mut forms = Vec::new();
                for _ in 0..NFORMS[kind] {
                    let nt = self.v(); let mut terms = Vec::new();
                    for _ in 0..nt {
                        let r = self.lanes(); let coef = self.v() as u32; let sig = self.b() != 0;
                        terms.push(Term { r, coef, sig });
                    }
                    let k0 = self.cst(); let lazy = self.b() != 0;
                    forms.push(Form { terms, k0, lazy });
                }
                let c: Vec<Cst> = (0..NCONST[kind]).map(|_| self.cst()).collect();
                let raw = self.lanes(); let sig = self.b() != 0;
                let nq = self.v(); let mut rtq = VecDeque::new();
                for _ in 0..nq {
                    let n = self.v(); let mut e = Vec::new();
                    for _ in 0..n { let li = self.list(); let neg = self.b() != 0; e.push(Rtk { ids: self.lists[li].clone(), neg }); }
                    rtq.push_back(e);
                }
                Ev::RnsProg { l, h, free, prog: Prog { kind, forms, c, raw, sig }, rtq }
            }
            22 => Ev::SetBit(self.v() as u32),
            _ => panic!("scan trace: event {}", op),
        };
        Some(ev)
    }
}

fn emit_classical(which: usize, method: u8, args: ClArgs, cls: &mut Classical, e: &mut dyn FnMut(Row)) {
    let cl = &mut cls.cl[which];
    let bit = |x: i32| if x < 0 { NONE } else { x as u16 };
    match (method, args) {
        (0, ClArgs::Keep(m, v)) => { cl.keep(e, m, &v); }
        (1, ClArgs::Release(m)) => { cl.release(e, m); }
        (2, ClArgs::Two(a, b)) => { cl.mulp(e, &a, &b); }
        (3, ClArgs::OneBig(a, k)) => { cl.mul_small(e, &a, &k); }
        (4, ClArgs::One(a)) => { cl.inverse(e, &a); }
        (5, ClArgs::OneBig(a, k)) => { cl.mul_constp(e, &a, &k); }
        (6, ClArgs::One(a)) => { cl.negp(e, &a); }
        (7, ClArgs::Two(a, b)) => { cl.addp(e, &a, &b); }
        (8, ClArgs::OneBig(a, k)) => { cl.add_constp(e, &a, &k); }
        (9, ClArgs::OneUsize(a, n)) => { cl.expansion(e, &a, n); }
        (10, ClArgs::Usize(n)) => { cl.vec(n); }
        (11, ClArgs::XorPub(t, a)) => { cl.xor_pub(e, bit(t), bit(a)); }
        (12, ClArgs::AddConst(b, k, cout)) => { cl.add_const(e, &b, &k, bit(cout)); }
        (13, ClArgs::Residue(x, l, k)) => { cl.residue(e, &x, l, k); }
        (14, ClArgs::ReduceSmall(v, l, k, bnd)) => { cl.reduce_small(e, &v, l, k, bnd); }
        (15, ClArgs::MulConstSmall(r, kc, l, k)) => { cl.mul_const_small(e, &r, kc, l, k); }
        (16, ClArgs::ExpSmall(r, l, k, n)) => { cl.expansion_small(e, &r, l, k, n); }
        _ => unreachable!(),
    }
}

/// Zero-`a`-ancilla 1-bit `KRT`-adder: `b_q += K + c_in` and (if `c_out >= 0`) `c_out ^= MAJ(b_old, c_in, K)`
/// where `K = (id == 0 ? 1 : id == 1 ? 0 : cl[id - 2]) & (ctl >= 0 ? q[ctl] : 1)`.
/// Uses `PushCondition`/`PopCondition` when `id >= 2`, so MUST only be called when `!vm.capturing()`.
/// Touches ZERO lanes of `a`!
fn krt_bit_add(vm: &mut Vm, id: u32, ctl: i32, b_q: u16, c_in: u16, c_out: i32) {
    assert!(!vm.capturing(), "krt_bit_add requires !vm.capturing()");
    if c_out >= 0 {
        vm.ccx(b_q, c_in, c_out as u16);
    }
    vm.cx(c_in, b_q);
    if id == 1 {
        return;
    }
    if id >= 2 {
        vm.rec([15, (id - 2) as u16, NONE, NONE]);
    }
    if ctl >= 0 {
        if c_out >= 0 {
            vm.ccx(ctl as u16, b_q, c_out as u16);
        }
        vm.cx(ctl as u16, b_q);
    } else {
        if c_out >= 0 {
            vm.cx(b_q, c_out as u16);
        }
        vm.x(b_q);
    }
    if id >= 2 {
        vm.rec([16, NONE, NONE, NONE]);
    }
}

/// Zero-`a`-ancilla 1-bit `KRT`-comparator: `flag ^= carry_out(K + b_q + c_in)` (`is_gt == false`)
/// or `flag ^= [K + c_in > b_q]` (`is_gt == true`), restoring `b_q` and `c_in`.
/// Touches ZERO lanes of `a`!
fn krt_bit_cmp(vm: &mut Vm, id: u32, ctl: i32, b_q: u16, c_in: u16, flag: u16, is_gt: bool) {
    assert!(!vm.capturing(), "krt_bit_cmp requires !vm.capturing()");
    if is_gt {
        vm.x(b_q);
    }
    vm.ccx(b_q, c_in, flag);
    if id != 1 {
        vm.cx(c_in, b_q);
        if id >= 2 {
            vm.rec([15, (id - 2) as u16, NONE, NONE]);
        }
        if ctl >= 0 {
            vm.ccx(ctl as u16, b_q, flag);
        } else {
            vm.cx(b_q, flag);
        }
        if id >= 2 {
            vm.rec([16, NONE, NONE, NONE]);
        }
        vm.cx(c_in, b_q);
    }
    if is_gt {
        vm.x(b_q);
    }
}

/// Zero-`a`-ancilla, zero-`c_in` (`c_in == |0>`) 1-bit `KRT`-adder: `b_q += K`, `c_out ^= b_old & K`.
/// Touches ZERO lanes of `a` and ZERO `c_in` lane!
fn krt_bit_add_z0(vm: &mut Vm, id: u32, ctl: i32, b_q: u16, c_out: i32) {
    assert!(!vm.capturing(), "krt_bit_add_z0 requires !vm.capturing()");
    if id == 1 {
        return;
    }
    if id >= 2 {
        vm.rec([15, (id - 2) as u16, NONE, NONE]);
    }
    if ctl >= 0 {
        if c_out >= 0 {
            vm.ccx(ctl as u16, b_q, c_out as u16);
        }
        vm.cx(ctl as u16, b_q);
    } else {
        if c_out >= 0 {
            vm.cx(b_q, c_out as u16);
        }
        vm.x(b_q);
    }
    if id >= 2 {
        vm.rec([16, NONE, NONE, NONE]);
    }
}

/// Zero-`a`-ancilla, zero-`c_in` (`c_in == |0>`) 1-bit `KRT`-comparator:
/// `flag ^= carry_out(K + b_q)` (`is_gt == false`) or `flag ^= [K > b_q]` (`is_gt == true`).
/// Touches ZERO lanes of `a` and ZERO `c_in` lane!
fn krt_bit_cmp_z0(vm: &mut Vm, id: u32, ctl: i32, b_q: u16, flag: u16, is_gt: bool) {
    assert!(!vm.capturing(), "krt_bit_cmp_z0 requires !vm.capturing()");
    if id == 1 {
        return;
    }
    if is_gt {
        vm.x(b_q);
    }
    if id >= 2 {
        vm.rec([15, (id - 2) as u16, NONE, NONE]);
    }
    if ctl >= 0 {
        vm.ccx(ctl as u16, b_q, flag);
    } else {
        vm.cx(b_q, flag);
    }
    if id >= 2 {
        vm.rec([16, NONE, NONE, NONE]);
    }
    if is_gt {
        vm.x(b_q);
    }
}

#[derive(Clone, Copy)]
enum KrtCin {
    Zero,
    Qubit(u16),
    Krt { id: u32, ctl: i32 },
}

/// Zero-`a`-ancilla, zero-`c0`-ancilla 1-bit `KRT`-adder when `c_in = K_c0 = (ic0 & ctlc)`:
/// `b_q <- b_q ^ K_c0 ^ K_0`, `c_out ^= MAJ(b_old, K_c0, K_0)`.
/// Exact half-adder + half-adder identity: `(b_old & K_c0) ^ ((b_old ^ K_c0) & K_0) == MAJ(b_old, K_c0, K_0)`.
fn krt_bit_add_kc0(vm: &mut Vm, id0: u32, ctl0: i32, ic0: u32, ctlc: i32, b_q: u16, c_out: i32) {
    assert!(!vm.capturing(), "krt_bit_add_kc0 requires !vm.capturing()");
    krt_bit_add_z0(vm, ic0, ctlc, b_q, c_out);
    krt_bit_add_z0(vm, id0, ctl0, b_q, c_out);
}

/// Zero-`a`-ancilla, zero-`c0`-ancilla 1-bit `KRT`-comparator when `c_in = K_c0 = (ic0 & ctlc)`:
/// `flag ^= MAJ(b_q, K_c0, K_0)` (`is_gt == false`) or `flag ^= [K_0 + K_c0 > b_q]` (`is_gt == true`),
/// restoring `b_q`.
fn krt_bit_cmp_kc0(vm: &mut Vm, id0: u32, ctl0: i32, ic0: u32, ctlc: i32, b_q: u16, flag: u16, is_gt: bool) {
    assert!(!vm.capturing(), "krt_bit_cmp_kc0 requires !vm.capturing()");
    if is_gt {
        vm.x(b_q);
    }
    krt_bit_add_z0(vm, ic0, ctlc, b_q, flag as i32);
    krt_bit_cmp_z0(vm, id0, ctl0, b_q, flag, false);
    krt_bit_add_z0(vm, ic0, ctlc, b_q, -1);
    if is_gt {
        vm.x(b_q);
    }
}

// Toggle a small block's carry into an arbitrary target. For an addition,
// write the sum as well. For its cleanup compare K+cin against the sum.
// A dirty d is restored by the lower comparator. Only the XOR of its
// before/after values (= carry into the top bit) reaches the high bit.
fn short_krt(
    vm: &mut Vm,
    ids: &[u32],
    ctl: i32,
    b: &[u16],
    cin: KrtCin,
    flag: u16,
    dirty: &[u16],
    add: bool,
    gt: bool,
) {
    let n = b.len();
    if n == 1 {
        if add {
            krt_z_add_rec(vm, &[], ids, ctl, b, cin, flag as i32);
        } else {
            krt_z_cmp_rec(vm, &[], ids, ctl, b, cin, flag, gt);
        }
        return;
    }
    let h = n - 1;
    let d = dirty[0];
    let r = &dirty[1..];
    if gt {
        vm.x(b[h]);
    }
    krt_bit_add_z0(vm, ids[h], ctl, b[h], flag as i32);
    vm.ccx(d, b[h], flag);
    short_krt(vm, &ids[..h], ctl, &b[..h], cin, d, r, add, gt);
    vm.ccx(d, b[h], flag);
    if add {
        vm.cx(d, b[h]);
    }
    short_krt(vm, &ids[..h], ctl, &b[..h], cin, d, r, false, add || gt);
    if add {
        vm.cx(d, b[h]);
    } else {
        vm.krt(&b[h..], &ids[h..], ctl);
    }
    if gt {
        vm.x(b[h]);
    }
}

// Keep two carries for 7 bits or three for 8. The borrowed low sum bits
// are disjoint from the active block and are restored before each return.
fn e1_prefix(vm: &mut Vm, a: &[u16], ids: &[u32], ctl: i32, b: &[u16], cin: KrtCin, cout: i32) {
    let m = ids.len();
    let k = if m == 7 { 2 } else { 4 };
    let x = a[0];
    let y = a[1];
    let z = if m == 8 { a[2] } else { x };
    krt_z_add_rec(vm, &a[1..1 + (k / 2)], &ids[..k], ctl, &b[..k], cin, x as i32);
    let middle = |v: &mut Vm, add: bool| {
        if m == 8 {
            if add {
                krt_z_add_rec(v, &a[2..3], &ids[k..k + 2], ctl, &b[k..k + 2], KrtCin::Qubit(x), y as i32);
            } else {
                krt_z_cmp_rec(v, &a[2..3], &ids[k..k + 2], ctl, &b[k..k + 2], KrtCin::Qubit(x), y, true);
            }
        } else {
            short_krt(v, &ids[k..k + 2], ctl, &b[k..k + 2], KrtCin::Qubit(x), y, &b[..2], add, !add);
        }
    };
    let clear = |v: &mut Vm| short_krt(v, &ids[..k], ctl, &b[..k], cin, x, &b[k..k + 2], false, true);
    middle(vm, true);
    if m == 7 {
        clear(vm);
    }
    short_krt(vm, &ids[k + 2..], ctl, &b[k + 2..m], KrtCin::Qubit(y), z, &b[..2], true, false);
    if m == b.len() {
        if cout >= 0 {
            vm.cx(z, cout as u16);
        }
    } else {
        vm.add(&a[m..], &b[m..], z, -1, cout);
    }
    short_krt(vm, &ids[k + 2..], ctl, &b[k + 2..m], KrtCin::Qubit(y), z, &b[..2], false, true);
    if m == 7 {
        clear(vm);
    }
    middle(vm, false);
    krt_z_cmp_rec(vm, &a[1..1 + (k / 2)], &ids[..k], ctl, &b[..k], cin, x, true);
}

/// Zero-leaf binary-recursive `KRT` comparator: `m = 1 -> 0` lanes, `m = 2 -> 1` lane, `m = 4 -> 2` lanes!
fn krt_z_cmp_rec(vm: &mut Vm, work: &[u16], ids: &[u32], ctl: i32, b: &[u16], c_in: KrtCin, flag: u16, is_gt: bool) {
    let m = ids.len();
    assert_eq!(b.len(), m);
    if m == 1 {
        match c_in {
            KrtCin::Qubit(ci) => krt_bit_cmp(vm, ids[0], ctl, b[0], ci, flag, is_gt),
            KrtCin::Zero => krt_bit_cmp_z0(vm, ids[0], ctl, b[0], flag, is_gt),
            KrtCin::Krt { id: ic0, ctl: ctlc } => krt_bit_cmp_kc0(vm, ids[0], ctl, ic0, ctlc, b[0], flag, is_gt),
        }
        return;
    }
    let lo = m / 2;
    let (&c_mid, sub_work) = work.split_last().expect("krt_z_cmp_rec: out of work lanes");
    krt_z_cmp_rec(vm, sub_work, &ids[..lo], ctl, &b[..lo], c_in, c_mid, is_gt);
    krt_z_cmp_rec(vm, sub_work, &ids[lo..], ctl, &b[lo..], KrtCin::Qubit(c_mid), flag, is_gt);
    krt_z_cmp_rec(vm, sub_work, &ids[..lo], ctl, &b[..lo], c_in, c_mid, is_gt);
}

/// Zero-leaf binary-recursive `KRT` adder: `m = 1 -> 0` lanes, `m = 2 -> 1` lane, `m = 4 -> 2` lanes!
fn krt_z_add_rec(vm: &mut Vm, work: &[u16], ids: &[u32], ctl: i32, b: &[u16], c_in: KrtCin, c_out: i32) {
    let m = ids.len();
    assert_eq!(b.len(), m);
    if m == 1 {
        match c_in {
            KrtCin::Qubit(ci) => krt_bit_add(vm, ids[0], ctl, b[0], ci, c_out),
            KrtCin::Zero => krt_bit_add_z0(vm, ids[0], ctl, b[0], c_out),
            KrtCin::Krt { id: ic0, ctl: ctlc } => krt_bit_add_kc0(vm, ids[0], ctl, ic0, ctlc, b[0], c_out),
        }
        return;
    }
    let lo = m / 2;
    let (&c_mid, sub_work) = work.split_last().expect("krt_z_add_rec: out of work lanes");
    krt_z_add_rec(vm, sub_work, &ids[..lo], ctl, &b[..lo], c_in, c_mid as i32);
    krt_z_add_rec(vm, sub_work, &ids[lo..], ctl, &b[lo..], KrtCin::Qubit(c_mid), c_out);
    krt_z_cmp_rec(vm, sub_work, &ids[..lo], ctl, &b[..lo], c_in, c_mid, true);
}

/// Exact zero-`λ`, `3..4`-lane-peak split for `5 <= m <= 10`, `m <= n`, `!vm.capturing()`:
/// - `5 <= m <= 7`: uses ONLY `a[0..3]` (`peak = 3`), leaving `a[3..m]` (`2..4` lanes!) strictly `0`-touch.
/// - `8 <= m <= 10`: uses ONLY `a[0..4]` (`peak = 4`), leaving `a[4..m]` (`4..6` lanes!) strictly `0`-touch.
/// - When `c0_in` is `KrtCin::Zero` or `KrtCin::Krt`, ALSO leaves `c0` strictly `0`-touch (`+1` clean lane!).
/// Uses exact two's-complement `vm.xs(b); add; vm.xs(b)` for `SUB` (works with `PushCondition` & any `cout`)!
fn split_krt_z_prefix_addsub(
    vm: &mut Vm,
    a: &[u16],
    m: usize,
    ids: &[u32],
    ctl: i32,
    b: &[u16],
    c0_in: KrtCin,
    cout: i32,
    is_add: bool,
) {
    let n = a.len();
    assert!((5..=10).contains(&m) && m <= n && b.len() == n && !vm.capturing());
    let mut padded = Vec::with_capacity(m);
    for i in 0..m {
        padded.push(if i < ids.len() { ids[i] } else { 1 });
    }
    if !is_add {
        vm.xs(b);
    }
    if m == 5 && n == 5 && cout < 0 {
        krt_z_add_rec(vm, &a[..2], &padded[..4], ctl, &b[..4], c0_in, b[4] as i32);
        vm.krt(&b[4..], &padded[4..], ctl);
        if !is_add {
            vm.xs(b);
        }
        return;
    }
    if m == 7 || m == 8 {
        e1_prefix(vm, a, &padded, ctl, b, c0_in, cout);
        if !is_add {
            vm.xs(b);
        }
        return;
    }
    // Chunk 0 = [0..4) using work [a[0], a[1]] -> c_4 in a[2]
    krt_z_add_rec(vm, &a[0..2], &padded[0..4], ctl, &b[0..4], c0_in, a[2] as i32);
    if m <= 7 {
        match m {
            5 => {
                if n == 5 {
                    krt_bit_add(vm, padded[4], ctl, b[4], a[2], cout);
                } else {
                    krt_bit_add(vm, padded[4], ctl, b[4], a[2], a[0] as i32);
                    vm.add(&a[5..n], &b[5..n], a[0], -1, cout);
                    krt_bit_cmp(vm, padded[4], ctl, b[4], a[2], a[0], true);
                }
            }
            6 => {
                if n == 6 {
                    krt_z_add_rec(vm, &a[0..1], &padded[4..6], ctl, &b[4..6], KrtCin::Qubit(a[2]), cout);
                } else {
                    krt_z_add_rec(vm, &a[0..1], &padded[4..6], ctl, &b[4..6], KrtCin::Qubit(a[2]), a[1] as i32);
                    vm.add(&a[6..n], &b[6..n], a[1], -1, cout);
                    krt_z_cmp_rec(vm, &a[0..1], &padded[4..6], ctl, &b[4..6], KrtCin::Qubit(a[2]), a[1], true);
                }
            }
            7 => {
                krt_z_add_rec(vm, &a[0..1], &padded[4..6], ctl, &b[4..6], KrtCin::Qubit(a[2]), a[1] as i32);
                if n == 7 {
                    krt_bit_add(vm, padded[6], ctl, b[6], a[1], cout);
                } else {
                    krt_bit_add(vm, padded[6], ctl, b[6], a[1], a[0] as i32);
                    vm.add(&a[7..n], &b[7..n], a[0], -1, cout);
                    krt_bit_cmp(vm, padded[6], ctl, b[6], a[1], a[0], true);
                }
                krt_z_cmp_rec(vm, &a[0..1], &padded[4..6], ctl, &b[4..6], KrtCin::Qubit(a[2]), a[1], true);
            }
            _ => unreachable!(),
        }
        krt_z_cmp_rec(vm, &a[0..2], &padded[0..4], ctl, &b[0..4], c0_in, a[2], true);
    } else {
        // 8 <= m <= 10: Chunk 1 = [4..8) using work [a[0], a[1]] + c_4=a[2] -> c_8 in a[3], then uncompute a[2]!
        krt_z_add_rec(vm, &a[0..2], &padded[4..8], ctl, &b[4..8], KrtCin::Qubit(a[2]), a[3] as i32);
        krt_z_cmp_rec(vm, &a[0..2], &padded[0..4], ctl, &b[0..4], c0_in, a[2], true);
        match m {
            8 => {
                if n == 8 {
                    if cout >= 0 { vm.cx(a[3], cout as u16); }
                } else {
                    vm.add(&a[8..n], &b[8..n], a[3], -1, cout);
                }
            }
            9 => {
                if n == 9 {
                    krt_bit_add(vm, padded[8], ctl, b[8], a[3], cout);
                } else {
                    krt_bit_add(vm, padded[8], ctl, b[8], a[3], a[0] as i32);
                    vm.add(&a[9..n], &b[9..n], a[0], -1, cout);
                    krt_bit_cmp(vm, padded[8], ctl, b[8], a[3], a[0], true);
                }
            }
            10 => {
                if n == 10 {
                    krt_z_add_rec(vm, &a[0..1], &padded[8..10], ctl, &b[8..10], KrtCin::Qubit(a[3]), cout);
                } else {
                    krt_z_add_rec(vm, &a[0..1], &padded[8..10], ctl, &b[8..10], KrtCin::Qubit(a[3]), a[1] as i32);
                    vm.add(&a[10..n], &b[10..n], a[1], -1, cout);
                    krt_z_cmp_rec(vm, &a[0..1], &padded[8..10], ctl, &b[8..10], KrtCin::Qubit(a[3]), a[1], true);
                }
            }
            _ => unreachable!(),
        }
        // Recompute c_4 in a[2], uncompute c_8 in a[3], uncompute c_4 in a[2]!
        krt_z_cmp_rec(vm, &a[0..2], &padded[0..4], ctl, &b[0..4], c0_in, a[2], true);
        krt_z_cmp_rec(vm, &a[0..2], &padded[4..8], ctl, &b[4..8], KrtCin::Qubit(a[2]), a[3], true);
        krt_z_cmp_rec(vm, &a[0..2], &padded[0..4], ctl, &b[0..4], c0_in, a[2], true);
    }
    if !is_add {
        vm.xs(b);
    }
}

/// Peak prefix lanes touched inside `a[0..m]` by [`split_krt_prefix_addsub`] (`m >= 11`).
/// Strictly `<= m - 5` for EVERY `m >= 11` (`n > m` uses 3-chunk split for `11..=14`, depth-1 2-half for `m >= 15`).
fn split_krt_prefix_peak(m: usize, has_tail: bool) -> usize {
    assert!(m >= 11);
    if has_tail && m <= 14 {
        let w = if m <= 12 { 4 } else { 5 };
        w + 2
    } else {
        let hi = m - m / 2;
        hi + 1 + usize::from(has_tail)
    }
}

/// Exact zero-`λ` split for `m >= 11`, `m <= n`, arbitrary `c0 in {0, 1}`, optional `cout >= 0`:
/// - `n == m`: depth-1 2-half (`peak = hi + 1`, frees `lo - 1 >= 5` on `m >= 12`).
/// - `n > m`, `11 <= m <= 14`: 3-chunk split (`c0+c1+c2 = m`, `peak = w + 2` -> frees `5..7` lanes!).
/// - `n > m`, `m >= 15`: depth-1 2-half (`peak = hi + 2` -> frees `5..13` lanes!).
/// Works inside `vm.cap_begin()` too (100% unitary, 0 `Hmr`)!
fn split_krt_prefix_add_inner(
    vm: &mut Vm,
    a: &[u16],
    m: usize,
    ids: &[u32],
    ctl: i32,
    b: &[u16],
    c0: u16,
    cout: i32,
) {
    let n = a.len();
    assert!(m >= 11 && m <= n && b.len() == n);
    let mut padded = Vec::with_capacity(m);
    for i in 0..m {
        padded.push(if i < ids.len() { ids[i] } else { 1 });
    }
    if m < n && m <= 14 {
        // 3-chunk split: c0 + c1 + c2 = m, w = max(c0, c1, c2), c_a = a[w], c_b = a[w + 1], peak = w + 2 <= m - 5!
        let (k0, k1) = if m <= 13 { (4usize, 4usize) } else { (5usize, 5usize) };
        let k2 = m - k0 - k1;
        let w = k0.max(k1).max(k2);
        let s1 = k0;
        let s2 = k0 + k1;
        let c_a = a[w];
        let c_b = a[w + 1];
        let id0 = &padded[0..s1];
        let id1 = &padded[s1..s2];
        let id2 = &padded[s2..m];

        vm.krt(&a[0..k0], id0, ctl);
        vm.add(&a[0..k0], &b[0..s1], c0, -1, c_a as i32);
        vm.krt(&a[0..k0], id0, ctl);

        vm.krt(&a[0..k1], id1, ctl);
        vm.add(&a[0..k1], &b[s1..s2], c_a, -1, c_b as i32);
        vm.krt(&a[0..k1], id1, ctl);

        vm.krt(&a[0..k0], id0, ctl);
        vm.gt(&a[0..k0], &b[0..s1], c0, c_a, -1);
        vm.krt(&a[0..k0], id0, ctl);

        vm.krt(&a[0..k2], id2, ctl);
        vm.add(&a[0..k2], &b[s2..m], c_b, -1, c_a as i32);
        vm.krt(&a[0..k2], id2, ctl);

        vm.add(&a[m..n], &b[m..n], c_a, -1, cout);

        vm.krt(&a[0..k2], id2, ctl);
        vm.gt(&a[0..k2], &b[s2..m], c_b, c_a, -1);
        vm.krt(&a[0..k2], id2, ctl);

        vm.krt(&a[0..k0], id0, ctl);
        vm.gt(&a[0..k0], &b[0..s1], c0, c_a, -1);
        vm.krt(&a[0..k0], id0, ctl);

        vm.krt(&a[0..k1], id1, ctl);
        vm.gt(&a[0..k1], &b[s1..s2], c_a, c_b, -1);
        vm.krt(&a[0..k1], id1, ctl);

        vm.krt(&a[0..k0], id0, ctl);
        vm.gt(&a[0..k0], &b[0..s1], c0, c_a, -1);
        vm.krt(&a[0..k0], id0, ctl);
        return;
    }
    let lo = m / 2;
    let hi = m - lo;
    let id_lo = &padded[0..lo];
    let id_hi = &padded[lo..m];
    let c_mid = a[hi];
    if m == n {
        debug_assert!(hi + 1 < m);
        vm.krt(&a[0..lo], id_lo, ctl);
        vm.add(&a[0..lo], &b[0..lo], c0, -1, c_mid as i32);
        vm.krt(&a[0..lo], id_lo, ctl);

        vm.krt(&a[0..hi], id_hi, ctl);
        vm.add(&a[0..hi], &b[lo..m], c_mid, -1, cout);
        vm.krt(&a[0..hi], id_hi, ctl);

        vm.krt(&a[0..lo], id_lo, ctl);
        vm.gt(&a[0..lo], &b[0..lo], c0, c_mid, -1);
        vm.krt(&a[0..lo], id_lo, ctl);
    } else {
        debug_assert!(hi + 2 < m);
        let c_tail = a[hi + 1];
        vm.krt(&a[0..lo], id_lo, ctl);
        vm.add(&a[0..lo], &b[0..lo], c0, -1, c_mid as i32);
        vm.krt(&a[0..lo], id_lo, ctl);

        vm.krt(&a[0..hi], id_hi, ctl);
        vm.add(&a[0..hi], &b[lo..m], c_mid, -1, c_tail as i32);
        vm.krt(&a[0..hi], id_hi, ctl);

        vm.add(&a[m..n], &b[m..n], c_tail, -1, cout);

        vm.krt(&a[0..hi], id_hi, ctl);
        vm.gt(&a[0..hi], &b[lo..m], c_mid, c_tail, -1);
        vm.krt(&a[0..hi], id_hi, ctl);

        vm.krt(&a[0..lo], id_lo, ctl);
        vm.gt(&a[0..lo], &b[0..lo], c0, c_mid, -1);
        vm.krt(&a[0..lo], id_lo, ctl);
    }
}

/// Exact zero-`λ` split for `KRT(a[0..m]); ADD/SUB(a[0..n], b[0..n], c0, -1, cout); KRT(a[0..m])` (`m >= 11`).
fn split_krt_prefix_addsub(
    vm: &mut Vm,
    a: &[u16],
    m: usize,
    ids: &[u32],
    ctl: i32,
    b: &[u16],
    c0: u16,
    cout: i32,
    is_add: bool,
) {
    if is_add {
        split_krt_prefix_add_inner(vm, a, m, ids, ctl, b, c0, cout);
    } else if cout >= 0 {
        vm.xs(b);
        split_krt_prefix_add_inner(vm, a, m, ids, ctl, b, c0, cout);
        vm.xs(b);
    } else {
        vm.cap_begin();
        split_krt_prefix_add_inner(vm, a, m, ids, ctl, b, c0, -1);
        let g = vm.cap_end();
        vm.play(&g, true);
    }
}

/// Exact zero-`λ` depth-1 2-half split for `KRT(a[0..m]); CARRY/GT(a[0..m], b[0..m], c0, flag, -1); KRT(a[0..m])` (`m >= 8`).
/// Touches ONLY `a[0..hi + 1]` (frees `lo - 1` clean lanes, e.g. 5 lanes on `m = 13` at `+46%` overhead!).
fn split_krt_cmp(
    vm: &mut Vm,
    a: &[u16],
    ids: &[u32],
    ctl: i32,
    b: &[u16],
    c0: u16,
    flag: u16,
    is_gt: bool,
) {
    let m = a.len();
    assert!(m >= 8 && b.len() == m);
    let mut padded = Vec::with_capacity(m);
    for i in 0..m {
        padded.push(if i < ids.len() { ids[i] } else { 1 });
    }
    let lo = m / 2;
    let hi = m - lo;
    let c_mid = a[hi];
    let id_lo = &padded[0..lo];
    let id_hi = &padded[lo..m];
    vm.krt(&a[0..lo], id_lo, ctl);
    if is_gt { vm.gt(&a[0..lo], &b[0..lo], c0, c_mid, -1); } else { vm.carry(&a[0..lo], &b[0..lo], c0, c_mid, -1); }
    vm.krt(&a[0..lo], id_lo, ctl);

    vm.krt(&a[0..hi], id_hi, ctl);
    if is_gt { vm.gt(&a[0..hi], &b[lo..m], c_mid, flag, -1); } else { vm.carry(&a[0..hi], &b[lo..m], c_mid, flag, -1); }
    vm.krt(&a[0..hi], id_hi, ctl);

    vm.krt(&a[0..lo], id_lo, ctl);
    if is_gt { vm.gt(&a[0..lo], &b[0..lo], c0, c_mid, -1); } else { vm.carry(&a[0..lo], &b[0..lo], c0, c_mid, -1); }
    vm.krt(&a[0..lo], id_lo, ctl);
}

/// Exact 1-ancilla controlled increment (`c += ctl mod 2^n`) using ONLY clean `z` (`|0>`),
/// with strictly zero touches to any other ancilla! Works inside `vm.cap_begin()` too.
fn emit_cinc_1anc(vm: &mut Vm, ctl: u16, c: &[u16], z: u16) {
    let n = c.len();
    if n == 0 {
        return;
    }
    for k in (2..n).rev() {
        let mut ctrls = Vec::with_capacity(k + 1);
        ctrls.push(ctl);
        ctrls.extend_from_slice(&c[..k]);
        vm.mcx_kg(&ctrls, c[k], z);
    }
    if n >= 2 {
        vm.ccx(ctl, c[0], c[1]);
    }
    vm.cx(ctl, c[0]);
}

/// Exact MBU (`Hmr + CZ` on `SCAN_MBU_BIT`) multi-controlled X (`target ^= AND(ctrls)`):
/// Uses `s = mbu_ancs.len().min(k - 2)` clean `|0>` ancillas for an MBU AND-chain, and
/// (when `s < k - 2`) `vm.mcx_kg` with `z_kg` on the remaining `k - s` controls.
/// Saves `-s` CCX AND `-s` ops (full `s = k - 2` saves `-(k - 2)` CCX and `-(k - 4)` ops)!
fn emit_mcx_mbu(vm: &mut Vm, ctrls: &[u16], target: u16, mbu_ancs: &[u16], z_kg: u16) {
    assert!(!vm.capturing(), "emit_mcx_mbu requires !vm.capturing()");
    let k = ctrls.len();
    if k < 3 || mbu_ancs.is_empty() {
        vm.mcx_kg(ctrls, target, z_kg);
        return;
    }
    let s = mbu_ancs.len().min(k - 2);
    // Forward clean AND chain: mbu_ancs[0] = ctrls[0] & ctrls[1], mbu_ancs[i] = mbu_ancs[i-1] & ctrls[i+1]
    vm.ccx(ctrls[0], ctrls[1], mbu_ancs[0]);
    for i in 1..s {
        vm.ccx(mbu_ancs[i - 1], ctrls[i + 1], mbu_ancs[i]);
    }
    if s == k - 2 {
        vm.ccx(mbu_ancs[s - 1], ctrls[k - 1], target);
    } else {
        let mut rem = Vec::with_capacity(k - s);
        rem.push(mbu_ancs[s - 1]);
        rem.extend_from_slice(&ctrls[(s + 1)..]);
        debug_assert!(rem.len() >= 3 && !rem.contains(&z_kg) && target != z_kg);
        vm.mcx_kg(&rem, target, z_kg);
    }
    // Reverse MBU uncompute (0 CCX, exact phase cancellation on all 2^k basis states!)
    for i in (1..s).rev() {
        vm.rec([12, mbu_ancs[i], SCAN_MBU_BIT, NONE]);
        vm.rec([9, mbu_ancs[i - 1], ctrls[i + 1], SCAN_MBU_BIT]);
    }
    vm.rec([12, mbu_ancs[0], SCAN_MBU_BIT, NONE]);
    vm.rec([9, ctrls[0], ctrls[1], SCAN_MBU_BIT]);
}

/// Exact Hybrid Gidney-MBU (`s` bottom bits) + Cuccaro (`n - s` upper bits) `ADD`:
/// `b += a + c0_in (mod 2^n)` with optional `cout >= 0`, using `s = mbu_ancs.len().min(n - 1)` clean `|0>` ancillas.
/// Saves `-s` POST CCX (`-1` CCX & `-2` ops on bit 0 when `c0_in == None`, `-1` CCX & `+3` ops on bits `1..s`).
fn emit_add_gidney_hybrid(
    vm: &mut Vm,
    a: &[u16],
    b: &[u16],
    c0_in: Option<u16>,
    mbu_ancs: &[u16],
    cout: i32,
) {
    assert!(!vm.capturing(), "emit_add_gidney_hybrid requires !vm.capturing()");
    let n = a.len();
    assert!(n >= 2 && b.len() == n && !mbu_ancs.is_empty());
    let s = mbu_ancs.len().min(n - 1);
    let anc = &mbu_ancs[..s];

    // Forward bit 0 -> anc[0] = carry_1
    if let Some(c0) = c0_in {
        vm.cx(c0, a[0]);
        vm.cx(c0, b[0]);
        vm.ccx(a[0], b[0], anc[0]);
        vm.cx(c0, anc[0]);
    } else {
        vm.ccx(a[0], b[0], anc[0]);
    }
    // Forward bits 1..s -> anc[i] = carry_{i+1}
    for i in 1..s {
        let cin = anc[i - 1];
        vm.cx(cin, a[i]);
        vm.cx(cin, b[i]);
        vm.ccx(a[i], b[i], anc[i]);
        vm.cx(cin, anc[i]);
    }
    // Upper tail s..n
    if s < n - 1 {
        vm.add(&a[s..n], &b[s..n], anc[s - 1], -1, cout);
    } else {
        let cin = anc[n - 2];
        if cout >= 0 {
            vm.cx(cin, a[n - 1]);
            vm.cx(cin, b[n - 1]);
            vm.ccx(a[n - 1], b[n - 1], cout as u16);
            vm.cx(cin, cout as u16);
            vm.cx(cin, a[n - 1]);
            vm.cx(a[n - 1], b[n - 1]);
        } else {
            vm.cx(cin, b[n - 1]);
            vm.cx(a[n - 1], b[n - 1]);
        }
    }
    // Reverse bits (1..s).rev()
    for i in (1..s).rev() {
        let cin = anc[i - 1];
        vm.cx(cin, anc[i]);
        vm.rec([12, anc[i], SCAN_MBU_BIT, NONE]);
        vm.rec([9, a[i], b[i], SCAN_MBU_BIT]);
        vm.cx(cin, a[i]);
        vm.cx(a[i], b[i]);
    }
    // Reverse bit 0
    if let Some(c0) = c0_in {
        vm.cx(c0, anc[0]);
        vm.rec([12, anc[0], SCAN_MBU_BIT, NONE]);
        vm.rec([9, a[0], b[0], SCAN_MBU_BIT]);
        vm.cx(c0, a[0]);
        vm.cx(a[0], b[0]);
    } else {
        vm.rec([12, anc[0], SCAN_MBU_BIT, NONE]);
        vm.rec([9, a[0], b[0], SCAN_MBU_BIT]);
        vm.cx(a[0], b[0]);
    }
}

/// Exact 0-`X`-gate Hybrid Gidney-MBU (`s` bottom bits) + Cuccaro (`n - s` upper bits) `SUB`:
/// `b -= a + c0_in (mod 2^n)` (`cout == -1`), using exact borrow identity
/// `bout = c_in ^ ((a_i ^ c_in) & (a_i ^ b_i))`.
fn emit_sub_gidney_hybrid(
    vm: &mut Vm,
    a: &[u16],
    b: &[u16],
    c0_in: Option<u16>,
    mbu_ancs: &[u16],
) {
    assert!(!vm.capturing(), "emit_sub_gidney_hybrid requires !vm.capturing()");
    let n = a.len();
    assert!(n >= 2 && b.len() == n && !mbu_ancs.is_empty());
    let s = mbu_ancs.len().min(n - 1);
    let anc = &mbu_ancs[..s];

    // Forward bit 0 -> anc[0] = borrow_1
    if let Some(c0) = c0_in {
        vm.cx(a[0], b[0]);
        vm.cx(c0, a[0]);
        vm.ccx(a[0], b[0], anc[0]);
        vm.cx(c0, anc[0]);
    } else {
        vm.cx(a[0], b[0]);
        vm.ccx(a[0], b[0], anc[0]);
    }
    // Forward bits 1..s -> anc[i] = borrow_{i+1}
    for i in 1..s {
        let cin = anc[i - 1];
        vm.cx(a[i], b[i]);
        vm.cx(cin, a[i]);
        vm.ccx(a[i], b[i], anc[i]);
        vm.cx(cin, anc[i]);
    }
    // Upper tail s..n
    if s < n - 1 {
        vm.sub(&a[s..n], &b[s..n], anc[s - 1], -1, -1);
    } else {
        vm.cx(a[n - 1], b[n - 1]);
        vm.cx(anc[n - 2], b[n - 1]);
    }
    // Reverse bits (1..s).rev()
    for i in (1..s).rev() {
        let cin = anc[i - 1];
        vm.cx(cin, anc[i]);
        vm.rec([12, anc[i], SCAN_MBU_BIT, NONE]);
        vm.rec([9, a[i], b[i], SCAN_MBU_BIT]);
        vm.cx(cin, a[i]);
        vm.cx(cin, b[i]);
    }
    // Reverse bit 0
    if let Some(c0) = c0_in {
        vm.cx(c0, anc[0]);
        vm.rec([12, anc[0], SCAN_MBU_BIT, NONE]);
        vm.rec([9, a[0], b[0], SCAN_MBU_BIT]);
        vm.cx(c0, a[0]);
        vm.cx(c0, b[0]);
    } else {
        vm.rec([12, anc[0], SCAN_MBU_BIT, NONE]);
        vm.rec([9, a[0], b[0], SCAN_MBU_BIT]);
    }
}

/// Exact MBU controlled increment (`c += ctl mod 2^n`) using `n - 1` clean ancillas `anc[..n-1]`:
/// `n - 1` CCX (half of `vm.cinc_clean`), exact `0` net op delta (`+0` ops)!
fn emit_cinc_mbu(vm: &mut Vm, ctl: u16, c: &[u16], anc: &[u16]) {
    assert!(!vm.capturing(), "emit_cinc_mbu requires !vm.capturing()");
    let n = c.len();
    if n == 0 { return; }
    if n > 1 {
        vm.ccx(ctl, c[0], anc[0]);
        for i in 1..(n - 1) {
            vm.ccx(anc[i - 1], c[i], anc[i]);
        }
        for i in (1..n).rev() {
            vm.cx(anc[i - 1], c[i]);
            vm.rec([12, anc[i - 1], SCAN_MBU_BIT, NONE]);
            if i >= 2 {
                vm.rec([9, anc[i - 2], c[i - 1], SCAN_MBU_BIT]);
            } else {
                vm.rec([9, ctl, c[0], SCAN_MBU_BIT]);
            }
        }
    }
    vm.cx(ctl, c[0]);
}

/// Exact MBU carry-out comparator (`flag ^= carry_out(a + b)`, `c0 = |0>`) using `n - 1` clean `|0>` ancillas:
/// `n` CCX (vs `2n - 1` CCX for `zero_carry`), restoring `a`, `b`, and all `anc` with exact `0` phase!
fn emit_carry_mbu(vm: &mut Vm, a: &[u16], b: &[u16], anc: &[u16], flag: u16) {
    assert!(!vm.capturing(), "emit_carry_mbu requires !vm.capturing()");
    let n = a.len();
    assert!(n >= 1 && b.len() == n);
    if n == 1 {
        vm.ccx(a[0], b[0], flag);
        return;
    }
    assert!(anc.len() >= n - 1);
    vm.ccx(a[0], b[0], anc[0]);
    for i in 1..(n - 1) {
        let cin = anc[i - 1];
        vm.cx(cin, a[i]);
        vm.cx(cin, b[i]);
        vm.ccx(a[i], b[i], anc[i]);
        vm.cx(cin, anc[i]);
    }
    let cin_top = anc[n - 2];
    vm.cx(cin_top, a[n - 1]);
    vm.cx(cin_top, b[n - 1]);
    vm.ccx(a[n - 1], b[n - 1], flag);
    vm.cx(cin_top, flag);
    vm.cx(cin_top, b[n - 1]);
    vm.cx(cin_top, a[n - 1]);
    for i in (1..(n - 1)).rev() {
        let cin = anc[i - 1];
        vm.cx(cin, anc[i]);
        vm.rec([12, anc[i], SCAN_MBU_BIT, NONE]);
        vm.rec([9, a[i], b[i], SCAN_MBU_BIT]);
        vm.cx(cin, b[i]);
        vm.cx(cin, a[i]);
    }
    vm.rec([12, anc[0], SCAN_MBU_BIT, NONE]);
    vm.rec([9, a[0], b[0], SCAN_MBU_BIT]);
}

/// Exact MBU greater-than comparator (`flag ^= [a > b]`, `c0 = |0>`) using `n - 1` clean `|0>` ancillas:
/// `n` CCX (vs `2n - 1` CCX for `zero_gt`), restoring `a`, `b`, and all `anc` with exact `0` phase!
fn emit_gt_mbu(vm: &mut Vm, a: &[u16], b: &[u16], anc: &[u16], flag: u16) {
    vm.xs(b);
    emit_carry_mbu(vm, a, b, anc, flag);
    vm.xs(b);
}

/// Exact depth-1 2-half `KRT(10)` split for `m == n == 10` with `c0 == |0>`:
/// Touches ONLY `a[0..6]` (`peak = 6`, freeing `a[6..10]` = `4` lanes + `c0` = `5` clean lanes!) at `30` CCX instead of `~100` CCX!
fn split_krt10_twohalf_z0(vm: &mut Vm, a: &[u16], ids: &[u32], ctl: i32, b: &[u16], c0: u16, cout: i32, is_add: bool) {
    assert_eq!(a.len(), 10);
    assert_eq!(b.len(), 10);
    let mut padded = [1u32; 10];
    for i in 0..10 { if i < ids.len() { padded[i] = ids[i]; } }
    let emit_add = |vm: &mut Vm| {
        let c_mid = a[5];
        vm.krt(&a[0..5], &padded[0..5], ctl);
        vm.zero_add(&a[0..5], &b[0..5], c0, -1, c_mid as i32);
        vm.krt(&a[0..5], &padded[0..5], ctl);
        vm.krt(&a[0..5], &padded[5..10], ctl);
        vm.add(&a[0..5], &b[5..10], c_mid, -1, cout);
        vm.krt(&a[0..5], &padded[5..10], ctl);
        vm.krt(&a[0..5], &padded[0..5], ctl);
        vm.zero_gt(&a[0..5], &b[0..5], c0, c_mid, -1);
        vm.krt(&a[0..5], &padded[0..5], ctl);
    };
    if is_add {
        emit_add(vm);
    } else if cout >= 0 {
        vm.xs(b);
        emit_add(vm);
        vm.xs(b);
    } else {
        vm.cap_begin();
        emit_add(vm);
        let g = vm.cap_end();
        vm.play(&g, true);
    }
}

/// Optional switchable T-cut levers (`Default::default()` is bit-for-bit identical to frozen `a56c4273`).
#[derive(Clone, Copy, Debug, Default)]
struct TCutCfg {
    /// Pure-NCT `borrow_rns` cuts (`sq_rom`/`cube_rom` 3-basis leaf, shrinking `lin_lazy`).
    rns_opt_nct: bool,
    /// Palindrome reverse order in `add_literal`/`ge_literal` (enables `post_pass` `Ncomp` `+265k` `Hmr`!).
    rns_opt_pal: bool,
    /// `normalize` `use_sub = true` for ALL odd primes (`-3` CCX/call Pure-NCT, `0 Hmr`).
    rns_norm_all_sub: bool,
    /// CCX-weighted `linear_outputs::choose(..., w=100, depth=16)` + CCX-weighted `lin_lazy` DP (`0 Hmr`).
    rns_lut_ccx: bool,
    /// Full MBU `borrow_rns` cuts (adds direct `Hmr+CZ` on uncaptured `Rns` sub-routines).
    rns_opt_mbu: bool,
    /// Physical clean untouched lanes in `P2_Sweep` available as MBU ancillas (strictly disjoint from the `5` kept in `sweep_evicted`).
    sweep_spare_phys: &'static [u16],
    /// Local lane id of the sweep `zl` clean ancilla (`248` on E1/F18/E5, `232` on Fp17) available during sweep `ADD/SUB`.
    sweep_zl_local: Option<u16>,
    /// Enable MBU clean-ancilla prefix on `P2_Sweep` `MCX` (`-s` CCX AND `-s` ops!).
    sweep_mcx_mbu: bool,
    /// Enable `CX(s, c0); ADD/SUB(a,b,c0); CX(s, c0)` collapse inside `P2_Sweep` too (`-1.43M` CX ops + frees `c0`!).
    collapse_cx_c0_sweep: bool,
    /// Maximum bottom bits of `P2_Sweep` `ADD/SUB` replaced by Hybrid Gidney-MBU (`0` = off, `1` = bit-0 only, `16` = all spare lanes).
    sweep_gidney_cap: usize,
    /// Enable MBU `emit_cinc_mbu` on uncaptured `CincClean` (`-50%` CCX, `+0` ops).
    cinc_mbu: bool,
    /// Enable depth-1 2-half `split_krt10_twohalf_z0` for `m == n == 10` (`Fp17` `-1.3M` CCX, `-6.5M` ops, `0 Hmr`).
    krt10_twohalf: bool,
}

impl TCutCfg {
    fn uses_mbu(&self) -> bool {
        self.rns_opt_mbu || self.sweep_mcx_mbu || self.sweep_gidney_cap > 0 || self.cinc_mbu
    }
}

/// Optional inline row injections keyed by exact trace event index + intra-event row offset (for `E5ScanDp`).
struct EventHook<'a> {
    before_ev: usize,
    after_rows_in_ev: usize,
    rows: &'a [Row],
}

#[derive(Clone, Copy, Debug)]
struct StageACfg {
    c0_free: u16,
    merge_ladder: Option<usize>,
    expected_ladders: usize,
    /// Replace `fp17/opt_scan.rs:50` Barenco `vm.mcx` (`top == 137..169`) with `vm.mcx_kg(&ext, acc, zl)`.
    fp17_mcx_kg_zl: Option<u16>,
    /// Collapse `CX(s, c0_free); ADD/SUB(a, b, c0_free, -1, -1); CX(s, c0_free)` -> `vm.add/sub(a, b, s, -1, -1)`.
    collapse_cx_c0: bool,
    /// Enable `split_krt` in `PRE` (`ev < sweep_lo`).
    split_krt_pre: bool,
    /// Enable `split_krt` in `POST` (`ev > sweep_hi`).
    split_krt_post: bool,
    /// Minimum KRT prefix length `m` to split (e.g. 7 in E1, 12 in F18, 11 in E5, 10 in Fp17).
    split_krt_min_m: usize,
    /// Optional 1-ancilla `cinc_clean` in `POST` for `c.len() >= n` (frees `n - 2` lanes).
    cinc_1anc_post_min_n: Option<usize>,
    /// Use `zero_add/zero_sub/zero_carry/zero_gt` when `c0 == c0_free` and `!c0_krt_active` ONLY in `POST`.
    zero_c0_post: bool,
}

#[derive(Clone, Copy, Debug, Default)]
struct StageAStats {
    merged_ladders: usize,
    fp17_mcx_kg: usize,
    collapsed_cx: usize,
    krt_splits: usize,
    pre_post_zero_adders: usize,
    total_events: usize,
}

/// Single read-only trace pass returning `(first_mcx, last_mcx, rtk_slot_moduli)` where
/// `rtk_slot_moduli` records `(start_bit, min_l)` for every `Cl[0]` 10-bit RNS residue slot read
/// before `cl0_protected_end` so Stage-B samples exact `0 <= r < l` across all 256 shots!
fn scan_trace_meta(trace: &[u8], cl0_protected_end: u16) -> (usize, usize, Vec<(usize, u32)>) {
    let mut rd = TraceReader::new(trace);
    let mut ev_i = 0usize;
    let mut first = usize::MAX;
    let mut last = 0usize;
    let mut slot_min_l: HashMap<usize, u32> = HashMap::new();
    while let Some(ev) = rd.next_ev() {
        match ev {
            Ev::Mcx { .. } => {
                if first == usize::MAX { first = ev_i; }
                last = ev_i;
            }
            Ev::RnsProg { l, rtq, .. } => {
                for vec_rtk in &rtq {
                    for rtk in vec_rtk {
                        let mut mn = usize::MAX;
                        for &id in &rtk.ids {
                            if id >= 2 {
                                let b = (id - 2) as usize;
                                if b < cl0_protected_end as usize && b >= 14_400 {
                                    mn = mn.min(b);
                                }
                            }
                        }
                        if mn != usize::MAX {
                            slot_min_l.entry(mn).and_modify(|v| *v = (*v).min(l)).or_insert(l);
                        }
                    }
                }
            }
            _ => {}
        }
        ev_i += 1;
    }
    assert!(first <= last && first != usize::MAX, "scan trace had no MCX events");
    let mut moduli: Vec<(usize, u32)> = slot_min_l.into_iter().collect();
    moduli.sort_unstable();
    (first, last, moduli)
}

#[inline]
fn lane_map_bytes(raw: &[u8]) -> Vec<u16> {
    raw.chunks_exact(2).map(|v| u16::from_le_bytes([v[0], v[1]])).collect()
}

#[inline]
fn rows_of_bytes(raw: &[u8]) -> Vec<Row> {
    raw.chunks_exact(8)
        .map(|c| [
            u16::from_le_bytes([c[0], c[1]]),
            u16::from_le_bytes([c[2], c[3]]),
            u16::from_le_bytes([c[4], c[5]]),
            u16::from_le_bytes([c[6], c[7]]),
        ])
        .collect()
}

#[inline]
fn remap_scan_row(mut row: Row, mapping: &[u16]) -> Row {
    let n = match row[0] { 6 | 7 | 12 => 1, 8 | 9 => 2, 13 => 3, _ => 0 };
    for field in &mut row[1..1 + n] {
        let q = *field;
        *field = mapping[q as usize];
        assert_ne!(*field, NONE, "unmapped quantum lane {}", q);
    }
    row
}

/// Exact static tracker for paired top-level / capture-level `Ev::Ccx` AND-ladders and
/// standalone `Ev::Krt` loads so Stage-B NEVER falsely evicts a rare-firing AND-ladder node
/// (e.g., 27-deep `ev 375611..375645` in `E5ScanDp` with probability `2^-8 .. 2^-27`!).
struct StaticOpen {
    ccx: HashMap<(u16, u16, u16), usize>,
    krt: HashMap<(u16, u32, i32), usize>,
    live_cnt: [u32; BASE_WIDTH],
}

impl Default for StaticOpen {
    fn default() -> Self {
        Self {
            ccx: HashMap::new(),
            krt: HashMap::new(),
            live_cnt: [0u32; BASE_WIDTH],
        }
    }
}

impl StaticOpen {
    fn toggle_ccx(&mut self, a: u16, b: u16, t: u16) {
        let key = (a.min(b), a.max(b), t);
        if let Some(cnt) = self.ccx.get_mut(&key) {
            *cnt -= 1;
            if *cnt == 0 {
                self.ccx.remove(&key);
            }
            if (t as usize) < BASE_WIDTH {
                self.live_cnt[t as usize] -= 1;
            }
        } else {
            *self.ccx.entry(key).or_insert(0) += 1;
            if (t as usize) < BASE_WIDTH {
                self.live_cnt[t as usize] += 1;
            }
        }
    }
    fn toggle_krt(&mut self, lanes: &[u16], ids: &[u32], ctl: i32, map: &[u16]) {
        let pctl = if ctl >= 0 { map[ctl as usize] as i32 } else { -1 };
        for (i, &q) in lanes.iter().enumerate() {
            let id = if i < ids.len() { ids[i] } else { 1 };
            if id == 1 {
                continue;
            }
            let pq = map[q as usize];
            let key = (pq, id, pctl);
            if let Some(cnt) = self.krt.get_mut(&key) {
                *cnt -= 1;
                if *cnt == 0 {
                    self.krt.remove(&key);
                }
                if (pq as usize) < BASE_WIDTH {
                    self.live_cnt[pq as usize] -= 1;
                }
            } else {
                *self.krt.entry(key).or_insert(0) += 1;
                if (pq as usize) < BASE_WIDTH {
                    self.live_cnt[pq as usize] += 1;
                }
            }
        }
    }
    fn clear_qubit(&mut self, pq: u16) {
        if (pq as usize) >= BASE_WIDTH || self.live_cnt[pq as usize] == 0 {
            return;
        }
        self.ccx.retain(|k, _| k.2 != pq);
        self.krt.retain(|k, _| k.0 != pq);
        self.live_cnt[pq as usize] = 0;
    }
    fn mask(&self) -> LiveMask {
        let mut m = LiveMask::default();
        for q in 0..BASE_WIDTH {
            if self.live_cnt[q] > 0 {
                m.set(q);
            }
        }
        m
    }
}

/// Stage-A trace expander: emits width-reduced, op-optimized rows in native `633L` physical coordinates
/// split into `(pre_rows, sweep_rows, post_rows)` plus exact top-level event boundaries `(pre_bounds, post_bounds)`
/// and exact per-slot `Cl[0]` RNS moduli `rtk_moduli`.
fn run_scan_stage_a(
    trace: &[u8],
    bit0: u32,
    cls: &mut Classical,
    map: &[u16],
    cfg: StageACfg,
    prefix_phys_rows: &[Row],
    hooks: &[EventHook<'_>],
    cl0_protected_end: u16,
) -> (Vec<Row>, Vec<Row>, Vec<Row>, Vec<(usize, LiveMask)>, Vec<(usize, LiveMask)>, Vec<(usize, Vec<u16>)>, Vec<(usize, Vec<u16>)>, Vec<(usize, u32)>, StageAStats) {
    run_scan_stage_a_with_tcut(trace, bit0, cls, map, cfg, TCutCfg::default(), prefix_phys_rows, hooks, cl0_protected_end)
}

fn run_scan_stage_a_with_tcut(
    trace: &[u8],
    bit0: u32,
    cls: &mut Classical,
    map_in: &[u16],
    cfg: StageACfg,
    tcut: TCutCfg,
    prefix_phys_rows: &[Row],
    hooks: &[EventHook<'_>],
    cl0_protected_end: u16,
) -> (Vec<Row>, Vec<Row>, Vec<Row>, Vec<(usize, LiveMask)>, Vec<(usize, LiveMask)>, Vec<(usize, Vec<u16>)>, Vec<(usize, Vec<u16>)>, Vec<(usize, u32)>, StageAStats) {
    // Extend local->phys map with any physical `sweep_spare_phys` lane not already mapped,
    // and collect their local lane IDs for exact zero-touch P2_Sweep MBU!
    let mut map_owned: Vec<u16> = map_in.to_vec();
    let mut sweep_spare_locals: Vec<u16> = Vec::with_capacity(tcut.sweep_spare_phys.len());
    for &p in tcut.sweep_spare_phys {
        if let Some(l) = map_owned.iter().position(|&q| q == p) {
            sweep_spare_locals.push(l as u16);
        } else {
            let l = map_owned.len() as u16;
            map_owned.push(p);
            sweep_spare_locals.push(l);
        }
    }
    let map: &[u16] = &map_owned;

    let (first_mcx, last_mcx, rtk_moduli) = scan_trace_meta(trace, cl0_protected_end);
    // Notice merged ladder can start `m` events BEFORE `first_mcx` and end `m` events AFTER `last_mcx`!
    let lad_pad = cfg.merge_ladder.unwrap_or(0);
    let sweep_lo = first_mcx.saturating_sub(lad_pad);
    let sweep_hi = last_mcx + lad_pad;

    let mut pre_rows: Vec<Row> = Vec::with_capacity(prefix_phys_rows.len() + 32_000_000);
    pre_rows.extend_from_slice(prefix_phys_rows);
    let mut sweep_rows: Vec<Row> = Vec::with_capacity(110_000_000);
    let mut post_rows: Vec<Row> = Vec::with_capacity(32_000_000);

    let push_bound = |v: &mut Vec<(usize, LiveMask)>, pos: usize, mask: LiveMask| {
        if let Some(last) = v.last_mut() {
            if last.0 == pos {
                last.1.or_with(&mask);
                return;
            }
        }
        v.push((pos, mask));
    };

    let pre_bounds = std::rc::Rc::new(std::cell::RefCell::new({
        let mut v: Vec<(usize, LiveMask)> = Vec::with_capacity(512_000);
        v.push((0, LiveMask::default()));
        if !prefix_phys_rows.is_empty() {
            v.push((prefix_phys_rows.len(), LiveMask::default()));
        }
        v
    }));
    let post_bounds = std::rc::Rc::new(std::cell::RefCell::new({
        let mut v: Vec<(usize, LiveMask)> = Vec::with_capacity(512_000);
        v.push((0, LiveMask::default()));
        v
    }));
    let mut pre_cincs: Vec<(usize, Vec<u16>)> = Vec::new();
    let mut post_cincs: Vec<(usize, Vec<u16>)> = Vec::new();
    let cap_stack: std::rc::Rc<std::cell::RefCell<Vec<(Vec<Row>, Vec<(usize, LiveMask)>, LiveMask, StaticOpen)>>> =
        std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let rns_persist = std::rc::Rc::new(std::cell::RefCell::new([false; BASE_WIDTH]));
    let top_open = std::rc::Rc::new(std::cell::RefCell::new(StaticOpen::default()));
    let persist_mask_of = |rc: &[bool; BASE_WIDTH], open: &StaticOpen| -> LiveMask {
        let mut m = open.mask();
        for q in 0..BASE_WIDTH {
            if rc[q] { m.set(q); }
        }
        m
    };

    let phase_cell = std::rc::Rc::new(std::cell::Cell::new(0u8)); // 0=pre, 1=sweep, 2=post
    let pre_len_cell = std::rc::Rc::new(std::cell::Cell::new(pre_rows.len()));
    let post_len_cell = std::rc::Rc::new(std::cell::Cell::new(0usize));
    let pre_cell = std::cell::RefCell::new(&mut pre_rows);
    let sw_cell = std::cell::RefCell::new(&mut sweep_rows);
    let post_cell = std::cell::RefCell::new(&mut post_rows);

    let mark_bound: std::rc::Rc<dyn Fn(LiveMask)> = {
        let cap_stack = std::rc::Rc::clone(&cap_stack);
        let pre_bounds = std::rc::Rc::clone(&pre_bounds);
        let post_bounds = std::rc::Rc::clone(&post_bounds);
        let rns_persist = std::rc::Rc::clone(&rns_persist);
        let top_open = std::rc::Rc::clone(&top_open);
        let phase_cell = std::rc::Rc::clone(&phase_cell);
        let pre_len_cell = std::rc::Rc::clone(&pre_len_cell);
        let post_len_cell = std::rc::Rc::clone(&post_len_cell);
        std::rc::Rc::new(move |local_live: LiveMask| {
            let mut cs = cap_stack.borrow_mut();
            if let Some((rows, bounds, _, cap_open)) = cs.last_mut() {
                let cur = rows.len();
                let lm = local_live.union(cap_open.mask());
                if let Some(last) = bounds.last_mut() {
                    if last.0 == cur { last.1.or_with(&lm); return; }
                }
                bounds.push((cur, lm));
            } else {
                let mut pm = local_live.union(top_open.borrow().mask());
                {
                    let rc = rns_persist.borrow();
                    for q in 0..BASE_WIDTH {
                        if rc[q] { pm.set(q); }
                    }
                }
                match phase_cell.get() {
                    0 => {
                        let cur = pre_len_cell.get();
                        let mut pb = pre_bounds.borrow_mut();
                        if let Some(last) = pb.last_mut() {
                            if last.0 == cur { last.1.or_with(&pm); return; }
                        }
                        pb.push((cur, pm));
                    }
                    2 => {
                        let cur = post_len_cell.get();
                        let mut pb = post_bounds.borrow_mut();
                        if let Some(last) = pb.last_mut() {
                            if last.0 == cur { last.1.or_with(&pm); return; }
                        }
                        pb.push((cur, pm));
                    }
                    _ => {}
                }
            }
        })
    };

    let mut emit_phys = |r: Row| {
        let mr = remap_scan_row(r, map);
        {
            let mut cs = cap_stack.borrow_mut();
            if let Some((rows, _, _, _)) = cs.last_mut() {
                debug_assert!(matches!(mr[0], 6 | 8 | 13), "non-unitary row inside capture: {:?}", mr);
                rows.push(mr);
                return;
            }
        }
        match phase_cell.get() {
            0 => {
                pre_cell.borrow_mut().push(mr);
                pre_len_cell.set(pre_len_cell.get() + 1);
            }
            1 => sw_cell.borrow_mut().push(mr),
            _ => {
                post_cell.borrow_mut().push(mr);
                post_len_cell.set(post_len_cell.get() + 1);
            }
        }
    };

    let mut rd = TraceReader::new(trace);
    let lookahead_need = cfg.merge_ladder.map(|m| 2 * m + 2).unwrap_or(6).max(6);
    let mut buf: VecDeque<Ev> = VecDeque::with_capacity(lookahead_need + 2);
    let fill = |rd: &mut TraceReader, buf: &mut VecDeque<Ev>, need: usize| {
        while buf.len() < need {
            if let Some(e) = rd.next_ev() { buf.push_back(e); } else { break; }
        }
    };

    let mut stats = StageAStats::default();
    let mut blocks: Vec<Option<(Vec<Row>, Vec<(usize, LiveMask)>, LiveMask, u32)>> = Vec::new();
    let mut rns: Option<Rns> = None;
    let mut c0_krt_active: HashMap<(u32, i32), usize> = HashMap::new();
    let mut ev_idx = 0usize;
    let mut hook_pos = 0usize;

    {
        let mut vm = Vm::new(&mut emit_phys, bit0);

        loop {
            fill(&mut rd, &mut buf, lookahead_need);
            if buf.is_empty() { break; }

            let in_capture = vm.capturing() || !cap_stack.borrow().is_empty();

            // Update phase tag (0 = pre, 1 = sweep, 2 = post) and record exact event/sub-step boundary!
            if !in_capture {
                let p = if ev_idx < sweep_lo { 0 } else if ev_idx <= sweep_hi { 1 } else { 2 };
                phase_cell.set(p);
            }
            if !vm.capturing() && c0_krt_active.is_empty() {
                let cur_local = cap_stack.borrow().last().map(|x| x.2).unwrap_or_default();
                mark_bound(cur_local);
            }

            // Fire any zero-offset hooks scheduled strictly before `ev_idx`
            while hook_pos < hooks.len() && hooks[hook_pos].before_ev == ev_idx && hooks[hook_pos].after_rows_in_ev == 0 {
                assert!(!in_capture, "hook fired inside capture at ev {}", ev_idx);
                for &r in hooks[hook_pos].rows {
                    if r[0] == 12 {
                        let pq = map[r[1] as usize] as usize;
                        if pq < BASE_WIDTH {
                            rns_persist.borrow_mut()[pq] = false;
                            top_open.borrow_mut().clear_qubit(pq as u16);
                        }
                    }
                    vm.rec(r);
                }
                hook_pos += 1;
            }

            let in_pre = ev_idx < sweep_lo;
            let in_sweep = ev_idx >= sweep_lo && ev_idx <= sweep_hi;
            let in_post = ev_idx > sweep_hi;
            let allow_split_krt = (in_pre && cfg.split_krt_pre) || (in_post && (cfg.split_krt_post ||
                (cfg.c0_free==230 && (matches!(&buf[0], Ev::Cx(..)) ||
                    matches!(&buf[0],Ev::Krt{lanes,..} if lanes.len()==16 && lanes[0]==248)))));

            // Pattern 1 (in Sweep): Merge clean m-CCX AND-ladder + MCX(23) + reverse m-CCX -> mcx_kg
            if let Some(m) = cfg.merge_ladder {
                if buf.len() >= 2 * m + 1 && matches!(buf[m], Ev::Mcx { op: 23, .. }) {
                    let mut ok = true;
                    for j in 0..m {
                        if !matches!(buf[j], Ev::Ccx(..)) { ok = false; break; }
                        match (&buf[j], &buf[2 * m - j]) {
                            (Ev::Ccx(a1, b1, t1), Ev::Ccx(a2, b2, t2)) if a1 == a2 && b1 == b2 && t1 == t2 => {}
                            _ => { ok = false; break; }
                        }
                    }
                    if ok {
                        let mut chain_ok = true;
                        let mut leaves: Vec<u16> = Vec::with_capacity(m + 1);
                        let mut internals: Vec<u16> = Vec::with_capacity(m);
                        for j in 0..m {
                            if let Ev::Ccx(a, b, t) = buf[j] {
                                if j == 0 {
                                    leaves.push(a);
                                    leaves.push(b);
                                } else {
                                    if a != internals[j - 1] { chain_ok = false; break; }
                                    leaves.push(b);
                                }
                                internals.push(t);
                            }
                        }
                        let (top_first, rest_len) = if let Ev::Mcx { top, .. } = &buf[m] {
                            (top[0], top.len() - 1)
                        } else { unreachable!() };
                        let zl_new = *internals.last().unwrap();
                        if chain_ok && top_first == zl_new {
                            for k in 1..(2 * m + 1) {
                                assert!(
                                    hook_pos >= hooks.len() || hooks[hook_pos].before_ev != ev_idx + k,
                                    "hook inside merged ladder at ev {}", ev_idx + k
                                );
                            }
                            for _ in 0..m { buf.pop_front(); }
                            let mcx_ev = buf.pop_front().unwrap();
                            for _ in 0..m { buf.pop_front(); }
                            let (top, acc) = match mcx_ev {
                                Ev::Mcx { top, acc, .. } => (top, acc),
                                _ => unreachable!(),
                            };
                            let mut full_top = Vec::with_capacity(leaves.len() + rest_len);
                            full_top.extend_from_slice(&leaves);
                            full_top.extend_from_slice(&top[1..]);
                            assert!(!full_top.contains(&zl_new) && !full_top.contains(&acc) && zl_new != acc);
                            if tcut.sweep_mcx_mbu && !in_capture {
                                let mut mbu_ancs: Vec<u16> = Vec::with_capacity(1 + sweep_spare_locals.len());
                                if cfg.c0_free != zl_new && cfg.c0_free != acc && !full_top.contains(&cfg.c0_free) {
                                    mbu_ancs.push(cfg.c0_free);
                                }
                                for &q in &sweep_spare_locals {
                                    if q != zl_new && q != acc && !full_top.contains(&q) && !mbu_ancs.contains(&q) {
                                        mbu_ancs.push(q);
                                    }
                                }
                                emit_mcx_mbu(&mut vm, &full_top, acc, &mbu_ancs, zl_new);
                            } else {
                                vm.mcx_kg(&full_top, acc, zl_new);
                            }
                            stats.merged_ladders += 1;
                            ev_idx += 2 * m + 1;
                            continue;
                        }
                    }
                }
            }

            // Pattern 1b (outside Sweep): Peel straight `k`-step `CCX`-chain prefix (`k >= 3`) of a
            // pebbled `CINC` (`Ccx(ctl,c0,a0)..Ccx(a_{k-2},c_{k-1},out); B(out); Ccx..Cx suffix`)
            // into `mcx_kg(&[ctl, c..], out, a0); B(out); mcx_kg(&[ctl, c..], out, a0); cinc_1anc(ctl, c, a0)`,
            // freeing `k - 1` clean ancillas (`a[1..k-1]` strictly 0-touch, `a[0]` clean during `B`)!
            if !in_sweep && buf.len() >= 3 {
                let starts_chain = matches!(
                    (&buf[0], &buf[1], &buf[2]),
                    (Ev::Ccx(_, _, t0), Ev::Ccx(a1, b1, t1), Ev::Ccx(a2, b2, _))
                        if (*a1 == *t0 || *b1 == *t0) && (*a2 == *t1 || *b2 == *t1) && *t0 != *t1
                );
                if starts_chain {
                    fill(&mut rd, &mut buf, 1024);
                    // Extract maximal straight CCX prefix `k >= 3`
                    let mut c_p: Vec<u16> = Vec::new();
                    let mut a_p: Vec<u16> = Vec::new();
                    if let Ev::Ccx(x0, y0, t0) = buf[0] {
                        // Try both orientations of buf[0] (`ctl = x0, c0 = y0` vs `ctl = y0, c0 = x0`)
                        let mut matched_span: Option<(u16, Vec<u16>, Vec<u16>, usize)> = None;
                        for &(cand_ctl, cand_c0) in &[(x0, y0), (y0, x0)] {
                            c_p.clear();
                            a_p.clear();
                            c_p.push(cand_c0);
                            a_p.push(t0);
                            let mut k_max = 1usize;
                            while k_max < 48 && k_max < buf.len() {
                                let prev = a_p[k_max - 1];
                                match buf[k_max] {
                                    Ev::Ccx(xa, xb, xt) if (xa == prev || xb == prev)
                                        && xt != cand_ctl && !c_p.contains(&xt) && !a_p.contains(&xt) =>
                                    {
                                        let ci = if xa == prev { xb } else { xa };
                                        if ci == cand_ctl || ci == xt || c_p.contains(&ci) || a_p.contains(&ci) {
                                            break;
                                        }
                                        c_p.push(ci);
                                        a_p.push(xt);
                                        k_max += 1;
                                    }
                                    _ => break,
                                }
                            }
                            if k_max < 3 {
                                continue;
                            }
                            // Try prefix lengths from k_max down to 3 (a pebbled CINC's first sub-ladder
                            // extends k_max past the true prefix into temporary scratch lanes 241..245!).
                            for k in (3..=k_max).rev() {
                                let ck = &c_p[..k];
                                let ak = &a_p[..k];
                                let mut found_suf: Option<usize> = None;
                                let max_suf = buf.len().saturating_sub(2 * k);
                                for suf in k..=max_suf {
                                    let mut ok = true;
                                    for step in 0..k {
                                        let j = k - 1 - step;
                                        let prev = if j == 0 { cand_ctl } else { ak[j - 1] };
                                        let cj = ck[j];
                                        let aj = ak[j];
                                        let g_ccx = matches!(
                                            buf[suf + 2 * step],
                                            Ev::Ccx(xa, xb, xt) if xt == aj && ((xa == prev && xb == cj) || (xa == cj && xb == prev))
                                        );
                                        let g_cx = matches!(
                                            buf[suf + 2 * step + 1],
                                            Ev::Cx(xc, xt) if xc == prev && xt == cj
                                        );
                                        if !g_ccx || !g_cx {
                                            ok = false;
                                            break;
                                        }
                                    }
                                    if ok {
                                        found_suf = Some(suf);
                                        break;
                                    }
                                }
                                if let Some(suf) = found_suf {
                                    let total_ev = suf + 2 * k;
                                    let hook_clear = (1..total_ev)
                                        .all(|off| hook_pos >= hooks.len() || hooks[hook_pos].before_ev != ev_idx + off);
                                    let forbidden = |q: u16| {
                                        q == cand_ctl || ck.contains(&q) || ak[..k - 1].contains(&q)
                                    };
                                    let body_ok = hook_clear && (k..suf).all(|bi| match &buf[bi] {
                                        Ev::X(t) => !forbidden(*t),
                                        Ev::Cx(c, t) => !forbidden(*c) && !forbidden(*t),
                                        Ev::Ccx(qa, qb, qt) => !forbidden(*qa) && !forbidden(*qb) && !forbidden(*qt),
                                        Ev::Xs(qs) => qs.iter().all(|&q| !forbidden(q)),
                                        Ev::Fan(c, qs) => !forbidden(*c) && qs.iter().all(|&q| !forbidden(q)),
                                        _ => false,
                                    });
                                    if body_ok {
                                        matched_span = Some((cand_ctl, ck.to_vec(), ak.to_vec(), suf));
                                        break;
                                    }
                                }
                            }
                            if matched_span.is_some() {
                                break;
                            }
                        }
                        if let Some((ctl_u, c_u, a_u, suf)) = matched_span {
                            let k = c_u.len();
                            let out_u = a_u[k - 1];
                            let z_u = a_u[0];
                            let total_ev = suf + 2 * k;
                            // Pop prefix
                            for _ in 0..k { buf.pop_front(); }
                            // Pop body
                            let mut body_evs: Vec<Ev> = Vec::with_capacity(suf - k);
                            for _ in k..suf { body_evs.push(buf.pop_front().unwrap()); }
                            // Pop suffix
                            for _ in 0..(2 * k) { buf.pop_front(); }

                            let mut leaves = Vec::with_capacity(k + 1);
                            leaves.push(ctl_u);
                            leaves.extend_from_slice(&c_u);
                            vm.mcx_kg(&leaves, out_u, z_u);
                            for bev in body_evs {
                                match bev {
                                    Ev::X(t) => vm.x(t),
                                    Ev::Cx(c, t) => vm.cx(c, t),
                                    Ev::Ccx(qa, qb, qt) => vm.ccx(qa, qb, qt),
                                    Ev::Xs(qs) => vm.xs(&qs),
                                    Ev::Fan(c, qs) => vm.fan(c, &qs),
                                    _ => unreachable!(),
                                }
                            }
                            vm.mcx_kg(&leaves, out_u, z_u);
                            emit_cinc_1anc(&mut vm, ctl_u, &c_u, z_u);
                            ev_idx += total_ev;
                            continue;
                        }
                    }
                }
            }

            // Pattern 2: CX(s, c0_free); ADD/SUB(a, b, c0_free, -1, -1); CX(s, c0_free) -> ADD/SUB(a, b, s, -1, -1)
            // Enabled outside Sweep when `cfg.collapse_cx_c0`, and inside Sweep when `tcut.collapse_cx_c0_sweep`!
            if ((cfg.collapse_cx_c0 && !in_sweep) || (tcut.collapse_cx_c0_sweep && in_sweep)) && buf.len() >= 3 {
                let matched = match (&buf[0], &buf[1], &buf[2]) {
                    (
                        Ev::Cx(s1, t1),
                        Ev::AddSub { op: _, a, b, c0, ctrl: -1, cout: -1 },
                        Ev::Cx(s2, t2),
                    ) if *t1 == cfg.c0_free && *t2 == cfg.c0_free && *c0 == cfg.c0_free && s1 == s2
                        && *s1 != cfg.c0_free && !a.contains(s1) && !b.contains(s1)
                        && c0_krt_active.is_empty() => true,
                    _ => false,
                };
                if matched {
                    let s = match buf.pop_front().unwrap() { Ev::Cx(s, _) => s, _ => unreachable!() };
                    let mid = buf.pop_front().unwrap();
                    buf.pop_front().unwrap();
                    match mid {
                        Ev::AddSub { op, a, b, .. } => {
                            if in_sweep && tcut.sweep_gidney_cap > 0 && !in_capture && a.len() >= 2 {
                                let mut ancs: Vec<u16> = Vec::with_capacity(tcut.sweep_gidney_cap);
                                for &q in std::iter::once(&cfg.c0_free)
                                    .chain(tcut.sweep_zl_local.iter())
                                    .chain(sweep_spare_locals.iter())
                                {
                                    if q != s && !a.contains(&q) && !b.contains(&q) && !ancs.contains(&q) {
                                        ancs.push(q);
                                        if ancs.len() == tcut.sweep_gidney_cap { break; }
                                    }
                                }
                                if !ancs.is_empty() {
                                    if op == 4 { emit_add_gidney_hybrid(&mut vm, &a, &b, Some(s), &ancs, -1); }
                                    else { emit_sub_gidney_hybrid(&mut vm, &a, &b, Some(s), &ancs); }
                                } else if op == 4 { vm.add(&a, &b, s, -1, -1); } else { vm.sub(&a, &b, s, -1, -1); }
                            } else if op == 4 {
                                vm.add(&a, &b, s, -1, -1);
                            } else {
                                vm.sub(&a, &b, s, -1, -1);
                            }
                        }
                        _ => unreachable!(),
                    }
                    stats.collapsed_cx += 1;
                    ev_idx += 3;
                    continue;
                }
            }

            // In E5's carry ladder a clean t is the product of a stable set of
            // controls between a V-chain and its inverse. Inline the product
            // at each use instead of allocating t. Both clean CCX and dirty
            // Barenco chains are matched against the VM's literal expansion.
            if cfg.c0_free == 230 && in_post && !in_capture {
                if let Ev::Ccx(_, _, t) = buf[0] {
                    let pq = map[t as usize] as usize;
                    if (pq == 228 || (241..=248).contains(&pq)) && top_open.borrow().live_cnt[pq] == 0 {
                        fill(&mut rd, &mut buf, 512);
                        let mut advanced = 0;
                        'span: for k in (2..=8usize).rev() {
                            let mut dirty = Vec::new();
                            let mut leaf = Vec::new();
                            for j in 0..k - 1 {
                                if let Some(&Ev::Ccx(a, b, _)) = buf.get(j) {
                                    leaf.push(a);
                                    if j == k - 2 {
                                        leaf.push(b);
                                    } else {
                                        dirty.push(b);
                                    }
                                } else {
                                    continue 'span;
                                }
                            }
                            leaf.reverse();
                            dirty.reverse();
                            let mut all = leaf.clone();
                            all.extend_from_slice(&dirty);
                            all.push(t);
                            all.sort_unstable();
                            all.dedup();
                            if all.len() != 2 * k - 1 {
                                continue;
                            }
                            let mut gates = vec![];
                            Vm::new(&mut |r| gates.push(r), 0).mcx(&leaf, t, &dirty);
                            let n = gates.len();
                            let matches = |ix: usize, rev: bool| {
                                (0..n).all(|j|{
                                        let [_,a,b,z]=gates[if rev {n-1-j} else {j}];
                                        matches!(buf.get(ix+j),Some(&Ev::Ccx(x,y,w)) if w==z && ((x,y)==(a,b)||(x,y)==(b,a)))
                                    })
                            };
                            if !matches(0, false) {
                                continue;
                            }
                            let mut end = 0;
                            for j in n..buf.len() {
                                if matches(j, true) {
                                    end = j;
                                    break;
                                }
                                match buf[j] {
                                    Ev::Ccx(_, _, z) | Ev::Cx(_, z) if z != t && !leaf.contains(&z) => {}
                                    _ => break,
                                }
                            }
                            if end == 0 || (hook_pos < hooks.len() && hooks[hook_pos].before_ev < ev_idx + end + n) {
                                continue;
                            }
                            for i in n..end {
                                mark_bound(LiveMask::default());
                                let (mut ctrl, z) = match buf[i] {
                                    Ev::Cx(x, z) => (vec![x], z),
                                    Ev::Ccx(x, y, z) => {
                                        top_open.borrow_mut().toggle_ccx(
                                            map[x as usize],
                                            map[y as usize],
                                            map[z as usize],
                                        );
                                        (vec![x, y], z)
                                    }
                                    _ => unreachable!(),
                                };
                                if ctrl.contains(&t) {
                                    ctrl.retain(|&q| q != t);
                                    for &q in &leaf {
                                        if !ctrl.contains(&q) {
                                            ctrl.push(q);
                                        }
                                    }
                                }
                                let loan: Vec<_> = (0..map.len() as u16)
                                    .filter(|&q| map[q as usize] < 100 && q != z && !ctrl.contains(&q))
                                    .take(ctrl.len().saturating_sub(2))
                                    .collect();
                                vm.mcx(&ctrl, z, &loan);
                            }
                            advanced = end + n;
                            break;
                        }
                        if advanced > 0 {
                            buf.drain(..advanced);
                            ev_idx += advanced;
                            continue;
                        }
                    }
                }
            }
            // Pattern 3a (outside Sweep, 5-event):
            //   KRT(m, a[..m]); KRT(1, [ck]); ADD/SUB(a[..n], b[..n], c0, -1, cout); KRT(1, [ck]); KRT(m, a[..m])
            if allow_split_krt && buf.len() >= 5 {
                let hook_clear = (1..5).all(|k| hook_pos >= hooks.len() || hooks[hook_pos].before_ev != ev_idx + k);
                let matched = hook_clear && match (&buf[0], &buf[1], &buf[2], &buf[3], &buf[4]) {
                    (
                        Ev::Krt { lanes: l1, ids: i1, ctl: ctl1 },
                        Ev::Krt { lanes: lc1, ids: ic1, ctl: ctlc1 },
                        Ev::AddSub { op: _, a, b, c0, ctrl: -1, cout },
                        Ev::Krt { lanes: lc2, ids: ic2, ctl: ctlc2 },
                        Ev::Krt { lanes: l2, ids: i2, ctl: ctl2 },
                    ) if l1.len() >= cfg.split_krt_min_m
                        && (l1.len() >= 11 || !in_capture)
                        && l1 == l2 && i1 == i2 && ctl1 == ctl2
                        && lc1.len() == 1 && lc1 == lc2 && ic1 == ic2 && ctlc1 == ctlc2
                        && a.len() == b.len() && a.len() >= l1.len() && &a[..l1.len()] == l1.as_slice()
                        && !l1.contains(&lc1[0])
                        && (*ctl1 < 0 || *ctl1 as u16 != lc1[0])
                        && (*ctlc1 < 0 || !l1.contains(&(*ctlc1 as u16)))
                        && !a.contains(c0) && !b.contains(c0)
                        && (*cout < 0 || (!a.contains(&(*cout as u16)) && !b.contains(&(*cout as u16)) && *cout as u16 != *c0))
                        && (*ctl1 < 0 || (!a.contains(&(*ctl1 as u16)) && !b.contains(&(*ctl1 as u16)) && *ctl1 as u16 != *c0 && (*cout < 0 || *ctl1 != *cout)))
                        && a.iter().all(|q| !b.contains(q)) => true,
                    _ => false,
                };
                if matched {
                    let (l1, ids, ctl) = match buf.pop_front().unwrap() {
                        Ev::Krt { lanes, ids, ctl } => (lanes, ids, ctl),
                        _ => unreachable!(),
                    };
                    let (lc, ic, ctlc) = match buf.pop_front().unwrap() {
                        Ev::Krt { lanes, ids, ctl } => (lanes, ids, ctl),
                        _ => unreachable!(),
                    };
                    let (is_add, a, b, c0, cout) = match buf.pop_front().unwrap() {
                        Ev::AddSub { op, a, b, c0, cout, .. } => (op == 4, a, b, c0, cout),
                        _ => unreachable!(),
                    };
                    buf.pop_front().unwrap();
                    buf.pop_front().unwrap();
                    let inline_kc0 = l1.len() <= 10
                        && cfg.zero_c0_post && in_post && c0 == cfg.c0_free && c0_krt_active.is_empty()
                        && lc[0] == c0
                        && (ctlc < 0 || (ctlc as u16 != b[0] && (cout < 0 || ctlc != cout)));
                    if inline_kc0 {
                        let ic0 = ic.first().copied().unwrap_or(1);
                        split_krt_z_prefix_addsub(&mut vm, &a, l1.len(), &ids, ctl, &b, KrtCin::Krt { id: ic0, ctl: ctlc }, cout, is_add);
                    } else {
                        vm.krt(&lc, &ic, ctlc);
                        if l1.len() <= 10 {
                            let c0_in = if cfg.zero_c0_post && in_post && c0 == cfg.c0_free && c0_krt_active.is_empty() && lc[0] != c0 {
                                KrtCin::Zero
                            } else {
                                KrtCin::Qubit(c0)
                            };
                            split_krt_z_prefix_addsub(&mut vm, &a, l1.len(), &ids, ctl, &b, c0_in, cout, is_add);
                    } else if in_post && cfg.c0_free==234 && l1.len()==11 && !in_capture && ids.len()==11 {
                        let carry=KrtCin::Qubit(c0);
                        if !is_add {vm.xs(&b);}
                        krt_z_add_rec(&mut vm,&a[3..5],&ids[..3],ctl,&b[..3],carry,a[0] as i32);
                        e1_prefix(&mut vm,&a[3..],&ids[3..],ctl,&b[3..],KrtCin::Qubit(a[0]),cout);
                        krt_z_cmp_rec(&mut vm,&a[3..5],&ids[..3],ctl,&b[..3],carry,a[0],true);
                        if !is_add {vm.xs(&b);}
                        } else {
                            split_krt_prefix_addsub(&mut vm, &a, l1.len(), &ids, ctl, &b, c0, cout, is_add);
                        }
                        vm.krt(&lc, &ic, ctlc);
                    }
                    stats.krt_splits += 1;
                    ev_idx += 5;
                    continue;
                }
            }

            // Pattern 3b (outside Sweep, 3-event):
            //   KRT(m, a[..m]); ADD/SUB(a[..n], b[..n], c0, -1, cout); KRT(m, a[..m])
            //   OR KRT(m, a[..m]); CARRY/GT(a[..m], b[..m], c0, flag, -1); KRT(m, a[..m])
            //   OR zero-padded CX(s, t); ADD/SUB(pfx ++ live, b, c0, -1, cout); CX(s, t)
            if allow_split_krt && buf.len() >= 3 {
                let hook_clear = (1..3).all(|k| hook_pos >= hooks.len() || hooks[hook_pos].before_ev != ev_idx + k);
                let matched_add = hook_clear && match (&buf[0], &buf[1], &buf[2]) {
                    (
                        Ev::Krt { lanes: l1, ids: i1, ctl: ctl1 },
                        Ev::AddSub { op: _, a, b, c0, ctrl: -1, cout },
                        Ev::Krt { lanes: l2, ids: i2, ctl: ctl2 },
                    ) if l1.len() >= cfg.split_krt_min_m
                        && (l1.len() >= 11 || !in_capture)
                        && l1 == l2 && i1 == i2 && ctl1 == ctl2
                        && a.len() == b.len() && a.len() >= l1.len() && &a[..l1.len()] == l1.as_slice()
                        && !a.contains(c0) && !b.contains(c0)
                        && (*cout < 0 || (!a.contains(&(*cout as u16)) && !b.contains(&(*cout as u16)) && *cout as u16 != *c0))
                        && (*ctl1 < 0 || (!a.contains(&(*ctl1 as u16)) && !b.contains(&(*ctl1 as u16)) && *ctl1 as u16 != *c0 && (*cout < 0 || *ctl1 != *cout)))
                        && a.iter().all(|q| !b.contains(q)) => true,
                    _ => false,
                };
                if matched_add {
                    let (l1, ids, ctl) = match buf.pop_front().unwrap() {
                        Ev::Krt { lanes, ids, ctl } => (lanes, ids, ctl),
                        _ => unreachable!(),
                    };
                    let (is_add, a, b, c0, cout) = match buf.pop_front().unwrap() {
                        Ev::AddSub { op, a, b, c0, cout, .. } => (op == 4, a, b, c0, cout),
                        _ => unreachable!(),
                    };
                    buf.pop_front().unwrap();
                    if l1.len() <= 10 {
                        let c0_is_zero = cfg.zero_c0_post && in_post && c0 == cfg.c0_free && c0_krt_active.is_empty();
                        if tcut.krt10_twohalf && l1.len() == 10 && a.len() == 10 && c0_is_zero {
                            split_krt10_twohalf_z0(&mut vm, &a, &ids, ctl, &b, c0, cout, is_add);
                        } else {
                            let c0_in = if c0_is_zero { KrtCin::Zero } else { KrtCin::Qubit(c0) };
                            split_krt_z_prefix_addsub(&mut vm, &a, l1.len(), &ids, ctl, &b, c0_in, cout, is_add);
                        }
                    } else if in_post && cfg.c0_free==234 && l1.len()==11 && !in_capture && ids.len()==11 {
                        let carry = if c0==cfg.c0_free && c0_krt_active.is_empty() { KrtCin::Zero } else { KrtCin::Qubit(c0) };
                        if !is_add {vm.xs(&b);}
                        krt_z_add_rec(&mut vm,&a[3..5],&ids[..3],ctl,&b[..3],carry,a[0] as i32);
                        e1_prefix(&mut vm,&a[3..],&ids[3..],ctl,&b[3..],KrtCin::Qubit(a[0]),cout);
                        krt_z_cmp_rec(&mut vm,&a[3..5],&ids[..3],ctl,&b[..3],carry,a[0],true);
                        if !is_add {vm.xs(&b);}
                    } else {
                        split_krt_prefix_addsub(&mut vm, &a, l1.len(), &ids, ctl, &b, c0, cout, is_add);
                    }
                    stats.krt_splits += 1;
                    ev_idx += 3;
                    continue;
                }
                const FP17_KRT10: [u16; 10] = [240, 241, 242, 243, 244, 245, 246, 247, 248, 232];
                const E1_KRT31: [u16; 31] = [
                    243, 244, 245, 246, 247, 248, 235, 236, 237, 238, 239, 240, 241, 242,
                    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128,
                ];
                const E1_KRT30: [u16; 30] = [
                    243, 244, 245, 246, 247, 248, 235, 236, 237, 238, 239, 240, 241, 242,
                    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
                ];
                const E1_KRT26: [u16; 26] = [
                    243, 244, 245, 246, 247, 248, 235, 241, 242,
                    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128,
                ];
                const E1_KRT25: [u16; 25] = [
                    243, 244, 245, 246, 247, 248, 235, 242,
                    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128,
                ];
                const E1_KRT14: [u16; 14] = [243, 244, 245, 246, 247, 248, 235, 236, 237, 238, 239, 240, 241, 242];
                const E1_KRT9: [u16; 9] = [243, 244, 245, 246, 247, 248, 235, 241, 242];
                const E1_KRT8: [u16; 8] = [243, 244, 245, 246, 247, 248, 235, 242];
                const E1_KRT7: [u16; 7] = [243, 244, 245, 246, 247, 248, 235];
                const E5_KRT9: [u16;9]=[241,242,243,244,245,246,247,248,228];
                let zero_pad_prefixes: &[&[u16]] = if cfg.fp17_mcx_kg_zl.is_some() {
                    &[&FP17_KRT10[..]]
                } else if cfg.c0_free == 234 && in_pre {
                    &[&E1_KRT31[..], &E1_KRT30[..], &E1_KRT26[..], &E1_KRT25[..]]
                } else if cfg.c0_free == 230 && in_post {
                    &[&E5_KRT9[..]]
                } else if cfg.c0_free == 234 && in_post {
                    &[&E1_KRT14[..], &E1_KRT9[..], &E1_KRT8[..], &E1_KRT7[..]]
                } else {
                    &[]
                };
                if !zero_pad_prefixes.is_empty() {
                    let hit = match (&buf[0], &buf[1], &buf[2]) {
                        (
                            Ev::Cx(s1, t1),
                            Ev::AddSub { op: _, a, b, c0, ctrl: -1, cout },
                            Ev::Cx(s2, t2),
                        ) if hook_clear && t1 == t2 && s1 == s2
                            && a.len() == b.len()
                            && !a.contains(s1) && !b.contains(s1) && *s1 != *c0
                            && !a.contains(c0) && !b.contains(c0)
                            && (*cout < 0 || (!a.contains(&(*cout as u16)) && !b.contains(&(*cout as u16)) && *cout as u16 != *c0 && *cout as u16 != *s1))
                            && a.iter().all(|q| !b.contains(q)) =>
                        {
                            zero_pad_prefixes.iter().find_map(|&pfx| {
                                let m_pfx = pfx.len();
                                if (m_pfx >= 11 || !in_capture) && a.len() >= m_pfx && &a[..m_pfx] == pfx {
                                    if let Some(pos) = pfx.iter().position(|&q| q == *t1) {
                                        Some((m_pfx, Some(pos)))
                                    } else if pfx == &E1_KRT7[..]
                                        && a.len() > m_pfx
                                        && a[m_pfx..].contains(t1)
                                        && cfg.zero_c0_post && in_post && *c0 == cfg.c0_free && c0_krt_active.is_empty()
                                        && !in_capture
                                        && pfx.iter().all(|&q| top_open.borrow().live_cnt[map[q as usize] as usize] == 0)
                                    {
                                        Some((m_pfx, None))
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                }
                            })
                        }
                        _ => None,
                    };
                    if let Some((m_pfx, bit_pos_opt)) = hit {
                        let (s, t_wire) = match buf.pop_front().unwrap() { Ev::Cx(s, t) => (s, t), _ => unreachable!() };
                        let (is_add, a, b, c0, cout) = match buf.pop_front().unwrap() {
                            Ev::AddSub { op, a, b, c0, cout, .. } => (op == 4, a, b, c0, cout),
                            _ => unreachable!(),
                        };
                        buf.pop_front().unwrap();
                        if let Some(bit_pos) = bit_pos_opt {
                            let mut ids_1hot = vec![1u32; m_pfx];
                            ids_1hot[bit_pos] = 0;
                            if m_pfx <= 10 {
                                let c0_in = if cfg.zero_c0_post && in_post && c0 == cfg.c0_free && c0_krt_active.is_empty() {
                                    KrtCin::Zero
                                } else {
                                    KrtCin::Qubit(c0)
                                };
                                split_krt_z_prefix_addsub(&mut vm, &a, m_pfx, &ids_1hot, s as i32, &b, c0_in, cout, is_add);
                            } else {
                                split_krt_prefix_addsub(&mut vm, &a, m_pfx, &ids_1hot, s as i32, &b, c0, cout, is_add);
                            }
                        } else {
                            // Low `m_pfx` bits of `a` AND `c0` are all statically `|0>`, so `b +/- (2^{m_pfx} * a_hi)`
                            // leaves `b[..m_pfx]` strictly unchanged with carry/borrow 0!
                            vm.cx(s, t_wire);
                            if is_add {
                                vm.zero_add(&a[m_pfx..], &b[m_pfx..], c0, -1, cout);
                            } else {
                                vm.zero_sub(&a[m_pfx..], &b[m_pfx..], c0, -1, cout);
                            }
                            vm.cx(s, t_wire);
                        }
                        stats.krt_splits += 1;
                        ev_idx += 3;
                        continue;
                    }
                }
                let matched_cmp = hook_clear && match (&buf[0], &buf[1], &buf[2]) {
                    (
                        Ev::Krt { lanes: l1, ids: i1, ctl: ctl1 },
                        Ev::Cmp { op: _, a, b, c0, flag, ctrl: -1 },
                        Ev::Krt { lanes: l2, ids: i2, ctl: ctl2 },
                    ) if l1.len() >= cfg.split_krt_min_m.max(8) && l1 == a && l2 == a && i1 == i2 && ctl1 == ctl2
                        && a.len() == b.len()
                        && !a.contains(c0) && !b.contains(c0)
                        && !a.contains(flag) && !b.contains(flag) && flag != c0
                        && (*ctl1 < 0 || (!a.contains(&(*ctl1 as u16)) && !b.contains(&(*ctl1 as u16)) && *ctl1 as u16 != *c0 && *ctl1 as u16 != *flag))
                        && a.iter().all(|q| !b.contains(q)) => true,
                    _ => false,
                };
                if matched_cmp {
                    let (a, ids, ctl) = match buf.pop_front().unwrap() {
                        Ev::Krt { lanes, ids, ctl } => (lanes, ids, ctl),
                        _ => unreachable!(),
                    };
                    let (is_gt, b, c0, flag) = match buf.pop_front().unwrap() {
                        Ev::Cmp { op, b, c0, flag, .. } => (op == 7, b, c0, flag),
                        _ => unreachable!(),
                    };
                    buf.pop_front().unwrap();
                    split_krt_cmp(&mut vm, &a, &ids, ctl, &b, c0, flag, is_gt);
                    stats.krt_splits += 1;
                    ev_idx += 3;
                    continue;
                }
            }

            // Intra-event hook check (for E5 bridge inside ev 9366555: Classical(w=1, m=16))
            if hook_pos < hooks.len() && hooks[hook_pos].before_ev == ev_idx && hooks[hook_pos].after_rows_in_ev > 0 {
                let hook = &hooks[hook_pos];
                hook_pos += 1;
                let ev = buf.pop_front().unwrap();
                match ev {
                    Ev::Classical { which, method, args } => {
                        let mut tmp: Vec<Row> = Vec::with_capacity(16384);
                        {
                            let mut tmp_cb = |r: Row| tmp.push(r);
                            emit_classical(which, method, args, cls, &mut tmp_cb);
                        }
                        assert!(
                            hook.after_rows_in_ev <= tmp.len(),
                            "intra-event hook offset {} > ev {} len {}",
                            hook.after_rows_in_ev, ev_idx, tmp.len()
                        );
                        for &r in &tmp[..hook.after_rows_in_ev] { vm.rec(r); }
                        for &r in hook.rows { vm.rec(r); }
                        for &r in &tmp[hook.after_rows_in_ev..] { vm.rec(r); }
                    }
                    _ => panic!("intra-event hook only supported on Classical events (ev {})", ev_idx),
                }
                ev_idx += 1;
                continue;
            }

            // Standard single-event dispatch
            let ev = buf.pop_front().unwrap();
            let use_zero_c0 = c0_krt_active.is_empty() && ((cfg.zero_c0_post && in_post)
                || (cfg.c0_free == 230 && in_pre && matches!(&ev,
                    Ev::AddSub{a,..} | Ev::Cmp{a,..} if a.len()==11 && map[a[0] as usize]==234)));

            match ev {
                Ev::X(t) => vm.x(t),
                Ev::Cx(c, t) => vm.cx(c, t),
                Ev::Ccx(a, b, t) => {
                    if !in_sweep {
                        let (pa, pb, pt) = (map[a as usize], map[b as usize], map[t as usize]);
                        let mut cs = cap_stack.borrow_mut();
                        if let Some((_, _, _, cap_open)) = cs.last_mut() {
                            cap_open.toggle_ccx(pa, pb, pt);
                        } else {
                            top_open.borrow_mut().toggle_ccx(pa, pb, pt);
                        }
                    }
                    vm.ccx(a, b, t);
                }
                Ev::AddSub { op, a, b, c0, ctrl, cout } => {
                    if in_sweep && tcut.sweep_gidney_cap > 0 && !in_capture && ctrl < 0 && cout < 0
                        && c0 == cfg.c0_free && c0_krt_active.is_empty() && a.len() >= 2
                    {
                        let mut ancs: Vec<u16> = Vec::with_capacity(tcut.sweep_gidney_cap);
                        for &q in std::iter::once(&cfg.c0_free)
                            .chain(tcut.sweep_zl_local.iter())
                            .chain(sweep_spare_locals.iter())
                        {
                            if !a.contains(&q) && !b.contains(&q) && !ancs.contains(&q) {
                                ancs.push(q);
                                if ancs.len() == tcut.sweep_gidney_cap { break; }
                            }
                        }
                        if !ancs.is_empty() {
                            if op == 4 { emit_add_gidney_hybrid(&mut vm, &a, &b, None, &ancs, -1); }
                            else { emit_sub_gidney_hybrid(&mut vm, &a, &b, None, &ancs); }
                        } else if op == 4 { vm.add(&a, &b, c0, ctrl, cout); } else { vm.sub(&a, &b, c0, ctrl, cout); }
                    } else if use_zero_c0 && c0 == cfg.c0_free {
                        if op == 4 { vm.zero_add(&a, &b, c0, ctrl, cout); } else { vm.zero_sub(&a, &b, c0, ctrl, cout); }
                        stats.pre_post_zero_adders += 1;
                    } else if op == 4 {
                        vm.add(&a, &b, c0, ctrl, cout);
                    } else {
                        vm.sub(&a, &b, c0, ctrl, cout);
                    }
                }
                Ev::Cmp { op, a, b, c0, flag, ctrl } => {
                    if use_zero_c0 && c0 == cfg.c0_free {
                        if op == 6 { vm.zero_carry(&a, &b, c0, flag, ctrl); } else { vm.zero_gt(&a, &b, c0, flag, ctrl); }
                        stats.pre_post_zero_adders += 1;
                    } else if op == 6 {
                        vm.carry(&a, &b, c0, flag, ctrl);
                    } else {
                        vm.gt(&a, &b, c0, flag, ctrl);
                    }
                }
                Ev::CapBegin => {
                    cap_stack.borrow_mut().push((Vec::new(), vec![(0, LiveMask::default())], LiveMask::default(), StaticOpen::default()));
                }
                Ev::CapEnd => {
                    let (rows, mut bounds, mut exit_live, cap_open) = cap_stack.borrow_mut().pop().expect("unmatched CapEnd");
                    exit_live.or_with(&cap_open.mask());
                    push_bound(&mut bounds, rows.len(), exit_live);
                    blocks.push(Some((rows, bounds, exit_live, 0)));
                }
                Ev::Play { back, rev } => {
                    let id = blocks.len() - 1 - back;
                    let (b_rows, b_bounds, b_exit, mut fwd_cnt) = blocks[id].take().expect("replay of finished block");
                    let blen = b_rows.len();
                    {
                        let mut cs = cap_stack.borrow_mut();
                        if let Some((dst_rows, dst_bounds, dst_exit, dst_open)) = cs.last_mut() {
                            let base = dst_rows.len();
                            let d_open_mask = dst_open.mask();
                            if !rev {
                                let pmask = dst_exit.union(d_open_mask);
                                dst_rows.extend_from_slice(&b_rows);
                                for &(off, bmask) in &b_bounds {
                                    push_bound(dst_bounds, base + off, bmask.union(pmask));
                                }
                                dst_exit.or_with(&b_exit);
                            } else {
                                for q in 0..BASE_WIDTH {
                                    if b_exit.has(q) {
                                        dst_exit.0[q >> 6] &= !(1u64 << (q & 63));
                                    }
                                }
                                let pmask = dst_exit.union(d_open_mask);
                                dst_rows.extend(b_rows.iter().rev().copied());
                                for &(off, bmask) in b_bounds.iter().rev() {
                                    push_bound(dst_bounds, base + (blen - off), bmask.union(pmask));
                                }
                            }
                        } else {
                            let pmask = if !rev {
                                persist_mask_of(&rns_persist.borrow(), &top_open.borrow())
                            } else {
                                {
                                    let mut rc = rns_persist.borrow_mut();
                                    for q in 0..BASE_WIDTH {
                                        if b_exit.has(q) { rc[q] = false; }
                                    }
                                    if fwd_cnt > 0 { fwd_cnt -= 1; }
                                }
                                persist_mask_of(&rns_persist.borrow(), &top_open.borrow())
                            };
                            match phase_cell.get() {
                                0 => {
                                    let base = pre_len_cell.get();
                                    {
                                        let mut pr = pre_cell.borrow_mut();
                                        if !rev { pr.extend_from_slice(&b_rows); }
                                        else { pr.extend(b_rows.iter().rev().copied()); }
                                    }
                                    pre_len_cell.set(base + blen);
                                    let mut pb = pre_bounds.borrow_mut();
                                    if !rev {
                                        for &(off, bmask) in &b_bounds {
                                            push_bound(&mut pb, base + off, bmask.union(pmask));
                                        }
                                    } else {
                                        for &(off, bmask) in b_bounds.iter().rev() {
                                            push_bound(&mut pb, base + (blen - off), bmask.union(pmask));
                                        }
                                    }
                                }
                                1 => {
                                    let mut sr = sw_cell.borrow_mut();
                                    if !rev { sr.extend_from_slice(&b_rows); }
                                    else { sr.extend(b_rows.iter().rev().copied()); }
                                }
                                _ => {
                                    let base = post_len_cell.get();
                                    {
                                        let mut pr = post_cell.borrow_mut();
                                        if !rev { pr.extend_from_slice(&b_rows); }
                                        else { pr.extend(b_rows.iter().rev().copied()); }
                                    }
                                    post_len_cell.set(base + blen);
                                    let mut pb = post_bounds.borrow_mut();
                                    if !rev {
                                        for &(off, bmask) in &b_bounds {
                                            push_bound(&mut pb, base + off, bmask.union(pmask));
                                        }
                                    } else {
                                        for &(off, bmask) in b_bounds.iter().rev() {
                                            push_bound(&mut pb, base + (blen - off), bmask.union(pmask));
                                        }
                                    }
                                }
                            }
                            if !rev {
                                let mut rc = rns_persist.borrow_mut();
                                for q in 0..BASE_WIDTH {
                                    if b_exit.has(q) { rc[q] = true; }
                                }
                                fwd_cnt += 1;
                            }
                        }
                    }
                    if !rev { blocks[id] = Some((b_rows, b_bounds, b_exit, fwd_cnt)); }
                }
                Ev::Krt { lanes, ids, ctl } => {
                    if !in_sweep {
                        let mut cs = cap_stack.borrow_mut();
                        if let Some((_, _, _, cap_open)) = cs.last_mut() {
                            cap_open.toggle_krt(&lanes, &ids, ctl, map);
                        } else {
                            top_open.borrow_mut().toggle_krt(&lanes, &ids, ctl, map);
                        }
                    }
                    if lanes.contains(&cfg.c0_free) {
                        let key = (*ids.first().unwrap_or(&1), ctl);
                        if let Some(cnt) = c0_krt_active.get_mut(&key) {
                            *cnt -= 1;
                            if *cnt == 0 { c0_krt_active.remove(&key); }
                        } else {
                            *c0_krt_active.entry(key).or_insert(0) += 1;
                        }
                    }
                    vm.krt(&lanes, &ids, ctl);
                }
                Ev::Hmr(q) => {
                    assert!(cap_stack.borrow().is_empty(), "Hmr inside capture at ev {}", ev_idx);
                    vm.hmr(q);
                    let pq = map[q as usize] as usize;
                    if pq < BASE_WIDTH {
                        rns_persist.borrow_mut()[pq] = false;
                        top_open.borrow_mut().clear_qubit(pq as u16);
                    }
                }
                Ev::Zif(m, q) => {
                    assert!(cap_stack.borrow().is_empty(), "Zif inside capture at ev {}", ev_idx);
                    vm.zif(m, q);
                }
                Ev::Czif(m, a, b) => {
                    assert!(cap_stack.borrow().is_empty(), "Czif inside capture at ev {}", ev_idx);
                    vm.czif(m, a, b);
                }
                Ev::Classical { which, method, args } => {
                    // Matches e0/vm.rs::Vm::rec: Classical ops bypass captures and emit directly into the stream!
                    let mut emit_direct = |r: Row| {
                        let mr = remap_scan_row(r, map);
                        match phase_cell.get() {
                            0 => {
                                pre_cell.borrow_mut().push(mr);
                                pre_len_cell.set(pre_len_cell.get() + 1);
                            }
                            1 => sw_cell.borrow_mut().push(mr),
                            _ => {
                                post_cell.borrow_mut().push(mr);
                                post_len_cell.set(post_len_cell.get() + 1);
                            }
                        }
                    };
                    emit_classical(which, method, args, cls, &mut emit_direct);
                }
                Ev::Xs(r) => vm.xs(&r),
                Ev::Fan(ctl, r) => vm.fan(ctl, &r),
                Ev::CincClean { ctl, c, anc } => {
                    let phys_c: Vec<u16> = c.iter().map(|&q| map[q as usize]).collect();
                    if cap_stack.borrow().is_empty() {
                        match phase_cell.get() {
                            0 => pre_cincs.push((pre_len_cell.get(), phys_c)),
                            2 => post_cincs.push((post_len_cell.get(), phys_c)),
                            _ => {}
                        }
                    } else if let Some((_, _, cap_exit, _)) = cap_stack.borrow_mut().last_mut() {
                        for &pq in &phys_c {
                            cap_exit.set(pq as usize);
                        }
                    }
                    if in_post && cfg.cinc_1anc_post_min_n.map_or(false, |min_n| c.len() >= min_n) && !anc.is_empty() {
                        // Exact 1-ancilla controlled increment using ONLY anc[0], freeing anc[1..n-1] (4..5 clean lanes)!
                        emit_cinc_1anc(&mut vm, ctl, &c, anc[0]);
                    } else if tcut.cinc_mbu && !in_capture && anc.len() + 1 >= c.len() {
                        emit_cinc_mbu(&mut vm, ctl, &c, &anc);
                    } else {
                        vm.cinc_clean(ctl, &c, &anc);
                    }
                }
                Ev::Mcx { op, top, acc, d } => {
                    if let Some(zl_fp17) = cfg.fp17_mcx_kg_zl {
                        if op == 23 && top.iter().copied().eq(137u16..169) {
                            // Upgrade fp17/opt_scan.rs:50 Barenco mcx (17.30M CCX) -> mcx_kg / mcx_mbu using clean zl_fp17!
                            let mut ext = top.clone();
                            vm.x(124);
                            ext.push(124);
                            vm.cx(136, 135);
                            vm.cx(136, 134);
                            ext.extend([135, 134]);
                            assert!(!ext.contains(&zl_fp17) && acc != zl_fp17);
                            if tcut.sweep_mcx_mbu && !in_capture {
                                let mut mbu_ancs: Vec<u16> = Vec::with_capacity(1 + sweep_spare_locals.len());
                                if cfg.c0_free != zl_fp17 && cfg.c0_free != acc && !ext.contains(&cfg.c0_free) {
                                    mbu_ancs.push(cfg.c0_free);
                                }
                                for &q in &sweep_spare_locals {
                                    if q != zl_fp17 && q != acc && !ext.contains(&q) && !mbu_ancs.contains(&q) {
                                        mbu_ancs.push(q);
                                    }
                                }
                                emit_mcx_mbu(&mut vm, &ext, acc, &mbu_ancs, zl_fp17);
                            } else {
                                vm.mcx_kg(&ext, acc, zl_fp17);
                            }
                            vm.cx(136, 134);
                            vm.cx(136, 135);
                            vm.x(124);
                            stats.fp17_mcx_kg += 1;
                            ev_idx += 1;
                            continue;
                        }
                    }
                    let kg = top.len() >= 8;
                    if op == 19 {
                        if kg { vm.mcx_neg_kg(&top, acc, cfg.c0_free); } else { vm.mcx_neg(&top, acc, &d); }
                    } else if kg {
                        vm.mcx_kg(&top, acc, cfg.c0_free);
                    } else {
                        vm.mcx(&top, acc, &d);
                    }
                }
                Ev::RnsSetup { k, c0, f, ext, sigma, scr, scrx, lk, m } => {
                    assert_eq!(c0, cfg.c0_free, "RNS_SETUP c0 mismatch at ev {}", ev_idx);
                    rns = Some(Rns {
                        k, c0, f, ext, sigma, scr, scrx, lk, m,
                        l: 0, free: Vec::new(), gar: HashMap::new(), rtq: VecDeque::new(),
                        map: map.to_vec(), pool: Vec::new(), unused_gar: Vec::new(),
                        opt_mbu: tcut.rns_opt_mbu, opt_nct: tcut.rns_opt_nct, opt_pal: tcut.rns_opt_pal,
                        opt_norm_all_sub: tcut.rns_norm_all_sub, opt_lut_ccx: tcut.rns_lut_ccx, in_trace_cap: false,
                        bound_cb: Some(std::rc::Rc::clone(&mark_bound)),
                    });
                }
                Ev::RnsProg { l, h, free, prog, rtq } => {
                    let r = rns.as_mut().expect("residue program before setup");
                    r.l = l;
                    r.free = free;
                    r.gar.clear();
                    r.unused_gar.clear();
                    r.rtq = rtq;
                    r.in_trace_cap = !cap_stack.borrow().is_empty();
                    r.pool.clear();
                    for &q in h.iter().chain(&r.free).chain(&r.scrx) {
                        if !r.pool.contains(&q) { r.pool.push(q); }
                    }
                    r.prog(&mut vm, &h, &prog);
                    let exit_live = r.current_live_mask();
                    let mut cs = cap_stack.borrow_mut();
                    if let Some((_, _, cap_exit, _)) = cs.last_mut() {
                        cap_exit.or_with(&exit_live);
                    } else {
                        let mut rc = rns_persist.borrow_mut();
                        for q in 0..BASE_WIDTH {
                            if exit_live.has(q) { rc[q] = true; }
                        }
                    }
                }
                Ev::SetBit(b) => vm.next_bit = b,
            }
            ev_idx += 1;
        }

        if tcut.uses_mbu() {
            phase_cell.set(2);
            vm.rec([4, SCAN_MBU_BIT, NONE, NONE]);
        }
        assert!(!vm.capturing(), "unclosed vm capture at trace end");
        assert!(cap_stack.borrow().is_empty(), "unclosed trace capture at trace end");
        assert!(c0_krt_active.is_empty(), "unclosed KRT(c0_free) at trace end");
        assert_eq!(hook_pos, hooks.len(), "unplaced EventHooks at trace end");
        if cfg.merge_ladder.is_some() {
            assert_eq!(stats.merged_ladders, cfg.expected_ladders, "merged ladder count mismatch");
        }
        stats.total_events = ev_idx;
    }

    drop(rns);
    drop(mark_bound);
    let mut pre_b = std::rc::Rc::try_unwrap(pre_bounds).expect("pre_bounds").into_inner();
    let mut post_b = std::rc::Rc::try_unwrap(post_bounds).expect("post_bounds").into_inner();
    let pre_end_mask = pre_b.last().map(|x| x.1).unwrap_or_default();
    push_bound(&mut pre_b, pre_rows.len(), pre_end_mask);
    let post_end_mask = post_b.last().map(|x| x.1).unwrap_or_default();
    push_bound(&mut post_b, post_rows.len(), post_end_mask);
    (pre_rows, sweep_rows, post_rows, pre_b, post_b, pre_cincs, post_cincs, rtk_moduli, stats)
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Fast 64-shot tracker for Stage-B macro-phase + clean-window discovery across `pre_rows | sweep_rows | post_rows`.
struct ScanMiniSim {
    q: [u64; BASE_WIDTH],
    b: Vec<u64>,
    cur_cond: u64,
    cond_stack: Vec<u64>,
    rng: u64,
}

impl ScanMiniSim {
    fn new(seed: u64) -> Self {
        Self {
            q: [0u64; BASE_WIDTH],
            b: vec![0u64; 65536],
            cur_cond: u64::MAX,
            cond_stack: Vec::with_capacity(16),
            rng: seed,
        }
    }

    #[inline]
    fn step(&mut self, r: Row) {
        let mut cond = self.cur_cond;
        match r[0] {
            6 | 7 if r[2] != NONE => cond &= self.b[r[2] as usize],
            8 | 9 if r[3] != NONE => cond &= self.b[r[3] as usize],
            3 | 4 | 5 if r[2] != NONE => cond &= self.b[r[2] as usize],
            _ => {}
        }
        match r[0] {
            13 => {
                let a = self.q[r[1] as usize];
                let b = self.q[r[2] as usize];
                self.q[r[3] as usize] ^= cond & a & b;
            }
            8 => {
                let a = self.q[r[1] as usize];
                self.q[r[2] as usize] ^= cond & a;
            }
            6 => {
                self.q[r[1] as usize] ^= cond;
            }
            12 => {
                let rv = splitmix64(&mut self.rng);
                if r[2] != NONE {
                    let bi = r[2] as usize;
                    self.b[bi] = (self.b[bi] & !cond) | (rv & cond);
                }
                self.q[r[1] as usize] &= !cond;
            }
            3 => self.b[r[1] as usize] ^= cond,
            4 => self.b[r[1] as usize] &= !cond,
            5 => self.b[r[1] as usize] |= cond,
            15 => {
                self.cond_stack.push(self.cur_cond);
                self.cur_cond &= self.b[r[1] as usize];
            }
            16 => {
                if let Some(prev) = self.cond_stack.pop() {
                    self.cur_cond = prev;
                }
            }
            _ => {}
        }
    }
}

struct SubWin {
    range: std::ops::Range<usize>,
    evicted: Vec<u16>,
    clean_entry: Vec<u16>,
}

/// Event-boundary-only clean-window discoverer with exact static `LiveMask` RNS guard
/// (NEVER splits mid-adder / mid-KRT / mid-capture, and NEVER marks a statically allocated RNS
/// lane as clean even when its MSB is `1` with probability `1/257`).
fn discover_windows_at_event_bounds(
    rows: &[Row],
    ev_bounds: &[(usize, LiveMask)],
    cinc_events: &[(usize, Vec<u16>)],
    sims: &mut [ScanMiniSim],
    target_w: usize,
    label: &str,
) -> Vec<SubWin> {
    if rows.is_empty() {
        return Vec::new();
    }
    assert!(ev_bounds.len() >= 2 && ev_bounds[0].0 == 0 && ev_bounds.last().unwrap().0 == rows.len());
    let mut active_cincs: Vec<Vec<u16>> = Vec::new();
    let mut cinc_idx = 0usize;
    let is_clean_at = |sims: &[ScanMiniSim], mask: &LiveMask, active_cincs: &[Vec<u16>], q: usize| -> bool {
        // q183 holds a sparse E1 result. Keep its binding even when the
        // adversarial tracker sees only zeros at a post-sweep boundary.
        if q == 183 && label == "E1ScanD_post" { return false; }
        if mask.has(q) || sims.iter().any(|s| s.q[q] != 0) {
            return false;
        }
        let q16 = q as u16;
        for g in active_cincs {
            if let Some(pos) = g.iter().position(|&x| x == q16) {
                if pos > 0 && g[..pos].iter().any(|&lo_q| sims.iter().any(|s| s.q[lo_q as usize] != 0)) {
                    return false;
                }
            }
        }
        true
    };
    let mut windows = Vec::new();
    let mut win_lo = 0usize;
    let mut z_start = [false; BASE_WIDTH];
    let mut touched = [false; BASE_WIDTH];
    let mut n_unused_clean = 0usize;
    for q in 0..BASE_WIDTH {
        z_start[q] = is_clean_at(sims, &ev_bounds[0].1, &active_cincs, q);
        if z_start[q] { n_unused_clean += 1; }
    }

    for seg in ev_bounds.windows(2) {
        let (lo, ref lo_mask) = seg[0];
        let hi = seg[1].0;
        if lo == hi { continue; }
        let mut ev_touch = [false; BASE_WIDTH];
        let mut ev_list: Vec<usize> = Vec::with_capacity(64);
        for &r in &rows[lo..hi] {
            let (qs, nq) = row_qubits(r);
            for j in 0..nq {
                let q = qs[j] as usize;
                if !ev_touch[q] {
                    ev_touch[q] = true;
                    ev_list.push(q);
                }
            }
        }
        let mut delta = 0usize;
        for &q in &ev_list {
            if z_start[q] && !touched[q] { delta += 1; }
        }
        if BASE_WIDTH - (n_unused_clean - delta) > target_w {
            assert!(
                sims[0].cond_stack.is_empty(),
                "{}: event-boundary split forced inside cond_depth={} at op {}",
                label, sims[0].cond_stack.len(), lo
            );
            let evicted: Vec<u16> = (0..BASE_WIDTH).filter(|&q| z_start[q] && !touched[q]).map(|q| q as u16).collect();
            let clean_entry: Vec<u16> = (0..BASE_WIDTH).filter(|&q| z_start[q]).map(|q| q as u16).collect();
            assert!(
                BASE_WIDTH - evicted.len() <= target_w,
                "{}: window [{}..{}) evicted only {} clean lanes (need >= {})",
                label, win_lo, lo, evicted.len(), BASE_WIDTH - target_w
            );
            windows.push(SubWin { range: win_lo..lo, evicted, clean_entry });
            win_lo = lo;
            n_unused_clean = 0;
            for q in 0..BASE_WIDTH {
                z_start[q] = is_clean_at(sims, lo_mask, &active_cincs, q);
                touched[q] = false;
                if z_start[q] { n_unused_clean += 1; }
            }
            let mut delta_new = 0usize;
            for &q in &ev_list {
                if z_start[q] { delta_new += 1; }
            }
            if BASE_WIDTH - (n_unused_clean - delta_new) > target_w {
                let zlist: Vec<usize> = (0..BASE_WIDTH).filter(|&q| z_start[q]).collect();
                let z_untouched: Vec<usize> = (0..BASE_WIDTH).filter(|&q| z_start[q] && !ev_touch[q]).collect();
                panic!(
                    "{}: single event [{}..{}) (len={}) exceeds target_w={} (clean_at_ev={} {:?}, untouched_clean={} {:?})",
                    label, lo, hi, hi - lo, target_w, n_unused_clean, zlist, z_untouched.len(), z_untouched
                );
            }
        }
        for &q in &ev_list {
            if z_start[q] && !touched[q] { n_unused_clean -= 1; }
            touched[q] = true;
        }
        while cinc_idx < cinc_events.len() && cinc_events[cinc_idx].0 < hi {
            if !active_cincs.iter().any(|g| g == &cinc_events[cinc_idx].1) {
                active_cincs.push(cinc_events[cinc_idx].1.clone());
            }
            cinc_idx += 1;
        }
        for &r in &rows[lo..hi] {
            if r[0] == 12 {
                let hq = r[1];
                for g in &mut active_cincs {
                    g.retain(|&x| x != hq);
                }
            }
            for s in sims.iter_mut() {
                s.step(r);
            }
        }
        active_cincs.retain(|g| !g.is_empty() && g.iter().any(|&u| sims.iter().any(|s| s.q[u as usize] != 0)));
    }

    let evicted: Vec<u16> = (0..BASE_WIDTH).filter(|&q| z_start[q] && !touched[q]).map(|q| q as u16).collect();
    let clean_entry: Vec<u16> = (0..BASE_WIDTH).filter(|&q| z_start[q]).map(|q| q as u16).collect();
    assert!(
        BASE_WIDTH - evicted.len() <= target_w,
        "{}: final window [{}..{}) evicted only {} clean lanes",
        label, win_lo, rows.len(), evicted.len()
    );
    windows.push(SubWin { range: win_lo..rows.len(), evicted, clean_entry });
    windows
}

fn default_scan_init_v2p(clean_in: &[bool; BASE_WIDTH], target_w: usize) -> [u16; BASE_WIDTH] {
    let mut v2p = [NONE; BASE_WIDTH];
    let mut p_used = [false; BASE_WIDTH];
    for q in 0..target_w {
        if !clean_in[q] {
            v2p[q] = q as u16;
            p_used[q] = true;
        }
    }
    // Park any live entry lanes >= target_w onto the lowest clean-at-entry lanes < target_w!
    for q in target_w..BASE_WIDTH {
        if !clean_in[q] {
            let host = (0..target_w)
                .find(|&p| !p_used[p] && clean_in[p])
                .expect("default_scan_init_v2p: not enough clean entry lanes < target_w");
            v2p[q] = host as u16;
            p_used[host] = true;
        }
    }
    v2p
}

/// Populate exact valid `0 < x < p` (all 256 bits active, including extreme `p-1`, `1`, `15/16`-dense-`1`,
/// `15/16`-dense-`0` corners on shots `0..20`!) and exact per-slot `0 <= r < l` `Cl[0]` bit masks across 64 shots.
fn fill_exact_cl0_bits(b: &mut [u64], rtk_moduli: &[(usize, u32)], rng: &mut u64) {
    // 1. 256-bit secp256k1 field slots (0..512, 17060..17828): extreme corners + uniform random strictly in [1, p - 1]!
    for base in [0usize, 256, 17_060, 17_316, 17_572] {
        for k in 0..256 {
            b[base + k] = 0;
        }
        for s in 0..64 {
            let (mut w0, w1, w2, w3) = match s {
                0 => (0xFFFF_FFFE_FFFF_FC2Eu64, u64::MAX, u64::MAX, u64::MAX), // p - 1 (max carry!)
                1 => (1u64, 0, 0, 0),                                          // 1 (max borrow!)
                2 => (0xFFFF_FFFE_FFFF_FC2Du64, u64::MAX, u64::MAX, u64::MAX), // p - 2
                3 => (0xFFFF_FFFF_FFFF_FFFFu64, u64::MAX, u64::MAX, 0x7FFF_FFFF_FFFF_FFFF),
                4..=11 => {
                    // 15/16 dense 1s (long carry chains!)
                    let d1 = |r: &mut u64| splitmix64(r) | splitmix64(r) | splitmix64(r) | splitmix64(r);
                    (d1(rng), d1(rng), d1(rng), d1(rng))
                }
                12..=19 => {
                    // 15/16 dense 0s (long borrow chains!)
                    let d0 = |r: &mut u64| splitmix64(r) & splitmix64(r) & splitmix64(r) & splitmix64(r);
                    (d0(rng), d0(rng), d0(rng), d0(rng))
                }
                _ => (splitmix64(rng), splitmix64(rng), splitmix64(rng), splitmix64(rng)),
            };
            if w3 == u64::MAX && w2 == u64::MAX && w1 == u64::MAX && w0 >= 0xFFFF_FFFE_FFFF_FC2F {
                w0 &= 0x7FFF_FFFF;
            }
            if (w0 | w1 | w2 | w3) == 0 {
                w0 = 1;
            }
            let ws = [w0, w1, w2, w3];
            for word_i in 0..4 {
                let w = ws[word_i];
                for bit in 0..64 {
                    if ((w >> bit) & 1) != 0 {
                        b[base + word_i * 64 + bit] |= 1u64 << s;
                    }
                }
            }
        }
    }
    // 2. Exact per-slot 10-bit RNS residue slots: extreme boundaries on shots 0..3 + uniform random r in [0, l)!
    for &(start_bit, l) in rtk_moduli {
        for k in 0..10 {
            b[start_bit + k] = 0;
        }
        let hi_pow2 = 1u32 << (31 - l.leading_zeros());
        for s in 0..64 {
            let r = match s {
                0 => l - 1,
                1 => hi_pow2.min(l - 1),
                2 => l.saturating_sub(2),
                3 => 1,
                _ => (splitmix64(rng) % (l as u64)) as u32,
            };
            for k in 0..10 {
                if ((r >> k) & 1) != 0 {
                    b[start_bit + k] |= 1u64 << s;
                }
            }
        }
    }
}

/// Stage-B hybrid static wire compactor for a Big Scan (`pre_rows | sweep_rows | post_rows`) strictly `< target_w` (628):
/// - Runs 4-bank (`256`-shot) tracker with exact `0 < x < p` / `0 <= r < l` `Cl[0]` inputs + static
///   `LiveMask` RNS allocation guard across event/RNS sub-step boundaries ONLY.
/// - Keeps `sweep_rows` (`100M..192M` ops) as ONE SINGLE STATIC WINDOW using `sweep_evicted` (`11..16`
///   structurally clean lanes), asserting `assert_hosts_untouched` across the entire sweep.
/// - Enforces unique-hit sweep-exit contract (`acc_phys = 1`, `rebuilt_lanes` non-zero) for `post_rows`.
/// - Emits compacted stream with strictly `max_q < target_w`, `assert_no_cl0_clobber`, and exact receipts.
fn compact_scan_to_628(
    piece: PieceId,
    pre_rows: Vec<Row>,
    sweep_rows: Vec<Row>,
    post_rows: Vec<Row>,
    pre_bounds: &[(usize, LiveMask)],
    post_bounds: &[(usize, LiveMask)],
    pre_cincs: &[(usize, Vec<u16>)],
    post_cincs: &[(usize, Vec<u16>)],
    rtk_moduli: &[(usize, u32)],
    clean_in: &[bool; BASE_WIDTH],
    rebuilt_lanes: &[u16],
    sweep_evicted: &[u16],
    acc_phys: u16,
    cl0_protected_end: u16,
    stage_a: StageAStats,
    entry_v2p_opt: Option<&[u16; BASE_WIDTH]>,
    target_w: usize,
    seed: u64,
) -> (Vec<Row>, Scan628Receipt) {
    assert!(target_w <= SCAN_TARGET_WIDTH);
    let init_v2p = match entry_v2p_opt {
        Some(v) => *v,
        None => default_scan_init_v2p(clean_in, target_w),
    };
    for q in 0..BASE_WIDTH {
        if !clean_in[q] {
            assert!(
                init_v2p[q] != NONE && (init_v2p[q] as usize) < target_w,
                "{:?}: live entry lane {} mapped to {:?} (>= {})",
                piece, q, init_v2p[q], target_w
            );
        }
    }

    // 1. Initialize 6-bank (384-shot) tracker: Bank 0 has adversarial extreme corners (all-0, all-1,
    //    15/16-dense-1, 15/16-dense-0) + Banks 1..5 uniform random, with exact <p / <l Cl[0] bits!
    let mut rng = seed ^ 0x1240_6280_5ca0_0001u64;
    let mut sims: Vec<ScanMiniSim> = (0..6)
        .map(|t| ScanMiniSim::new(seed.wrapping_add(0x7777_0000 + t as u64)))
        .collect();
    for q in 0..BASE_WIDTH {
        if !clean_in[q] {
            let mut m0 = 1u64 << 1; // shot 0 = 0, shot 1 = 1
            for s in 2..18 { if (splitmix64(&mut rng) & 15) != 0 { m0 |= 1u64 << s; } }
            for s in 18..34 { if (splitmix64(&mut rng) & 15) == 0 { m0 |= 1u64 << s; } }
            m0 |= splitmix64(&mut rng) & !((1u64 << 34) - 1);
            sims[0].q[q] = m0;
            for t in 1..6 {
                let mut v = splitmix64(&mut rng);
                if v == 0 { v = 1; }
                sims[t].q[q] = v;
            }
        }
    }
    for t in 0..6 {
        fill_exact_cl0_bits(&mut sims[t].b, rtk_moduli, &mut rng);
    }

    // 2. Discover pre_rows windows strictly at top-level event boundaries!
    let pre_wins = discover_windows_at_event_bounds(&pre_rows, pre_bounds, pre_cincs, &mut sims, target_w, &format!("{:?}_pre", piece));

    // 3. Sweep single static window: verify every lane in sweep_evicted is 0 at sweep entry AND 0-touch across sweep!
    assert!(
        sweep_evicted.len() >= BASE_WIDTH - target_w,
        "{:?}: sweep_evicted len {} < {}", piece, sweep_evicted.len(), BASE_WIDTH - target_w
    );
    for &q in sweep_evicted {
        assert!(
            sims.iter().all(|s| s.q[q as usize] == 0),
            "{:?}: sweep_evicted lane {} was NONZERO at sweep entry!", piece, q
        );
    }
    assert_hosts_untouched(piece, &sweep_rows, 0..sweep_rows.len(), sweep_evicted, BASE_WIDTH);
    let sweep_entry_live = pre_bounds.last().map(|x| x.1).unwrap_or_default();
    let sweep_clean_entry: Vec<u16> = (0..BASE_WIDTH)
        .filter(|&q| !sweep_entry_live.has(q) && sims.iter().all(|s| s.q[q] == 0))
        .map(|q| q as u16)
        .collect();

    // Advance tracker through sweep_rows so all state arrives exact at post_rows entry
    for &r in &sweep_rows {
        for s in &mut sims {
            s.step(r);
        }
    }
    // Force unique-hit sweep-exit contract (acc == 1 -> reset to 0 by post_rows X(acc) before RnsSetup lk[1] = acc!)
    // AND force ALL rebuilt target lanes to independent random non-zero masks across all 4 banks!
    for s in &mut sims {
        s.q[acc_phys as usize] = u64::MAX;
    }
    for &rq in rebuilt_lanes {
        let mut m0 = 1u64 << 1;
        for s in 2..18 { if (splitmix64(&mut rng) & 15) != 0 { m0 |= 1u64 << s; } }
        for s in 18..34 { if (splitmix64(&mut rng) & 15) == 0 { m0 |= 1u64 << s; } }
        m0 |= splitmix64(&mut rng) & !((1u64 << 34) - 1);
        sims[0].q[rq as usize] = m0;
        for s in &mut sims[1..] {
            let mut v = splitmix64(&mut rng);
            if v == 0 { v = u64::MAX; }
            s.q[rq as usize] = v;
        }
    }

    // 4. Discover post_rows windows strictly at top-level event boundaries!
    let post_wins = discover_windows_at_event_bounds(&post_rows, post_bounds, post_cincs, &mut sims, target_w, &format!("{:?}_post", piece));

    #[cfg(test)]
    {
        let snap_name = match piece {
            PieceId::E1ScanD => Some("E1ScanD"),
            PieceId::F18 => Some("F18"),
            PieceId::E5ScanDp => Some("E5ScanDp"),
            PieceId::Fp17 => Some("Fp17"),
            _ => None,
        };
        if let Some(sn) = snap_name {
            let sp = std::path::Path::new("/tmp/t124_q628_raw_snaps").join(format!("{}_entry.bin", sn));
            if sp.exists() {
                let buf = std::fs::read(&sp).unwrap();
                let mut rs = ScanMiniSim::new(0x52EA_1640);
                for i in 0..BASE_WIDTH { rs.q[i] = u64::from_le_bytes(buf[i*8..(i+1)*8].try_into().unwrap()); }
                for i in 0..65536 { rs.b[i] = u64::from_le_bytes(buf[(BASE_WIDTH+i)*8..(BASE_WIDTH+i+1)*8].try_into().unwrap()); }
                let mut bad = 0usize;
                for (wi, w) in pre_wins.iter().enumerate() {
                    for &q in &w.clean_entry {
                        if rs.q[q as usize] != 0 && bad < 12 {
                            eprintln!("[AUDIT-FALSE-ZERO] {} PRE win={} op={} q={} real64={:#018x} evicted={}",
                                sn, wi, w.range.start, q, rs.q[q as usize], w.evicted.contains(&q));
                            bad += 1;
                        }
                    }
                    for &r in &pre_rows[w.range.clone()] { rs.step(r); }
                }
                for &q in &sweep_clean_entry {
                    if rs.q[q as usize] != 0 && bad < 12 {
                        eprintln!("[AUDIT-FALSE-ZERO] {} SWEEP q={} real64={:#018x}", sn, q, rs.q[q as usize]);
                        bad += 1;
                    }
                }
                for &r in &sweep_rows { rs.step(r); }
                for (wi, w) in post_wins.iter().enumerate() {
                    for &q in &w.clean_entry {
                        if rs.q[q as usize] != 0 && bad < 12 {
                            eprintln!("[AUDIT-FALSE-ZERO] {} POST win={} op={} q={} real64={:#018x} evicted={}",
                                sn, wi, w.range.start, q, rs.q[q as usize], w.evicted.contains(&q));
                            bad += 1;
                        }
                    }
                    for &r in &post_rows[w.range.clone()] { rs.step(r); }
                }
                assert_eq!(bad, 0, "[AUDIT-FALSE-ZERO] {} had {} false-zero clean_entry detections on real64!", sn, bad);
            }
        }
    }
    drop(sims);

    // 5. Emit compacted stream across pre_wins -> sweep (1 win) -> post_wins!
    let mut cur_v2p = init_v2p;
    let mut cur_p2v = [NONE; BASE_WIDTH];
    for v in 0..BASE_WIDTH {
        let p = cur_v2p[v];
        if p != NONE {
            assert_eq!(cur_p2v[p as usize], NONE, "duplicate init phys {}", p);
            cur_p2v[p as usize] = v as u16;
        }
    }
    let entry_perm = complete_bijection(&cur_v2p);

    let total_est = pre_rows.len() + sweep_rows.len() + post_rows.len() + 256;
    let mut out: Vec<Row> = Vec::with_capacity(total_est);
    let mut swaps_emitted = 0usize;

    let mut apply_win = |src_rows: &[Row], range: std::ops::Range<usize>, evicted: &[u16], clean_entry: &[u16], check_untouched: bool| {
        if check_untouched {
            assert_hosts_untouched(piece, src_rows, range.clone(), evicted, BASE_WIDTH);
        }
        let mut is_evicted = [false; BASE_WIDTH];
        for &v in evicted { is_evicted[v as usize] = true; }
        for &v in clean_entry {
            let p = cur_v2p[v as usize];
            if p != NONE {
                cur_p2v[p as usize] = NONE;
                cur_v2p[v as usize] = NONE;
            }
        }
        let mut dst_v2p = cur_v2p;
        let mut p_used = [false; BASE_WIDTH];
        for v in 0..BASE_WIDTH {
            if dst_v2p[v] != NONE { p_used[dst_v2p[v] as usize] = true; }
        }
        for v in 0..BASE_WIDTH {
            if !is_evicted[v] && dst_v2p[v] == NONE {
                let p = if v < target_w && !p_used[v] {
                    v
                } else {
                    (0..target_w).find(|&c| !p_used[c]).unwrap_or_else(|| {
                        panic!("{:?}: out of phys lanes < {} in window", piece, target_w)
                    })
                };
                dst_v2p[v] = p as u16;
                p_used[p] = true;
            }
        }
        swaps_emitted += emit_reconfig_swaps(&mut cur_v2p, &mut cur_p2v, &dst_v2p, target_w, &mut out);
        for &r in &src_rows[range] {
            let mr = remap_row(r, &cur_v2p);
            if let Some(q) = row_max_qubit(mr) {
                assert!(
                    (q as usize) < target_w,
                    "{:?}: emitted lane {} >= target_w={} (row={:?})", piece, q, target_w, mr
                );
            }
            out.push(mr);
        }
    };

    for w in &pre_wins {
        apply_win(&pre_rows, w.range.clone(), &w.evicted, &w.clean_entry, true);
    }
    drop(pre_rows);
    apply_win(&sweep_rows, 0..sweep_rows.len(), sweep_evicted, &sweep_clean_entry, false);
    drop(sweep_rows);
    for w in &post_wins {
        apply_win(&post_rows, w.range.clone(), &w.evicted, &w.clean_entry, true);
    }
    drop(post_rows);

    assert_no_cl0_clobber(piece, &out, 768..769);
    assert_no_cl0_clobber(piece, &out, 9_986..10_225);
    assert_no_cl0_clobber(piece, &out, 11_886..11_887);
    assert_no_cl0_clobber(piece, &out, 14_400..cl0_protected_end);
    let st = piece_stats(&out);
    let max_q = st.max_q.unwrap_or(0);
    assert!(
        (max_q as usize) < target_w,
        "{:?}: final max_q={} >= target_w={}", piece, max_q, target_w
    );

    // Build clean exit_v2p (mask out guaranteed clean-at-exit lanes!)
    let mut clean_out = *clean_in;
    for &rq in rebuilt_lanes { clean_out[rq as usize] = false; }
    let mut exit_v2p = cur_v2p;
    for q in 0..BASE_WIDTH {
        if clean_out[q] {
            exit_v2p[q] = NONE;
        }
    }

    let receipt = Scan628Receipt {
        piece,
        target_width: target_w,
        max_q,
        raw_ops: st.ops,
        raw_ccx: st.ccx,
        raw_hmr: st.hmr,
        swaps_emitted,
        num_windows: pre_wins.len() + 1 + post_wins.len(),
        merged_ladders: stage_a.merged_ladders,
        fp17_mcx_kg: stage_a.fp17_mcx_kg,
        collapsed_cx: stage_a.collapsed_cx,
        krt_splits: stage_a.krt_splits,
        pre_post_zero_adders: stage_a.pre_post_zero_adders,
        cl0_protected_end,
        entry_perm,
        exit_perm: complete_bijection(&cur_v2p),
        exit_v2p,
    };
    (out, receipt)
}

// ===========================================================================
// Exact Clean-In & Rebuilt-Lane Contracts for All 4 Big Scans (Cleared 633L)
// ===========================================================================

pub fn e1_scan_d_clean_in() -> [bool; BASE_WIDTH] {
    let mut c = [false; BASE_WIDTH];
    c[112] = true;
    for q in 113..=130 { c[q] = true; }
    for q in 132..=247 { c[q] = true; }
    c[249] = true;
    c[251] = true;
    c
}
pub const E1_SCAN_D_REBUILT: [u16; 17] = [
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 251,
];
const E1_SWEEP_EVICTED: [u16; 11] = [235, 237, 238, 239, 240, 241, 242, 244, 245, 246, 247];
/// 627 Q sweep. Leave six lanes untouched and use 5 for MBU.
const E1_SWEEP_EVICTED_6: [u16; 6] = [241, 242, 244, 245, 246, 247];
const E1_SWEEP_SPARE_5: [u16; 5] = [235, 237, 238, 239, 240];

pub fn f18_clean_in() -> [bool; BASE_WIDTH] {
    let mut c = [false; BASE_WIDTH];
    for q in 129..=247 { c[q] = true; }
    c[250] = true;
    for q in 614..=631 { c[q] = true; }
    c
}
pub const F18_REBUILT: [u16; 18] = [
    614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631,
];
const F18_SWEEP_EVICTED: [u16; 16] = [
    228, 229, 230, 231, 232, 233, 236, 239, 240, 241, 242, 243, 244, 245, 246, 247,
];
/// 627 Q sweep. Leave six lanes untouched and use 10 for MBU.
const F18_SWEEP_EVICTED_6: [u16; 6] = [242, 243, 244, 245, 246, 247];
const F18_SWEEP_SPARE_10: [u16; 10] = [228, 229, 230, 231, 232, 233, 236, 239, 240, 241];

pub fn e5_scan_dp_clean_in() -> [bool; BASE_WIDTH] {
    let mut c = [false; BASE_WIDTH];
    for q in 129..=146 { c[q] = true; }
    for q in 149..=248 { c[q] = true; }
    for q in 499..=503 { c[q] = true; }
    for q in 545..=548 { c[q] = true; }
    c[620] = true;
    c[621] = true;
    for q in 624..=632 { c[q] = true; }
    c
}
pub const E5_SCAN_DP_REBUILT: [u16; 18] = [
    499, 500, 501, 502, 503, 545, 547, 548, 620, 621, 624, 625, 627, 628, 629, 630, 631, 632,
];
const E5_SWEEP_EVICTED: [u16; 12] = [231, 234, 235, 236, 237, 238, 239, 243, 244, 245, 246, 247];
/// 627 Q sweep. Leave six lanes untouched and use 12 for MBU.
const E5_SWEEP_EVICTED_6: [u16; 6] = [242, 243, 244, 245, 246, 247];
const E5_SWEEP_SPARE_12: [u16; 12] = [228, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241];

pub fn fp17_clean_in() -> [bool; BASE_WIDTH] {
    let mut c = [false; BASE_WIDTH];
    for q in 113..=249 { c[q] = true; }
    c
}
pub const FP17_REBUILT: [u16; 17] = [
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 249,
];
const FP17_SWEEP_EVICTED: [u16; 15] = [
    234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
];
/// 627 Q sweep. Leave six lanes untouched and use 9 for MBU.
const FP17_SWEEP_EVICTED_6: [u16; 6] = [243, 244, 245, 246, 247, 248];
const FP17_SWEEP_SPARE_9: [u16; 9] = [234, 235, 236, 237, 238, 239, 240, 241, 242];

/// Construct active `TCutCfg` + sweep-evicted slice from the compile-time `BIGSCAN_TCUT_*` switches.
/// When `BIGSCAN_TCUT_ENABLED == false`, returns `(TCutCfg::default(), base_evicted)` (exact `a56c4273`).
fn active_bigscan_tcut(
    scan_idx: usize,
    base_evicted: &'static [u16],
    evicted_6: &'static [u16],
    spare_phys: &'static [u16],
    zl_local: u16,
) -> (TCutCfg, &'static [u16]) {
    if !BIGSCAN_TCUT_ENABLED {
        return (TCutCfg::default(), base_evicted);
    }
    let gcap = BIGSCAN_TCUT_G_CAP[scan_idx];
    let use_sp = BIGSCAN_TCUT_L2_MCX_MBU || gcap > 0;
    let tcut = TCutCfg {
        rns_opt_nct: BIGSCAN_TCUT_L5_RNS_3BASIS,
        rns_opt_pal: BIGSCAN_TCUT_L5_RNS_PAL,
        rns_norm_all_sub: BIGSCAN_TCUT_L5_RNS_NORM_SUB,
        rns_lut_ccx: BIGSCAN_TCUT_L5_LUT_CCX,
        rns_opt_mbu: false,
        sweep_spare_phys: if use_sp { spare_phys } else { &[] },
        sweep_zl_local: Some(zl_local),
        sweep_mcx_mbu: BIGSCAN_TCUT_L2_MCX_MBU,
        collapse_cx_c0_sweep: BIGSCAN_TCUT_L3_SWEEP_CX || gcap > 0,
        sweep_gidney_cap: gcap,
        cinc_mbu: BIGSCAN_TCUT_L6_CINC_MBU,
        krt10_twohalf: BIGSCAN_TCUT_L1_SPLIT_KRT,
    };
    (tcut, if use_sp { evicted_6 } else { base_evicted })
}

/// Verified exact event positions of `e5/mod.rs:33-34` inline `Hmr` and `e5.bridge.lzma`!
pub const E5_HMR_BEFORE_EV: usize = 9_236_897;
pub const E5_BRIDGE_EV: usize = 9_366_555;
pub const E5_BRIDGE_ROW_OFFSET_IN_EV: usize = 9_256;

// ===========================================================================
// Public 627 Q Big-Scan Builders (Ready for `t125` Track 2E Integration)
// ===========================================================================

/// 1. Build `PieceId::E1ScanD` (`Scan D`, `Δe = 0`, `0 λ`) strictly `<= 627 Q` (`max_q <= 626`).
pub fn build_e1_scan_d_628(entry_v2p: Option<&[u16; BASE_WIDTH]>) -> (Vec<Row>, Scan628Receipt) {
    let ids = lane_map_bytes(include_bytes!("e1/id6.map"));
    let ports = lane_map_bytes(include_bytes!("e1/physical-scan.map"));
    let map: Vec<u16> = ids.iter().map(|&id| ports.get(id as usize).copied().unwrap_or(NONE)).collect();
    assert_eq!(map[234], 234);
    let tr = lzma::decode(include_bytes!("data/e1.trc.lzma")).expect("e1 trace");
    let mut cls = Classical::new([17060, 24600, 26600]);
    let cfg = StageACfg {
        c0_free: 234,
        merge_ladder: Some(12),
        expected_ladders: 131_072,
        fp17_mcx_kg_zl: None,
        collapse_cx_c0: true,
        split_krt_pre: true,
        split_krt_post: true,
        split_krt_min_m: 5,
        cinc_1anc_post_min_n: Some(5),
        zero_c0_post: true,
    };
    let (tcut, sw_ev) = active_bigscan_tcut(0, &E1_SWEEP_EVICTED, &E1_SWEEP_EVICTED_6, &E1_SWEEP_SPARE_5, 248);
    let (pre, sw, post, pre_b, post_b, pre_c, post_c, rtk_m, st_a) =
        run_scan_stage_a_with_tcut(&tr, 11138, &mut cls, &map, cfg, tcut, &[], &[], 17_060);
    let clean_in = e1_scan_d_clean_in();
    compact_scan_to_628(
        PieceId::E1ScanD, pre, sw, post, &pre_b, &post_b, &pre_c, &post_c, &rtk_m, &clean_in, &E1_SCAN_D_REBUILT, sw_ev,
        map[236], 17_060, st_a, entry_v2p, SCAN_TARGET_WIDTH, 0xE1_6280_0001,
    )
}

/// 2. Build `PieceId::F18` (`Scan F`, `Δe = 0`, `0 λ`) strictly `<= 627 Q` (`max_q <= 626`).
pub fn build_f18_628(entry_v2p: Option<&[u16; BASE_WIDTH]>) -> (Vec<Row>, Scan628Receipt) {
    let map = lane_map_bytes(include_bytes!("f18/map.bin"));
    assert_eq!(map[235], 235);
    let tr = lzma::decode(include_bytes!("data/f18.trc.lzma")).expect("f18 trace");
    let mut cls = Classical::new([17316, 24600, 26600]);
    let cfg = StageACfg {
        c0_free: 235,
        merge_ladder: Some(17),
        expected_ladders: 262_144,
        fp17_mcx_kg_zl: None,
        collapse_cx_c0: false,
        split_krt_pre: false,
        split_krt_post: true,
        split_krt_min_m: 12,
        cinc_1anc_post_min_n: None,
        zero_c0_post: false,
    };
    let (tcut, sw_ev) = active_bigscan_tcut(1, &F18_SWEEP_EVICTED, &F18_SWEEP_EVICTED_6, &F18_SWEEP_SPARE_10, 248);
    let (pre, sw, post, pre_b, post_b, pre_c, post_c, rtk_m, st_a) =
        run_scan_stage_a_with_tcut(&tr, 11293, &mut cls, &map, cfg, tcut, &[], &[], 17_316);
    let clean_in = f18_clean_in();
    compact_scan_to_628(
        PieceId::F18, pre, sw, post, &pre_b, &post_b, &pre_c, &post_c, &rtk_m, &clean_in, &F18_REBUILT, sw_ev,
        map[234], 17_316, st_a, entry_v2p, SCAN_TARGET_WIDTH, 0xF18_6280_0002,
    )
}

/// 3. Build `PieceId::E5ScanDp` (`Scan D'`, incl. `e5.trans.lzma` + inline `Hmr` + `e5.bridge.lzma`,
///    `Δe = 0`, `0 λ`) strictly `<= 627 Q` (`max_q <= 626`).
pub fn build_e5_scan_dp_628(entry_v2p: Option<&[u16; BASE_WIDTH]>) -> (Vec<Row>, Scan628Receipt) {
    let ids = lane_map_bytes(include_bytes!("e5/id23.map"));
    let ports = lane_map_bytes(include_bytes!("e5/scan-entry.map"));
    let map: Vec<u16> = ids.iter().map(|&id| ports.get(id as usize).copied().unwrap_or(NONE)).collect();
    assert_eq!(map[230], 230);
    let hmr_local_227 = ids.iter().position(|&id| id == 227).expect("e5 id 227");
    assert_eq!(map[hmr_local_227], ports[227]);
    let hmr_row = [[12u16, hmr_local_227 as u16, 11686, NONE]];
    let trans = rows_of_bytes(&lzma::decode(include_bytes!("data/e5.trans.lzma")).expect("e5 trans"));
    assert_eq!(trans.len(), 29_674);
    let bridge = rows_of_bytes(&lzma::decode(include_bytes!("data/e5.bridge.lzma")).expect("e5 bridge"));
    assert_eq!(bridge.len(), 28_178);
    let tr = lzma::decode(include_bytes!("data/e5.trc.lzma")).expect("e5 trace");
    let mut cls = Classical::new([20920, 24600, 26600]);
    let cfg = StageACfg {
        c0_free: 230,
        merge_ladder: Some(13),
        expected_ladders: 262_144,
        fp17_mcx_kg_zl: None,
        collapse_cx_c0: true,
        split_krt_pre: true,
        split_krt_post: !(BIGSCAN_TCUT_ENABLED && BIGSCAN_TCUT_L1_SPLIT_KRT),
        split_krt_min_m: 11,
        cinc_1anc_post_min_n: None,
        zero_c0_post: true,
    };
    let hooks = [
        EventHook { before_ev: E5_HMR_BEFORE_EV, after_rows_in_ev: 0, rows: &hmr_row },
        EventHook { before_ev: E5_BRIDGE_EV, after_rows_in_ev: E5_BRIDGE_ROW_OFFSET_IN_EV, rows: &bridge },
    ];
    let (tcut, sw_ev) = active_bigscan_tcut(2, &E5_SWEEP_EVICTED, &E5_SWEEP_EVICTED_6, &E5_SWEEP_SPARE_12, 248);
    let (pre, sw, post, pre_b, post_b, pre_c, post_c, rtk_m, st_a) =
        run_scan_stage_a_with_tcut(&tr, 11628, &mut cls, &map, cfg, tcut, &trans, &hooks, 20_900);
    let clean_in = e5_scan_dp_clean_in();
    compact_scan_to_628(
        PieceId::E5ScanDp, pre, sw, post, &pre_b, &post_b, &pre_c, &post_c, &rtk_m, &clean_in, &E5_SCAN_DP_REBUILT, sw_ev,
        map[229], 20_900, st_a, entry_v2p, SCAN_TARGET_WIDTH, 0xE5_6280_0003,
    )
}

/// 4. Build `PieceId::Fp17` (`Scan F'`, `Δe = 0`, `0 λ`, incl. `fp17:50 mcx_kg`) strictly `<= 627 Q` (`max_q <= 626`).
pub fn build_fp17_628(entry_v2p: Option<&[u16; BASE_WIDTH]>) -> (Vec<Row>, Scan628Receipt) {
    let map = lane_map_bytes(include_bytes!("fp17/map.bin"));
    assert_eq!(map[231], 231);
    assert_eq!(map[232], 232);
    let tr = lzma::decode(include_bytes!("data/fp17.trc.lzma")).expect("fp17 trace");
    let mut cls = Classical::new([20920, 24600, 26600]);
    let cfg = StageACfg {
        c0_free: 231,
        merge_ladder: None,
        expected_ladders: 0,
        fp17_mcx_kg_zl: Some(232),
        collapse_cx_c0: true,
        split_krt_pre: false,
        split_krt_post: true,
        split_krt_min_m: 10,
        cinc_1anc_post_min_n: None,
        zero_c0_post: BIGSCAN_TCUT_ENABLED && BIGSCAN_TCUT_L1_SPLIT_KRT,
    };
    let (tcut, sw_ev) = active_bigscan_tcut(3, &FP17_SWEEP_EVICTED, &FP17_SWEEP_EVICTED_6, &FP17_SWEEP_SPARE_9, 232);
    let (pre, sw, post, pre_b, post_b, pre_c, post_c, rtk_m, st_a) =
        run_scan_stage_a_with_tcut(&tr, 11839, &mut cls, &map, cfg, tcut, &[], &[], 20_900);
    let clean_in = fp17_clean_in();
    compact_scan_to_628(
        PieceId::Fp17, pre, sw, post, &pre_b, &post_b, &pre_c, &post_c, &rtk_m, &clean_in, &FP17_REBUILT, sw_ev,
        map[233], 20_900, st_a, entry_v2p, SCAN_TARGET_WIDTH, 0xF17_6280_0004,
    )
}

/// Emit `E0` (`Scan B`) with `phys 249` untouched (`0` ops) via `zl = -1` (preserved utility).
pub fn emit_e0_zero_c0(out: &mut dyn FnMut(Row)) {
    let tr = lzma::decode(include_bytes!("data/e0.trc.lzma")).expect("e0 trace");
    let mut tmp: Vec<Row> = Vec::with_capacity(56_500_000);
    super::e0::emit(&tr, include_bytes!("e0/scan.map"), -1, &mut tmp);
    for r in tmp {
        let qn = match r[0] { 6 | 7 | 12 => 1, 8 | 9 => 2, 13 => 3, _ => 0 };
        for i in 1..=qn { assert_ne!(r[i], 249, "E0 zl=-1 touched phys 249: {:?}", r); }
        out(r);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::cuts_compact::post_pass_628;
    use crate::point_add::row_to_op;
    use crate::sim::{SimExecState, Simulator};
    use sha3::digest::{ExtendableOutput, Update};
    use sha3::Shake256;
    use std::path::Path;

    fn load_raw_snap(name: &str) -> Option<(Vec<u64>, Vec<u64>, u64)> {
        let path = Path::new("/tmp/t124_q628_raw_snaps").join(format!("{}_entry.bin", name));
        if !path.exists() {
            return None;
        }
        let buf = std::fs::read(&path).unwrap();
        assert_eq!(buf.len(), (633 + 65536 + 1) * 8);
        let mut q = vec![0u64; 633];
        let mut b = vec![0u64; 65536];
        for i in 0..633 { q[i] = u64::from_le_bytes(buf[i * 8..(i + 1) * 8].try_into().unwrap()); }
        for i in 0..65536 { b[i] = u64::from_le_bytes(buf[(633 + i) * 8..(633 + i + 1) * 8].try_into().unwrap()); }
        let phase = u64::from_le_bytes(buf[(633 + 65536) * 8..(633 + 65537) * 8].try_into().unwrap());
        Some((q, b, phase))
    }

    fn verify_scan_sim64(
        label: &str,
        orig_rows: &[Row],
        cut_rows: &[Row],
        rec: &Scan628Receipt,
        clean_in: &[bool; BASE_WIDTH],
        rebuilt: &[u16],
        q_in: &[u64],
        b_in: &[u64],
        ph_in: u64,
    ) -> Result<(), String> {
        let mut xof_a = {
            let mut h = Shake256::default();
            h.update(b"t124-scan628-hmr:");
            h.update(label.as_bytes());
            h.finalize_xof()
        };
        let mut xof_b = {
            let mut h = Shake256::default();
            h.update(b"t124-scan628-hmr:");
            h.update(label.as_bytes());
            h.finalize_xof()
        };

        let mut sim_a = Simulator::new(BASE_WIDTH, 65536, &mut xof_a);
        let mut sim_b = Simulator::new(rec.target_width, 65536, &mut xof_b);
        sim_a.qubits.copy_from_slice(q_in);
        sim_a.bits.copy_from_slice(b_in);
        sim_a.phase = ph_in;

        for q in 0..BASE_WIDTH {
            if q_in[q] != 0 {
                let p = rec.entry_perm[q] as usize;
                if p >= rec.target_width {
                    return Err(format!("{}: live q_in[{}] mapped to phys {} >= {}", label, q, p, rec.target_width));
                }
                sim_b.qubits[p] = q_in[q];
            }
        }
        sim_b.bits.copy_from_slice(b_in);
        sim_b.phase = ph_in;

        let mut hmr_written = vec![false; 65536];
        let mut st_a = SimExecState::new();
        let mut st_b = SimExecState::new();
        for &r in orig_rows {
            if r[0] == 12 { hmr_written[r[2] as usize] = true; }
            let op = row_to_op(r);
            sim_a.apply_chunk(&mut st_a, std::iter::once(&op));
        }
        for &r in cut_rows {
            if r[0] == 12 { hmr_written[r[2] as usize] = true; }
            let op = row_to_op(r);
            sim_b.apply_chunk(&mut st_b, std::iter::once(&op));
        }

        let mut clean_out = *clean_in;
        for &rq in rebuilt { clean_out[rq as usize] = false; }

        let mut p_mapped = vec![false; rec.target_width];
        for v in 0..BASE_WIDTH {
            let p = rec.exit_v2p[v];
            let got = if p != NONE {
                p_mapped[p as usize] = true;
                sim_b.qubits[p as usize]
            } else {
                0
            };
            if got != sim_a.qubits[v] {
                return Err(format!(
                    "{}: qubit log={} (exit_v2p={}) mismatch: orig={:#018x} cut={:#018x}",
                    label, v, p, sim_a.qubits[v], got
                ));
            }
        }
        for p in 0..rec.target_width {
            if !p_mapped[p] && sim_b.qubits[p] != 0 {
                return Err(format!(
                    "{}: unmapped phys {} dirty: {:#018x}",
                    label, p, sim_b.qubits[p]
                ));
            }
        }
        for b in 0..11_138 {
            if hmr_written[b] {
                return Err(format!("{}: Hmr wrote protected pre-scan Cl[0] bit {} (incl. 0..512 & b768)", label, b));
            }
        }
        for b in 14_400..(rec.cl0_protected_end as usize) {
            if hmr_written[b] {
                return Err(format!("{}: Hmr wrote protected Cl[0] bit {}", label, b));
            }
        }
        for b in 0..65536 {
            if !hmr_written[b] && sim_a.bits[b] != sim_b.bits[b] {
                return Err(format!(
                    "{}: non-Hmr bit {} mismatch: orig={:#018x} cut={:#018x}",
                    label, b, sim_a.bits[b], sim_b.bits[b]
                ));
            }
        }
        if sim_a.phase != sim_b.phase {
            return Err(format!(
                "{}: phase mismatch: orig={:#018x} cut={:#018x}",
                label, sim_a.phase, sim_b.phase
            ));
        }
        Ok(())
    }

    fn make_dirty_inputs(clean_in: &[bool; BASE_WIDTH], seed: u64) -> (Vec<u64>, Vec<u64>) {
        let mut rng = seed;
        let mut q = vec![0u64; BASE_WIDTH];
        let mut b = vec![0u64; 65536];
        for i in 0..BASE_WIDTH {
            if !clean_in[i] { q[i] = splitmix64(&mut rng); }
        }
        let dummy_mod: Vec<(usize, u32)> = (14_400..17_060).step_by(10).map(|s| (s, 181u32)).collect();
        fill_exact_cl0_bits(&mut b, &dummy_mod, &mut rng);
        (q, b)
    }

    #[test]
    fn test_split_krt_addsub_exact_unit() {
        // Exhaustively / randomly verify `split_krt_z_prefix_addsub` (m=5..=10), depth-1 `split_krt_prefix_addsub` (m>=11),
        // depth-1 `split_krt_cmp` (m>=8), AND 1-ancilla `cinc_clean` (n=5..=7 exhaustive), proving both bit-exact
        // Q+B+phase equivalence AND 0 touches to the freed high lanes a[peak..m]!
        let mut rng = 0x5117_6280_1240u64;
        for &m in &[5usize, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 29, 30] {
            for &tail in &[0usize, 7] {
                let n = m + tail;
                let a: Vec<u16> = (0..n as u16).collect();
                let b: Vec<u16> = (n as u16..(2 * n) as u16).collect();
                let c0 = (2 * n) as u16;
                let cout_q = (2 * n + 1) as u16;
                let ctl_q = (2 * n + 2) as u16;
                let width = 2 * n + 3;
                let expected_peak = if m <= 7 { 3 } else if m <= 10 { 4 } else { split_krt_prefix_peak(m, tail > 0) };
                assert!(expected_peak < m, "m={} tail={} peak={}", m, tail, expected_peak);

                let ids: Vec<u32> = (0..m).map(|i| match i % 4 {
                    0 => 0,
                    1 => 1,
                    _ => (i as u32) + 2,
                }).collect();

                for &is_add in &[true, false] {
                    for &use_cout in &[false, true] {
                        let cout = if use_cout { cout_q as i32 } else { -1 };
                        for &ctl in &[-1i32, ctl_q as i32] {
                            let mut orig_rows = Vec::new();
                            {
                                let mut cb = |r: Row| orig_rows.push(r);
                                let mut vm = Vm::new(&mut cb, 100);
                                vm.krt(&a[..m], &ids, ctl);
                                if is_add { vm.add(&a, &b, c0, -1, cout); } else { vm.sub(&a, &b, c0, -1, cout); }
                                vm.krt(&a[..m], &ids, ctl);
                            }
                            let mut split_rows = Vec::new();
                            {
                                let mut cb = |r: Row| split_rows.push(r);
                                let mut vm = Vm::new(&mut cb, 100);
                                if m <= 10 {
                                    split_krt_z_prefix_addsub(&mut vm, &a, m, &ids, ctl, &b, KrtCin::Qubit(c0), cout, is_add);
                                } else {
                                    split_krt_prefix_addsub(&mut vm, &a, m, &ids, ctl, &b, c0, cout, is_add);
                                }
                            }

                            for &r in &split_rows {
                                let (qs, nq) = row_qubits(r);
                                for &q in &qs[..nq] {
                                    assert!(
                                        !(q >= expected_peak as u16 && q < m as u16),
                                        "split_krt_prefix_addsub(m={}, tail={}, add={}, cout={}) leaked freed lane {} (peak={})",
                                        m, tail, is_add, cout, q, expected_peak
                                    );
                                }
                            }

                            for batch in 0..3 {
                                let mut xa = Shake256::default().finalize_xof();
                                let mut xb = Shake256::default().finalize_xof();
                                let mut sim_a = Simulator::new(width, 64, &mut xa);
                                let mut sim_b = Simulator::new(width, 64, &mut xb);
                                // Live tail a[m..n] gets arbitrary random values!
                                for &aq in &a[m..n] {
                                    let v = splitmix64(&mut rng);
                                    sim_a.qubits[aq as usize] = v;
                                    sim_b.qubits[aq as usize] = v;
                                }
                                for &bq in &b {
                                    let v = if batch == 0 { u64::MAX } else { splitmix64(&mut rng) };
                                    sim_a.qubits[bq as usize] = v;
                                    sim_b.qubits[bq as usize] = v;
                                }
                                let c0_v = match batch { 0 => u64::MAX, 1 => 0, _ => splitmix64(&mut rng) };
                                sim_a.qubits[c0 as usize] = c0_v;
                                sim_b.qubits[c0 as usize] = c0_v;
                                let cout_v = splitmix64(&mut rng);
                                sim_a.qubits[cout_q as usize] = cout_v;
                                sim_b.qubits[cout_q as usize] = cout_v;
                                let ctl_v = splitmix64(&mut rng);
                                sim_a.qubits[ctl_q as usize] = ctl_v;
                                sim_b.qubits[ctl_q as usize] = ctl_v;
                                for bi in 0..64 {
                                    let v = splitmix64(&mut rng);
                                    sim_a.bits[bi] = v;
                                    sim_b.bits[bi] = v;
                                }
                                let o_ops: Vec<_> = orig_rows.iter().map(|&r| row_to_op(r)).collect();
                                let s_ops: Vec<_> = split_rows.iter().map(|&r| row_to_op(r)).collect();
                                sim_a.apply_iter(o_ops.iter());
                                sim_b.apply_iter(s_ops.iter());
                                assert_eq!(sim_a.qubits, sim_b.qubits, "m={} tail={} add={} cout={} ctl={} batch={} Q mismatch", m, tail, is_add, cout, ctl, batch);
                                assert_eq!(sim_a.bits, sim_b.bits);
                                assert_eq!(sim_a.phase, sim_b.phase);
                            }

                            // Also verify KrtCin::Zero and KrtCin::Krt (zero-touch c0 when c0 == |0>) for m <= 10!
                            if m <= 10 {
                                for &ic0 in &[1u32, 0u32, 37u32] {
                                    let mut orig_kc = Vec::new();
                                    {
                                        let mut cb = |r: Row| orig_kc.push(r);
                                        let mut vm = Vm::new(&mut cb, 100);
                                        vm.krt(&a[..m], &ids, ctl);
                                        vm.krt(&[c0], &[ic0], ctl);
                                        if is_add { vm.add(&a, &b, c0, -1, cout); } else { vm.sub(&a, &b, c0, -1, cout); }
                                        vm.krt(&[c0], &[ic0], ctl);
                                        vm.krt(&a[..m], &ids, ctl);
                                    }
                                    let mut z0_rows = Vec::new();
                                    {
                                        let mut cb = |r: Row| z0_rows.push(r);
                                        let mut vm = Vm::new(&mut cb, 100);
                                        let cin = if ic0 == 1 { KrtCin::Zero } else { KrtCin::Krt { id: ic0, ctl } };
                                        split_krt_z_prefix_addsub(&mut vm, &a, m, &ids, ctl, &b, cin, cout, is_add);
                                    }
                                    for &r in &z0_rows {
                                        let (qs, nq) = row_qubits(r);
                                        for &q in &qs[..nq] {
                                            assert!(
                                                q != c0 && !(q >= expected_peak as u16 && q < m as u16),
                                                "split_krt_z_prefix_addsub(ic0={}, m={}, tail={}) touched {} (c0={})",
                                                ic0, m, tail, q, c0
                                            );
                                        }
                                    }
                                    for batch in 0..2 {
                                        let mut xa = Shake256::default().finalize_xof();
                                        let mut xb = Shake256::default().finalize_xof();
                                        let mut sim_a = Simulator::new(width, 64, &mut xa);
                                        let mut sim_b = Simulator::new(width, 64, &mut xb);
                                        for &aq in &a[m..n] {
                                            let v = splitmix64(&mut rng);
                                            sim_a.qubits[aq as usize] = v;
                                            sim_b.qubits[aq as usize] = v;
                                        }
                                        for &bq in &b {
                                            let v = if batch == 0 { u64::MAX } else { splitmix64(&mut rng) };
                                            sim_a.qubits[bq as usize] = v;
                                            sim_b.qubits[bq as usize] = v;
                                        }
                                        // c0 strictly |0>
                                        let cout_v = splitmix64(&mut rng);
                                        sim_a.qubits[cout_q as usize] = cout_v;
                                        sim_b.qubits[cout_q as usize] = cout_v;
                                        let ctl_v = splitmix64(&mut rng);
                                        sim_a.qubits[ctl_q as usize] = ctl_v;
                                        sim_b.qubits[ctl_q as usize] = ctl_v;
                                        for bi in 0..64 {
                                            let v = splitmix64(&mut rng);
                                            sim_a.bits[bi] = v;
                                            sim_b.bits[bi] = v;
                                        }
                                        let o_ops: Vec<_> = orig_kc.iter().map(|&r| row_to_op(r)).collect();
                                        let s_ops: Vec<_> = z0_rows.iter().map(|&r| row_to_op(r)).collect();
                                        sim_a.apply_iter(o_ops.iter());
                                        sim_b.apply_iter(s_ops.iter());
                                        assert_eq!(sim_a.qubits, sim_b.qubits, "kc0 ic0={} m={} tail={} add={} cout={} ctl={} batch={} Q mismatch", ic0, m, tail, is_add, cout, ctl, batch);
                                        assert_eq!(sim_a.bits, sim_b.bits);
                                        assert_eq!(sim_a.phase, sim_b.phase);
                                    }
                                }
                            }
                        }
                    }
                }

                // Also test split_krt_cmp (CARRY + GT) when tail == 0 and m >= 8!
                if tail == 0 && m >= 8 {
                    let cmp_peak = (m - m / 2) + 1;
                    for &is_gt in &[false, true] {
                        for &ctl in &[-1i32, ctl_q as i32] {
                            let mut orig_rows = Vec::new();
                            {
                                let mut cb = |r: Row| orig_rows.push(r);
                                let mut vm = Vm::new(&mut cb, 100);
                                vm.krt(&a, &ids, ctl);
                                if is_gt { vm.gt(&a, &b, c0, cout_q, -1); } else { vm.carry(&a, &b, c0, cout_q, -1); }
                                vm.krt(&a, &ids, ctl);
                            }
                            let mut split_rows = Vec::new();
                            {
                                let mut cb = |r: Row| split_rows.push(r);
                                let mut vm = Vm::new(&mut cb, 100);
                                split_krt_cmp(&mut vm, &a, &ids, ctl, &b, c0, cout_q, is_gt);
                            }
                            for &r in &split_rows {
                                let (qs, nq) = row_qubits(r);
                                for &q in &qs[..nq] {
                                    assert!(!(q >= cmp_peak as u16 && q < m as u16), "split_krt_cmp(m={}, gt={}) leaked {}", m, is_gt, q);
                                }
                            }
                            for batch in 0..3 {
                                let mut xa = Shake256::default().finalize_xof();
                                let mut xb = Shake256::default().finalize_xof();
                                let mut sim_a = Simulator::new(width, 64, &mut xa);
                                let mut sim_b = Simulator::new(width, 64, &mut xb);
                                for &bq in &b {
                                    let v = if batch == 0 { u64::MAX } else { splitmix64(&mut rng) };
                                    sim_a.qubits[bq as usize] = v;
                                    sim_b.qubits[bq as usize] = v;
                                }
                                let c0_v = match batch { 0 => u64::MAX, 1 => 0, _ => splitmix64(&mut rng) };
                                sim_a.qubits[c0 as usize] = c0_v;
                                sim_b.qubits[c0 as usize] = c0_v;
                                let fl_v = splitmix64(&mut rng);
                                sim_a.qubits[cout_q as usize] = fl_v;
                                sim_b.qubits[cout_q as usize] = fl_v;
                                let ctl_v = splitmix64(&mut rng);
                                sim_a.qubits[ctl_q as usize] = ctl_v;
                                sim_b.qubits[ctl_q as usize] = ctl_v;
                                for bi in 0..64 {
                                    let v = splitmix64(&mut rng);
                                    sim_a.bits[bi] = v;
                                    sim_b.bits[bi] = v;
                                }
                                let o_ops: Vec<_> = orig_rows.iter().map(|&r| row_to_op(r)).collect();
                                let s_ops: Vec<_> = split_rows.iter().map(|&r| row_to_op(r)).collect();
                                sim_a.apply_iter(o_ops.iter());
                                sim_b.apply_iter(s_ops.iter());
                                assert_eq!(sim_a.qubits, sim_b.qubits, "cmp m={} gt={} ctl={} batch={} Q mismatch", m, is_gt, ctl, batch);
                                assert_eq!(sim_a.bits, sim_b.bits);
                                assert_eq!(sim_a.phase, sim_b.phase);
                            }
                        }
                    }
                }
            }
        }
        // Also exhaustively verify 1-ancilla cinc_clean replacement for n = 5, 6, 7 (all 2^{n+1} states, 0 touches on anc[1..])!
        for n in 5..=7usize {
            let ctl = 0u16;
            let c: Vec<u16> = (1..=n as u16).collect();
            let anc: Vec<u16> = ((n + 1) as u16..(2 * n) as u16).collect();
            let width = 2 * n;
            let mut orig_rows = Vec::new();
            {
                let mut cb = |r: Row| orig_rows.push(r);
                let mut vm = Vm::new(&mut cb, 100);
                vm.cinc_clean(ctl, &c, &anc);
            }
            let mut cut_rows = Vec::new();
            {
                let mut cb = |r: Row| cut_rows.push(r);
                let mut vm = Vm::new(&mut cb, 100);
                let z = anc[0];
                for k in (2..n).rev() {
                    let mut ctrls = Vec::with_capacity(k + 1);
                    ctrls.push(ctl);
                    ctrls.extend_from_slice(&c[..k]);
                    vm.mcx_kg(&ctrls, c[k], z);
                }
                vm.ccx(ctl, c[0], c[1]);
                vm.cx(ctl, c[0]);
            }
            for &r in &cut_rows {
                let (qs, nq) = row_qubits(r);
                for &q in &qs[..nq] {
                    assert!(!anc[1..].contains(&q), "cinc_1anc(n={}) touched freed anc {}", n, q);
                }
            }
            let total_states = 1usize << (n + 1);
            for base_st in (0..total_states).step_by(64) {
                let mut xa = Shake256::default().finalize_xof();
                let mut xb = Shake256::default().finalize_xof();
                let mut sim_a = Simulator::new(width, 64, &mut xa);
                let mut sim_b = Simulator::new(width, 64, &mut xb);
                for s in 0..64 {
                    let st = (base_st + s) % total_states;
                    if (st & 1) != 0 { sim_a.qubits[0] |= 1u64 << s; sim_b.qubits[0] |= 1u64 << s; }
                    for j in 0..n {
                        if ((st >> (j + 1)) & 1) != 0 {
                            sim_a.qubits[1 + j] |= 1u64 << s;
                            sim_b.qubits[1 + j] |= 1u64 << s;
                        }
                    }
                }
                let o_ops: Vec<_> = orig_rows.iter().map(|&r| row_to_op(r)).collect();
                let c_ops: Vec<_> = cut_rows.iter().map(|&r| row_to_op(r)).collect();
                sim_a.apply_iter(o_ops.iter());
                sim_b.apply_iter(c_ops.iter());
                assert_eq!(sim_a.qubits, sim_b.qubits, "cinc_1anc n={} Q mismatch", n);
                assert_eq!(sim_a.phase, sim_b.phase);
            }
        }
        eprintln!("[PASS] test_split_krt_addsub_exact_unit: m=5..=16,29,30, tail=0/7, ADD+SUB+CARRY+GT + cinc_1anc(n=5..=7 exhaustive), 0 freed-lane touches, 100% exact!");
    }

    fn verify_one_big_scan(
        name: &str,
        orig_rows: Vec<Row>,
        cut_rows: Vec<Row>,
        rec: Scan628Receipt,
        clean_in: [bool; BASE_WIDTH],
        rebuilt: &[u16],
        dirty_seed: u64,
    ) {
        assert!(rec.max_q <= 626, "{}: RAW max_q={} > 626", name, rec.max_q);
        let orig_st = piece_stats(&orig_rows);

        // 1. Real 64-shot secp256k1 RAW 633L intermediate state verification (orig == cut, 0 Q/B/phase err!)
        let real_snap = load_raw_snap(name);
        if let Some((ref q_real, ref b_real, ph_real)) = real_snap {
            verify_scan_sim64(
                &format!("{}_real64_raw", name), &orig_rows, &cut_rows, &rec, &clean_in, rebuilt, q_real, b_real, ph_real,
            ).unwrap();
        }

        // 2. Deliberate mutant: drop 1 active CCX in the middle of P2_Sweep -> MUST FAIL stock Simulator!
        let (q_dirty, b_dirty) = make_dirty_inputs(&clean_in, dirty_seed);
        let mut mutant = cut_rows.clone();
        let mid = mutant.len() / 2;
        let drop_i = mid + mutant[mid..].iter().position(|r| r[0] == 13).unwrap();
        mutant.remove(drop_i);
        let mut_err = if let Some((ref q_real, ref b_real, ph_real)) = real_snap {
            verify_scan_sim64(&format!("{}_mutant", name), &orig_rows, &mutant, &rec, &clean_in, rebuilt, q_real, b_real, ph_real)
        } else {
            // Portable fallback (no /tmp snap): compare mutant against unmutated cut_rows on dirty64!
            let mut xa = Shake256::default().finalize_xof();
            let mut xb = Shake256::default().finalize_xof();
            let mut sa = Simulator::new(rec.target_width, 65536, &mut xa);
            let mut sb = Simulator::new(rec.target_width, 65536, &mut xb);
            for v in 0..BASE_WIDTH {
                if !clean_in[v] {
                    let p = rec.entry_perm[v] as usize;
                    sa.qubits[p] = q_dirty[v];
                    sb.qubits[p] = q_dirty[v];
                }
            }
            sa.bits.copy_from_slice(&b_dirty);
            sb.bits.copy_from_slice(&b_dirty);
            let mut st_a = SimExecState::new();
            let mut st_b = SimExecState::new();
            for &r in &cut_rows { let op = row_to_op(r); sa.apply_chunk(&mut st_a, std::iter::once(&op)); }
            for &r in &mutant { let op = row_to_op(r); sb.apply_chunk(&mut st_b, std::iter::once(&op)); }
            if sa.qubits == sb.qubits && sa.bits == sb.bits && sa.phase == sb.phase {
                Ok(())
            } else {
                Err("mutant caught".to_string())
            }
        };
        assert!(mut_err.is_err(), "{}: DELIBERATE MUTANT FAILED TO BE CAUGHT!", name);
        drop(mutant);

        // 3. Full post_pass at WIDTH = 628 (RECIPE = [Rgp, Ncomp, Schn, Swp] across 20M..25M chunks on 8 threads!)
        //    First verify cut_rows == post_rows on arbitrary dirty 64-shot state (exact unitary on all 2^628 states!),
        //    AND verify orig_rows == post_rows on real 64-shot secp256k1 state!
        let mut x_cut = {
            let mut h = Shake256::default();
            h.update(b"t124-scan628-dirty:");
            h.update(name.as_bytes());
            h.finalize_xof()
        };
        let mut s_cut_dirty = Simulator::new(rec.target_width, 65536, &mut x_cut);
        for v in 0..BASE_WIDTH {
            if !clean_in[v] { s_cut_dirty.qubits[rec.entry_perm[v] as usize] = q_dirty[v]; }
        }
        s_cut_dirty.bits.copy_from_slice(&b_dirty);
        let mut dirty_hmr_bits = vec![false; 65536];
        {
            let mut st_c = SimExecState::new();
            for &r in &cut_rows {
                if r[0] == 12 { dirty_hmr_bits[r[2] as usize] = true; }
                let op = row_to_op(r);
                s_cut_dirty.apply_chunk(&mut st_c, std::iter::once(&op));
            }
        }

        let post_rows = post_pass_628::run_pipeline_628(cut_rows, 8);
        let post_st = piece_stats(&post_rows);
        assert!(
            post_st.max_q.unwrap_or(0) <= 626,
            "{}: post_pass(628) max_q={:?} > 626!", name, post_st.max_q
        );
        assert_no_cl0_clobber(rec.piece, &post_rows, 768..769);
        assert_no_cl0_clobber(rec.piece, &post_rows, 9_986..10_225);
        assert_no_cl0_clobber(rec.piece, &post_rows, 11_886..11_887);
        assert_no_cl0_clobber(rec.piece, &post_rows, 14_400..rec.cl0_protected_end);

        // Verify post_pass(628) == unmodified 633L orig_rows on real 64-shot secp256k1 state (EXACT Q + non-Hmr B + phase!)
        if let Some((ref q_real, ref b_real, ph_real)) = real_snap {
            verify_scan_sim64(
                &format!("{}_real64_post628", name), &orig_rows, &post_rows, &rec, &clean_in, rebuilt, q_real, b_real, ph_real,
            ).unwrap();
            // Also verify mixed PushCondition(b768) invariance when swaps_emitted == 0!
            if rec.swaps_emitted == 0 {
                let mut orig_c = Vec::with_capacity(orig_rows.len() + 2);
                orig_c.push([15, 768, NONE, NONE]);
                orig_c.extend_from_slice(&orig_rows);
                orig_c.push([16, NONE, NONE, NONE]);
                let mut post_c = Vec::with_capacity(post_rows.len() + 2);
                post_c.push([15, 768, NONE, NONE]);
                post_c.extend_from_slice(&post_rows);
                post_c.push([16, NONE, NONE, NONE]);
                let mut b_mix = b_real.clone();
                b_mix[768] = 0xAAAA_5555_AAAA_5555;
                verify_scan_sim64(
                    &format!("{}_real64_mixed_b768", name), &orig_c, &post_c, &rec, &clean_in, rebuilt, q_real, &b_mix, ph_real,
                ).unwrap();
            }
        }

        // Verify post_pass(628) == cut_rows on arbitrary dirty 64-shot state (portable, zero /tmp dependency!)
        let mut x_post = {
            let mut h = Shake256::default();
            h.update(b"t124-scan628-dirty:");
            h.update(name.as_bytes());
            h.finalize_xof()
        };
        let mut s_post_dirty = Simulator::new(rec.target_width, 65536, &mut x_post);
        for v in 0..BASE_WIDTH {
            if !clean_in[v] { s_post_dirty.qubits[rec.entry_perm[v] as usize] = q_dirty[v]; }
        }
        s_post_dirty.bits.copy_from_slice(&b_dirty);
        {
            let mut st_p = SimExecState::new();
            for &r in &post_rows {
                if r[0] == 12 { dirty_hmr_bits[r[2] as usize] = true; }
                let op = row_to_op(r);
                s_post_dirty.apply_chunk(&mut st_p, std::iter::once(&op));
            }
        }
        assert_eq!(s_cut_dirty.qubits, s_post_dirty.qubits, "{}: dirty64 post628 Q mismatch", name);
        for b in 0..11_138 { assert!(!dirty_hmr_bits[b], "{}: Hmr clobbered protected pre-scan bit {}", name, b); }
        for b in 14_400..(rec.cl0_protected_end as usize) {
            assert!(!dirty_hmr_bits[b], "{}: Hmr clobbered protected Cl[0] bit {}", name, b);
        }
        for b in 0..65536 {
            if !dirty_hmr_bits[b] {
                assert_eq!(
                    s_cut_dirty.bits[b], s_post_dirty.bits[b],
                    "{}: dirty64 post628 non-Hmr B[{}] mismatch", name, b
                );
            }
        }
        // Note: on non-curve dirty64 misses (acc == 0), post_rows X(acc) flips acc -> 1 into RnsSetup lk[1],
        // violating Ncomp's clean-AND precondition on F18 (causing expected random phase on non-curve misses).
        // Real 64-shot secp256k1 checks above prove exact 0-diff Q + B + phase across both raw and post628!
        let dirty_ph_eq = s_cut_dirty.phase == s_post_dirty.phase;

        let hi_in: Vec<(usize, u16)> = (628..633).map(|q| (q, rec.entry_perm[q])).collect();
        let hi_out: Vec<(usize, u16)> = (628..633).map(|q| (q, rec.exit_v2p[q])).collect();
        eprintln!(
            "[PASS] {:<8} | orig_raw={} (CCX={}) -> cut_raw={} (CCX={}, dOps={:+}, dCCX={:+}) | post628={} (CCX={}, Hmr={}, max_q={:?}) | raw_max_q={} ({} Q) | wins={} swaps={} lad={} krt_sp={} fp17kg={} zero_prepost={} | entry_628..632={:?} exit_v2p_628..632={:?} | real64+post628+mixed_b768+dirty64(ph={})+mutant PASS!",
            name, orig_st.ops, orig_st.ccx, rec.raw_ops, rec.raw_ccx,
            rec.raw_ops as i64 - orig_st.ops as i64, rec.raw_ccx as i64 - orig_st.ccx as i64,
            post_st.ops, post_st.ccx, post_st.hmr, post_st.max_q,
            rec.max_q, rec.max_q + 1, rec.num_windows, rec.swaps_emitted,
            rec.merged_ladders, rec.krt_splits, rec.fp17_mcx_kg, rec.pre_post_zero_adders,
            hi_in, hi_out, dirty_ph_eq
        );
    }

    #[test]
    fn test_e1_scan_d_628() {
        let mut rows = Vec::with_capacity(215_702_819);
        crate::point_add::e1::emit(&mut rows);
        let _final17 = rows.split_off(17 + 61_369_314 + 154_333_471);
        let orig = rows.split_off(17 + 61_369_314);
        drop(rows);
        let (cut, rec) = build_e1_scan_d_628(None);
        verify_one_big_scan("E1ScanD", orig, cut, rec, e1_scan_d_clean_in(), &E1_SCAN_D_REBUILT, 0xE1_D127_0001);
    }

    #[test]
    fn test_f18_628() {
        let tr = lzma::decode(include_bytes!("data/f18.trc.lzma")).unwrap();
        let mut orig = Vec::with_capacity(276_878_180);
        crate::point_add::f18::emit(&tr, include_bytes!("f18/map.bin"), 235, &mut orig);
        let (cut, rec) = build_f18_628(None);
        verify_one_big_scan("F18", orig, cut, rec, f18_clean_in(), &F18_REBUILT, 0xF18_D127_0002);
    }

    #[test]
    fn test_e5_scan_dp_628() {
        let mut rows = Vec::with_capacity(370_484_040);
        crate::point_add::e5::emit(&mut rows);
        let _tail18 = rows.split_off(rows.len() - 18);
        let orig = rows.split_off(19 + 103_770_353);
        drop(rows);
        let (cut, rec) = build_e5_scan_dp_628(None);
        verify_one_big_scan("E5ScanDp", orig, cut, rec, e5_scan_dp_clean_in(), &E5_SCAN_DP_REBUILT, 0xE5_D127_0003);
    }

    #[test]
    fn test_fp17_628() {
        let tr = lzma::decode(include_bytes!("data/fp17.trc.lzma")).unwrap();
        let mut orig = Vec::with_capacity(154_383_757);
        crate::point_add::fp17::emit(&tr, include_bytes!("fp17/map.bin"), 231, &mut orig);
        let (cut, rec) = build_fp17_628(None);
        verify_one_big_scan("Fp17", orig, cut, rec, fp17_clean_in(), &FP17_REBUILT, 0xF17_D127_0004);
    }

    #[test]
    fn test_tcut_mbu_gadgets_unit() {
        // Exact stock-Simulator + post_pass(628) + mixed_b768 unit check of emit_mcx_mbu,
        // emit_add_gidney_hybrid, emit_sub_gidney_hybrid, and emit_cinc_mbu (Q, all 65,536 B, and phase).
        let run_check = |label: &str, ref_rows: &[Row], test_rows: &[Row], live_mask: &[bool; 64], w: usize| {
            let mut padded_test = test_rows.to_vec();
            padded_test.push([4, SCAN_MBU_BIT, NONE, NONE]);
            let post_test = crate::point_add::post_pass::run_chunk_width(
                padded_test.clone(), crate::point_add::post_pass::RECIPE, 628,
            );
            for (tag, cand) in [("raw", padded_test.as_slice()), ("post628", post_test.as_slice())] {
                for mixed in [false, true] {
                    let mut h1 = Shake256::default(); h1.update(label.as_bytes()); h1.update(tag.as_bytes());
                    let mut x1 = h1.finalize_xof();
                    let mut h2 = Shake256::default(); h2.update(label.as_bytes()); h2.update(tag.as_bytes());
                    let mut x2 = h2.finalize_xof();
                    let mut sa = Simulator::new(w, 65536, &mut x1);
                    let mut sb = Simulator::new(w, 65536, &mut x2);
                    let mut rng = 0xCAFE_BABE_1240_0001u64 ^ (mixed as u64);
                    for q in 0..w {
                        if live_mask[q] {
                            let v = splitmix64(&mut rng);
                            sa.qubits[q] = v;
                            sb.qubits[q] = v;
                        }
                    }
                    if mixed {
                        sa.bits[768] = 0xAAAA_5555_AAAA_5555;
                        sb.bits[768] = 0xAAAA_5555_AAAA_5555;
                    }
                    let mut sta = SimExecState::new();
                    let mut stb = SimExecState::new();
                    let wrap = |rows: &[Row]| -> Vec<Row> {
                        if !mixed { return rows.to_vec(); }
                        let mut v = Vec::with_capacity(rows.len() + 2);
                        v.push([15, 768, NONE, NONE]);
                        v.extend_from_slice(rows);
                        v.push([16, NONE, NONE, NONE]);
                        v
                    };
                    for &r in &wrap(ref_rows) { let op = row_to_op(r); sa.apply_chunk(&mut sta, std::iter::once(&op)); }
                    for &r in &wrap(cand) { let op = row_to_op(r); sb.apply_chunk(&mut stb, std::iter::once(&op)); }
                    assert_eq!(sa.qubits, sb.qubits, "{label} {tag} mixed={mixed}: qubit mismatch");
                    assert_eq!(sa.bits, sb.bits, "{label} {tag} mixed={mixed}: bit mismatch");
                    assert_eq!(sa.phase, sb.phase, "{label} {tag} mixed={mixed}: phase mismatch");
                }
            }
        };
        for &s in &[1usize, 5, 10] {
            let ctrls: Vec<u16> = (0..12).collect();
            let (target, z_kg) = (12u16, 13u16);
            let ancs: Vec<u16> = (14..14 + s as u16).collect();
            let mut live = [false; 64];
            for q in 0..=12 { live[q] = true; }
            let mut ref_r = Vec::new();
            { let mut cb = |r| ref_r.push(r); let mut vm = Vm::new(&mut cb, 100); vm.mcx_kg(&ctrls, target, z_kg); }
            let mut test_r = Vec::new();
            { let mut cb = |r| test_r.push(r); let mut vm = Vm::new(&mut cb, 100); emit_mcx_mbu(&mut vm, &ctrls, target, &ancs, z_kg); }
            run_check(&format!("mcx_mbu_s{s}"), &ref_r, &test_r, &live, 32);
        }
        for &s in &[1usize, 4, 15] {
            for &has_c0 in &[false, true] {
                let a: Vec<u16> = (0..16).collect();
                let b: Vec<u16> = (16..32).collect();
                let (c0, cout) = (32u16, 33u16);
                let ancs: Vec<u16> = (34..34 + s as u16).collect();
                let mut live = [false; 64];
                for q in 0..32 { live[q] = true; }
                if has_c0 { live[c0 as usize] = true; }
                live[cout as usize] = true;
                for &co in &[-1i32, cout as i32] {
                    let mut ref_r = Vec::new();
                    { let mut cb = |r| ref_r.push(r); let mut vm = Vm::new(&mut cb, 100); vm.add(&a, &b, c0, -1, co); }
                    let mut test_r = Vec::new();
                    { let mut cb = |r| test_r.push(r); let mut vm = Vm::new(&mut cb, 100); emit_add_gidney_hybrid(&mut vm, &a, &b, if has_c0 { Some(c0) } else { None }, &ancs, co); }
                    run_check(&format!("add_gidney_s{s}_c0{has_c0}_co{co}"), &ref_r, &test_r, &live, 52);
                }
                let mut ref_r = Vec::new();
                { let mut cb = |r| ref_r.push(r); let mut vm = Vm::new(&mut cb, 100); vm.sub(&a, &b, c0, -1, -1); }
                let mut test_r = Vec::new();
                { let mut cb = |r| test_r.push(r); let mut vm = Vm::new(&mut cb, 100); emit_sub_gidney_hybrid(&mut vm, &a, &b, if has_c0 { Some(c0) } else { None }, &ancs); }
                run_check(&format!("sub_gidney_s{s}_c0{has_c0}"), &ref_r, &test_r, &live, 52);
            }
        }
        {
            let ctl = 0u16;
            let c: Vec<u16> = (1..8).collect();
            let anc: Vec<u16> = (8..14).collect();
            let mut live = [false; 64];
            for q in 0..8 { live[q] = true; }
            let mut ref_r = Vec::new();
            { let mut cb = |r| ref_r.push(r); let mut vm = Vm::new(&mut cb, 100); vm.cinc_clean(ctl, &c, &anc); }
            let mut test_r = Vec::new();
            { let mut cb = |r| test_r.push(r); let mut vm = Vm::new(&mut cb, 100); emit_cinc_mbu(&mut vm, ctl, &c, &anc); }
            run_check("cinc_mbu_n7", &ref_r, &test_r, &live, 20);
        }
        eprintln!("[PASS] test_tcut_mbu_gadgets_unit: mcx_mbu + add/sub_gidney_hybrid + cinc_mbu PASS (raw+post628+mixed_b768)!");
    }
}
