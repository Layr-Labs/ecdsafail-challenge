//! Residue arithmetic for the scans' loads: one program per small prime l computes a site's relation modulo l in k-lane
//! registers (linear forms of the data registers by table lookups, modular multiplies and squarings), see the scan trace.
//! Lane bookkeeping (free list, garbage lanes of lazily reduced forms) follows the generator exactly.
use super::vm::Vm;
use std::collections::{HashMap, VecDeque};
pub struct Rtk { pub ids: Vec<u32>, pub neg: bool }
pub struct Term { pub r: Vec<u16>, pub coef: u32, pub sig: bool }
#[derive(Clone, Copy, PartialEq)]
pub enum Cst { None, Num(u32), Rt }
pub struct Form { pub terms: Vec<Term>, pub k0: Cst, pub lazy: bool }
pub struct Prog { pub kind: usize, pub forms: Vec<Form>, pub c: Vec<Cst>, pub raw: Vec<u16>, pub sig: bool }
pub struct Rns { pub k: usize, pub c0: u16, pub f: u16, pub ext: u16, pub sigma: i32, pub scr: Vec<u16>, pub scrx: Vec<u16>, pub lk: Vec<u16>, pub m: usize,
    pub l: u32, pub free: Vec<u16>, pub gar: HashMap<u16, Vec<u16>>, pub rtq: VecDeque<Vec<Rtk>> }
type R = Vec<u16>;
/// lane T (635) switch: the literal adders / comparators uncompute their clean work lanes by measurement (see `Vm::ccx_u`)
pub const LIT_MZ: bool = true;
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
    /// [t, ext] < 2 l: subtract l if >= l; leaves f = [subtracted]
    fn reduce(&self, vm: &mut Vm, t: &[u16]) { self.normalize(vm,&self.te(t),&self.scr,false,matches!(self.l,193|257|281|353|401|449|257|281|353|401|449|521|577|593|641|673|769|773)); }
    fn add_reg(&self, vm: &mut Vm, t: &[u16], y: &[u16], ctl: i32) { vm.zero_add(y, t, self.c0, ctl, self.ext as i32); self.reduce(vm, t); vm.zero_gt(y, t, self.c0, self.f, ctl); }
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
    fn lookup(&self, vm: &mut Vm, addr: &[u16], table: &[u32]) { if table.len() <= 16 { emit_lookup_plan(vm, addr, &self.lk, &self.scr, table); } else { let mut anc = self.lk.clone(); self.sel(vm, &mut anc, table, -1, addr, 0); } }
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
        self.lookup(vm, addr, &tm); vm.zero_add(&self.scr, &te, self.c0, -1, -1); self.lookup(vm, addr, &tm);
        vm.cx(self.ext, self.f); self.add_literal(vm, &te, l, self.f as i32);
        let tc: Vec<u32> = table.iter().map(|&c| (1u32 << self.k) - c).collect();
        self.lookup(vm, addr, &tc); vm.zero_carry(sk, t, self.c0, self.f, -1); vm.cx(self.scr[self.k], self.f); self.lookup(vm, addr, &tc); }
    /// t <- -t mod l if sigma
    fn cond_neg(&self, vm: &mut Vm, t: &[u16]) {self.cond_neg_on(vm,t,self.sigma);}
    fn cond_neg_on(&self,vm:&mut Vm,t:&[u16],sg:i32){let te=self.te(t); let k = self.k; let s = sg as u16;
        for &q in &te { vm.cx(s, q); } self.add_literal(vm, &te, self.l + 1, sg);
        self.reduce(vm, t);
        for &q in t { vm.x(q); } vm.ccx(t[0], t[1], self.scr[0]); for i in 2..k { vm.ccx(self.scr[i - 2], t[i], self.scr[i - 1]); }
        vm.ccx(s, self.scr[k - 2], self.f);
        for i in (2..k).rev() { vm.ccx(self.scr[i - 2], t[i], self.scr[i - 1]); } vm.ccx(t[0], t[1], self.scr[0]); for &q in t { vm.x(q); } }
    fn dbl(&self, vm: &mut Vm, t: &[u16]) { vm.rot1_up(&self.te(t)); self.reduce(vm, t); vm.cx(t[0], self.f); }
    fn mul_to(&self, vm: &mut Vm, t: &[u16], x: &[u16], y: &[u16]) { for (j,&dst) in t.iter().enumerate(){vm.ccx(x[self.k-1],y[j],dst);}
        for i in (0..self.k-1).rev(){self.dbl(vm,t);self.add_reg(vm,t,y,x[i] as i32);} }
    fn sq_to(&self, vm: &mut Vm, t: &[u16], x: &[u16]) {
        if self.k>=5 && self.l%2==1 {
            for w in self.scr.iter().chain(&self.lk).chain(&self.scrx) {
                assert!(!t.contains(w) && !x.contains(w));
            }
            self.square_rom(vm,t,x,true);
            return;
        }
 let g = self.lk[0]; for i in (0..self.k).rev() { if i < self.k - 1 { self.dbl(vm, t); } vm.cx(x[i], g); self.add_reg(vm, t, x, g as i32); vm.cx(x[i], g); } }
    /// t += m x mod l (m a classical constant: k controlled constant adds)
    fn acc_aff(&mut self, vm: &mut Vm, t: &[u16], x: &[u16], m: Cst) { match m {
            Cst::Rt => { let ks = self.rtq.pop_front().expect("run-time residues"); assert!(ks.len() == self.k); for j in 0..self.k { self.add_rt(vm, t, &ks[j], x[j] as i32); } }
            Cst::Num(v) => { let mut c = v % self.l; for j in 0..self.k { self.add_c1(vm, t, c, x[j] as i32); c = (2 * c) % self.l; } }
            Cst::None => panic!("affine constant") } }
    /// z += x y mod l (y doubled in place and restored)
    fn mul_acc(&self, vm: &mut Vm, z: &[u16], x: &[u16], y: &[u16]) { let mut gd = Vec::new();
        for i in 0..self.k { self.add_reg(vm, z, y, x[i] as i32); if i < self.k - 1 { vm.cap_begin(); self.dbl(vm, y); let g = vm.cap_end(); vm.play(&g, false); gd.push(g); } }
        for g in gd.iter().rev() { vm.play(g, true); } }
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
                    let plan=cached_lookup(&table);
                    let (rows,ccx)=lutplan::cost(&plan);
                    let lp=rows+ccx;
                    // Baseline full-width Cuccaro add with no carry output is
                    // 6n records and 2n CCX. Count fresh initialization once.
                    let cost=if first && i==0 {lp} else {2*lp+8*acc.len()};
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
        #[cfg(lyc_record)]
        if needed<g_n {crate::bound(self.k,self.l,g_n,needed,max_sum,&g[needed..]);}
        let g_n=needed;
        acc.truncate(k+g_n);
        wide.truncate(k+g_n);
        for (i,(address,available,table)) in groups.iter().enumerate(){
            if i==0 {
                emit_lookup_plan(vm,address,available,&acc[..k],table);
            } else {
                let mut active=wide.clone();
                active.extend(&acc);active.push(self.c0);
                let pair=lookup_lightcone(address,available,&wide[..k],table,&active);
                vm.cap_begin();play_lookup_prefix(vm,&pair);let forward=vm.cap_end();
                vm.play(&forward,false);vm.zero_add(&wide,&acc,self.c0,-1,-1);vm.play(&forward,true);
            }
        }
        let neg = (2u32 << k) - l;
        for j in (0..g_n).rev() { let te = &acc[j..j + k + 1]; let top = acc[j + k];
            self.normalize(vm,te,&self.scr,true,matches!(self.l,193|197|241|257|263|269|277|281|293|313|337|353|389|401|409|433|449|457|241|257|263|269|277|281|293|313|337|353|389|401|409|433|449|457|521|523|541|547|569|577|593|601|613|617|641|643|673|769|773|809|929)); }
        if any_sig { self.cond_neg(vm, &t); }
        self.k0(vm, &t, form.k0); t }

}

#[path="lutplan.rs"] mod lutplan;
use std::rc::Rc;
use std::cell::RefCell;
thread_local! { static CACHE:RefCell<HashMap<Vec<u32>,Rc<lutplan::Plan>>>=RefCell::new(HashMap::new()); }
fn cached_lookup(table:&[u32])->Rc<lutplan::Plan>{
    CACHE.with(|cache| {
        let mut cache=cache.borrow_mut();
        if let Some(p)=cache.get(table){return Rc::clone(p);}
        let initial=lutplan::plan(table);
        let shapes=linear_outputs::shapes(table.len().ilog2() as u8);
        let chosen=linear_outputs::choose(table,&shapes,1,initial,12);
        linear_outputs::verify(&chosen,table);
        let p=Rc::new(chosen); cache.insert(table.to_vec(),Rc::clone(&p));p
    })
}
fn emit_lookup_plan(vm:&mut Vm,addr:&[u16],scratch:&[u16],targets:&[u16],table:&[u32]) {
    let p=cached_lookup(table);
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
    // Decode each upper address once. The seven nonzero two-variable
    // polynomials without constant term depend only on the two low bits.

}

impl Rns {
    // The loaded residue lives in scr[0..k] across the reduction. All
    // temporary carries must be disjoint from it and from the other live data.
    fn spare_for_literal(&self,t:&[u16],address:&[u16],use_scr_top:bool)->Vec<u16>{
        let mut spare=vec![];
        let top=if use_scr_top{Some(self.scr[self.k])}else{None};
        for w in self.lk.iter().chain(&self.scrx).copied().chain(top).chain(self.free.iter().copied()) {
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
        vm.zero_add(a,t,self.c0,-1,self.ext as i32);
        self.normalize(vm,&te,spare,false,matches!(self.l,193|257|281|353|401|449|257|281|353|401|449|521|577|593|641|673|769|773));
        vm.zero_gt(a,t,self.c0,self.f,-1);
    }

pub fn test_loaded(&self,vm:&mut Vm,t:&[u16],y:&[u16],new:bool){
    if new {
        assert_eq!(y,&self.scr[..self.k]);let spare=self.spare_for_literal(t,&[],false);
        assert!(spare.len()>=self.k);self.add_loaded(vm,t,&spare);
    } else { self.add_reg(vm,t,y,-1); }
}
}

#[path="linear_outputs.rs"] mod linear_outputs;

include!("scan_rns_common.rs");
