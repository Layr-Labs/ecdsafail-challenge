//! Scan expander: one trace per scan (the generator's calls: gates, adders, captures and replays, run-time constant loads,
//! measurements, a few macros, one event per residue program, calls of the classical layer) -> the scan's records.
use super::borrow_rns::{Cst, Form, Prog, Rns, Rtk, Term};
use super::vm::{Block, Vm};
use super::Row;
use std::collections::{HashMap, VecDeque};
use super::scan::{classical, Classical, Rd, NCONST, NFORMS};
/// expand one scan trace; `out` receives the records in order; returns the next free measurement bit
/// `zl`: local lane id that is 0 at every hit-test MCX of this scan (the adders' own clean carry-in lane), or -1: then the borrowed-lane V-chain is used
pub fn run(trace: &[u8], bit0: u32, cls: &mut Classical, out: &mut dyn FnMut(Row), zl: i32) -> u32 {
    let mut rd = Rd { d: trace, p: 0, lists: Vec::new() }; let mut vm = Vm::new(out, bit0);
    let mut blocks: Vec<Option<Block>> = Vec::new(); let mut rns: Option<Rns> = None;
    loop { let op = rd.b();
        match op {
            0 => break,
            1 => { let t = rd.q(); vm.x(t); }
            2 => { let c = rd.q(); let t = rd.q(); vm.cx(c, t); }
            3 => { let a = rd.q(); let b = rd.q(); let t = rd.q(); vm.ccx(a, b, t); }
            4 | 5 => { let a = rd.lanes(); let b = rd.lanes(); let c0 = rd.q(); let ctrl = rd.lane(); let cout = rd.lane(); if c0==249 { if op==4 {vm.zero_add(&a,&b,c0,ctrl,cout);} else {vm.zero_sub(&a,&b,c0,ctrl,cout);} } else if op == 4 { vm.add(&a, &b, c0, ctrl, cout); } else { vm.sub(&a, &b, c0, ctrl, cout); } }
            6 | 7 => { let a = rd.lanes(); let b = rd.lanes(); let c0 = rd.q(); let flag = rd.q(); let ctrl = rd.lane(); if c0==249 { if op==6 {vm.zero_carry(&a,&b,c0,flag,ctrl);} else {vm.zero_gt(&a,&b,c0,flag,ctrl);} } else if op == 6 { vm.carry(&a, &b, c0, flag, ctrl); } else { vm.gt(&a, &b, c0, flag, ctrl); } }
            8 => vm.cap_begin(),
            9 => { let b = vm.cap_end(); blocks.push(Some(b)); }
            10 => { let back = rd.v(); let rev = rd.b() != 0; let id = blocks.len() - 1 - back; let b = blocks[id].take().expect("replay of a finished block"); vm.play(&b, rev); if !rev { blocks[id] = Some(b); } }
            11 => { let li = rd.list(); let ii = rd.list(); let ctl = rd.lane(); let lanes: Vec<u16> = rd.lists[li].iter().map(|&x| x as u16).collect(); vm.krt(&lanes, &rd.lists[ii], ctl); }
            12 => { let q = rd.q(); vm.hmr(q); }
            13 => { let m = rd.v(); let q = rd.q(); vm.zif(m, q); }
            14 => { let m = rd.v(); let a = rd.q(); let b = rd.q(); vm.czif(m, a, b); }
            15 => classical(&mut rd, cls, &mut vm),
            16 => { let r = rd.lanes(); vm.xs(&r); }
            17 => { let ctl = rd.q(); let r = rd.lanes(); vm.fan(ctl, &r); }
            18 => { let ctl = rd.q(); let c = rd.lanes(); let anc = rd.lanes(); vm.cinc_clean(ctl, &c, &anc); }
            19 | 23 => { let top = rd.lanes(); let acc = rd.q(); let d = rd.lanes(); let kg = zl >= 0 && top.len() >= 8;
                if op == 19 { if kg { vm.mcx_neg_kg(&top, acc, zl as u16); } else { vm.mcx_neg(&top, acc, &d); } } else if kg { vm.mcx_kg(&top, acc, zl as u16); } else { vm.mcx(&top, acc, &d); } }
            20 => { let k = rd.v(); let c0 = rd.q(); let f = rd.q(); let ext = rd.q(); let sigma = rd.lane(); let scr = rd.lanes(); let scrx = rd.lanes(); let lk = rd.lanes(); let m = rd.v();
                rns = Some(Rns { k, c0, f, ext, sigma, scr, scrx, lk, m, l: 0, free: Vec::new(), gar: HashMap::new(), rtq: VecDeque::new() }); }
            22 => { vm.next_bit = rd.v() as u32; }
            21 => { let kind = rd.v(); let l = rd.v() as u32; let h = rd.lanes(); let free = rd.lanes();
                let mut forms = Vec::new(); for _ in 0..NFORMS[kind] { let nt = rd.v(); let mut terms = Vec::new(); for _ in 0..nt { let r = rd.lanes(); let coef = rd.v() as u32; let sig = rd.b() != 0; terms.push(Term { r, coef, sig }); }
                    let k0 = match rd.b() { 0 => Cst::None, 1 => Cst::Num(rd.v() as u32), _ => Cst::Rt }; let lazy = rd.b() != 0; forms.push(Form { terms, k0, lazy }); }
                let c: Vec<Cst> = (0..NCONST[kind]).map(|_| match rd.b() { 0 => Cst::None, 1 => Cst::Num(rd.v() as u32), _ => Cst::Rt }).collect(); let raw = rd.lanes(); let sig = rd.b() != 0;
                let nq = rd.v(); let mut rtq = VecDeque::new(); for _ in 0..nq { let n = rd.v(); let mut e = Vec::new(); for _ in 0..n { let li = rd.list(); let neg = rd.b() != 0; e.push(Rtk { ids: rd.lists[li].clone(), neg }); } rtq.push_back(e); }
                let r = rns.as_mut().expect("residue program before its setup"); r.l = l; r.free = free; r.gar.clear(); r.rtq = rtq;
                r.prog(&mut vm, &h, &Prog { kind, forms, c, raw, sig }); }
            _ => panic!("scan trace: event {}", op),
        } }
    assert!(rd.p == trace.len() && !vm.capturing(), "scan trace end");
    vm.next_bit
}
