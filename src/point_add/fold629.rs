//! Exact lane-folding pre-pass (`fold_a`) for `F_Ap`, `Dp_Ap`, and `Fp_Ap`.
#![allow(dead_code, unused)]
use std::collections::HashMap;
use super::Row;
const NQ: usize = 1024;
const NL: usize = 630;
const NONE: usize = 65535;
const N16: u16 = 65535;
const ONE: u64 = 0x9e37_79b9_7f4a_7c15;

fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}
fn nz(h: u64) -> u64 { if h == 0 || h == ONE { 0x1234_5678_9abc_def1 } else { h } }
fn and(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 { return 0; }
    if a == ONE { return b; }
    if b == ONE { return a; }
    if a == b { return a; }
    let (x, y) = if a < b { (a, b) } else { (b, a) };
    nz(mix(mix(x ^ 0x5851f42d4c957f2d) ^ y.rotate_left(17)))
}

struct T {
    st: Vec<Vec<(u64, u64)>>,
    stack: Vec<u64>,
    touched: HashMap<u64, Vec<usize>>,
    nextid: u64,
    ctr: u64,
    bits: Vec<u64>,
}
impl T {
    fn new_entry(l_zero: usize) -> T {
        let mut t = T {
            st: Vec::with_capacity(NQ),
            stack: vec![0, 0],
            touched: Default::default(),
            nextid: 1,
            ctr: 0,
            bits: vec![0; 65536],
        };
        for l in 0..NQ {
            if l == l_zero {
                t.st.push(vec![(0, 0)]);
            } else {
                let f = t.fresh();
                t.st.push(vec![(0, f)]);
            }
        }
        t
    }
    fn fresh(&mut self) -> u64 { self.ctr += 1; nz(mix(self.ctr ^ 0xd1b5_4a32_d192_ed03)) }
    fn val(&self, l: usize) -> u64 { self.st[l].last().unwrap().1 }
    fn set(&mut self, l: usize, h: u64) {
        let cur = *self.stack.last().unwrap();
        let e = self.st[l].last_mut().unwrap();
        if e.0 == cur { e.1 = h; } else { self.st[l].push((cur, h)); self.touched.entry(cur).or_default().push(l); }
        let n = self.st[l].len();
        if n >= 2 && self.st[l][n - 1].0 == cur && self.st[l][n - 2].1 == h { self.st[l].pop(); }
    }
    fn bit(&mut self, b: usize) -> u64 {
        if b == NONE { return ONE; }
        if self.bits[b] == 0 { self.bits[b] = self.fresh(); }
        self.bits[b]
    }
    fn wbit(&mut self, b: usize) { if b != NONE && b < self.bits.len() { self.bits[b] = self.fresh(); } }
    fn step(&mut self, r: &Row) {
        let (k, x, y, z) = (r[0] as usize, r[1] as usize, r[2] as usize, r[3] as usize);
        match k {
            1 | 18 | 0 | 17 | 7 | 9 | 14 => {}
            2 => { if y < NQ { let f = self.fresh(); self.st[y] = vec![(0, f)]; } }
            3 | 4 | 5 => self.wbit(x),
            6 => { let c = self.bit(y); let h = self.val(x) ^ c; self.set(x, h); }
            8 => { let c = if z == NONE { self.val(x) } else { let b = self.bit(z); and(b, self.val(x)) }; let h = self.val(y) ^ c; self.set(y, h); }
            10 => { let a = self.val(x); let b = self.val(y); self.set(x, b); self.set(y, a); }
            11 => { self.set(x, 0); }
            12 => { self.set(x, 0); self.wbit(y); }
            13 => { let h = self.val(z) ^ and(self.val(x), self.val(y)); self.set(z, h); }
            15 => {
                let p = *self.stack.last().unwrap();
                if x == 768 { self.stack.push(p); } else { let id = self.nextid; self.nextid += 1; self.stack.push(id); }
            }
            16 => {
                let s = self.stack.pop().unwrap();
                let p = *self.stack.last().unwrap();
                if s == p { return; }
                let mut ls = self.touched.remove(&s).unwrap_or_default();
                ls.sort_unstable(); ls.dedup();
                for l in ls {
                    let n = self.st[l].len();
                    if n == 0 || self.st[l][n - 1].0 != s { continue; }
                    let (_, hin) = self.st[l].pop().unwrap();
                    let hout = self.st[l].last().unwrap().1;
                    let m = if hin == hout { hin } else { nz(mix(mix(s ^ 0x6a09_e667_f3bc_c909) ^ hin.rotate_left(7) ^ hout.rotate_left(29))) };
                    let e = self.st[l].last_mut().unwrap();
                    if e.0 == p { e.1 = m; } else if m != hout { self.st[l].push((p, m)); self.touched.entry(p).or_default().push(l); }
                }
            }
            _ => panic!("unexpected row kind {k}"),
        }
    }
    fn const_val(&self, l: usize) -> Option<u8> {
        let s = &self.st[l];
        if s.iter().all(|e| e.1 == 0) { Some(0) }
        else if s.iter().all(|e| e.1 == ONE) { Some(1) }
        else { None }
    }
}

fn names_l(r: &Row, l: u16) -> bool {
    match r[0] {
        13 | 14 => r[1] == l || r[2] == l || r[3] == l,
        8 | 9 | 10 => r[1] == l || r[2] == l,
        6 | 7 | 11 | 12 => r[1] == l,
        2 => r[2] == l,
        _ => false,
    }
}

pub fn fold_rows(inp: &[Row], l: u16) -> Vec<Row> {
    let lu = l as usize;
    let other_q = if l == 0 { 1 } else { 0 };
    let mut out = Vec::with_capacity(inp.len());
    let mut t = T::new_entry(lu);
    let mut gs: Vec<u16> = vec![768];
    let mut virt: Option<u8> = None;
    let mut nfold = 0usize;
    let mut nvdrop = 0usize;
    let mut nmat = 0usize;
    let mut nrevirt = 0usize;
    let mut nccx_orig = 0usize;
    let mut nccx_out = 0usize;

    let uncond = |gs: &[u16]| gs.iter().all(|&b| b == 768);
    let emit = |out: &mut Vec<Row>, t: &mut T, gs: &mut Vec<u16>, nccx_out: &mut usize, r: Row| {
        if r[0] == 13 { *nccx_out += 1; }
        out.push(r);
        t.step(&r);
        if r[0] == 15 { gs.push(r[1]); }
        else if r[0] == 16 { gs.pop(); }
    };
    let mut matz = |out: &mut Vec<Row>, t: &mut T, gs: &mut Vec<u16>, virt: &mut Option<u8>, nccx_out: &mut usize| {
        if let Some(v) = *virt {
            if v == 1 {
                if !uncond(gs) {
                    let saved = gs.clone();
                    for _ in 0..saved.len() { emit(out, t, gs, nccx_out, [16, N16, N16, N16]); }
                    emit(out, t, gs, nccx_out, [6, l, N16, N16]);
                    for &b in &saved { emit(out, t, gs, nccx_out, [15, b, N16, N16]); }
                } else {
                    emit(out, t, gs, nccx_out, [6, l, N16, N16]);
                }
            }
            *virt = None;
            nmat += 1;
        }
    };

    for &r in inp {
        if r[0] == 13 { nccx_orig += 1; }
        let [k, x, y, z] = r;
        let touched_l = names_l(&r, l);
        if touched_l && virt.is_some() {
            let v = virt.unwrap();
            match k {
                8 => {
                    if x == l {
                        assert_ne!(y, l);
                        if v == 0 { nvdrop += 1; continue; }
                        emit(&mut out, &mut t, &mut gs, &mut nccx_out, [6, y, z, N16]);
                        nfold += 1;
                        continue;
                    }
                    matz(&mut out, &mut t, &mut gs, &mut virt, &mut nccx_out);
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, r);
                }
                13 => {
                    if x == l || y == l {
                        let o = if x == l { y } else { x };
                        assert_ne!(z, l);
                        if v == 0 { nvdrop += 1; continue; }
                        emit(&mut out, &mut t, &mut gs, &mut nccx_out, [8, o, z, N16]);
                        nfold += 1;
                        continue;
                    }
                    matz(&mut out, &mut t, &mut gs, &mut virt, &mut nccx_out);
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, r);
                }
                9 => {
                    assert!(x == l || y == l);
                    let o = if x == l { y } else { x };
                    if v == 0 { nvdrop += 1; continue; }
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, [7, o, z, N16]);
                    nfold += 1;
                    continue;
                }
                7 => {
                    if v == 0 { nvdrop += 1; continue; }
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, [7, other_q, y, N16]);
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, [6, other_q, N16, N16]);
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, [7, other_q, y, N16]);
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, [6, other_q, N16, N16]);
                    nfold += 1;
                    continue;
                }
                6 => {
                    if y == N16 && uncond(&gs) {
                        virt = Some(v ^ 1);
                        nfold += 1;
                        continue;
                    }
                    matz(&mut out, &mut t, &mut gs, &mut virt, &mut nccx_out);
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, r);
                }
                _ => {
                    matz(&mut out, &mut t, &mut gs, &mut virt, &mut nccx_out);
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, r);
                }
            }
        } else {
            emit(&mut out, &mut t, &mut gs, &mut nccx_out, r);
        }

        if virt.is_none() && touched_l && uncond(&gs) {
            if let Some(cv) = t.const_val(lu) {
                if cv == 1 {
                    emit(&mut out, &mut t, &mut gs, &mut nccx_out, [6, l, N16, N16]);
                    virt = Some(1);
                } else {
                    virt = Some(0);
                }
                nrevirt += 1;
            }
        }
    }
    matz(&mut out, &mut t, &mut gs, &mut virt, &mut nccx_out);
    eprintln!("[fold_a] L={l}: in={} out={} ccx {}->{} (saved {}) nfold={} nvdrop={} mat={} revirt={}",
        inp.len(), out.len(), nccx_orig, nccx_out, nccx_orig as i64 - nccx_out as i64, nfold, nvdrop, nmat, nrevirt);
    out
}

