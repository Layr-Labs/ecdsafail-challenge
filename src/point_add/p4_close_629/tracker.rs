#![allow(dead_code, unused)]
use std::collections::HashMap;

pub type Row = [u16; 4];
pub const NQ: usize = 1024;
pub const NL: usize = 630;
pub const NONE: usize = 65535;
pub const NIL: u16 = 65535;
pub const ONE: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline]
pub fn mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

#[inline]
pub fn and(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 { return 0; }
    if a == ONE { return b; }
    if b == ONE { return a; }
    if a == b { return a; }
    let (x, y) = if a < b { (a, b) } else { (b, a) };
    let h = mix(mix(x ^ 0x5851f42d4c957f2d) ^ y.rotate_left(17));
    if h == 0 || h == ONE { 0x1234_5678_9abc_def1 } else { h }
}


#[inline(always)]
pub fn named_arr(r: &Row) -> ([usize; 3], usize) {
    let mut out = [NONE; 3];
    let mut n = 0usize;
    let mut push = |m: usize| {
        if m != NONE && m < NL {
            out[n] = m;
            n += 1;
        }
    };
    match r[0] as usize {
        13 | 14 => { push(r[1] as usize); push(r[2] as usize); push(r[3] as usize); }
        8 | 9 | 10 => { push(r[1] as usize); push(r[2] as usize); }
        6 | 7 | 11 | 12 => { push(r[1] as usize); }
        2 => { push(r[2] as usize); }
        _ => {}
    }
    (out, n)
}

pub fn named(r: &Row) -> Vec<usize> {
    let (k, x, y, z) = (r[0] as usize, r[1] as usize, r[2] as usize, r[3] as usize);
    let v = match k {
        13 | 14 => vec![x, y, z],
        8 | 9 | 10 => vec![x, y],
        6 | 7 | 11 | 12 => vec![x],
        2 => vec![y],
        _ => vec![],
    };
    v.into_iter().filter(|&m| m != NONE && m < NL).collect()
}

pub fn anym(z: &[u64; 10], nm: &[usize]) -> bool {
    let mut m = *z;
    for &l in nm { m[l / 64] &= !(1u64 << (l % 64)); }
    m.iter().any(|&w| w != 0)
}

#[derive(Clone)]
pub struct T {
    pub st: Vec<Vec<(u64, u64)>>,
    pub stack: Vec<u64>,
    pub touched: HashMap<u64, Vec<usize>>,
    pub nextid: u64,
    pub ctr: u64,
    pub bits: Vec<u64>,
    pub premise: bool,
    pub dup: bool,
    pub zr: [u64; 10],
    pub on: [u64; 10],
    pub dupm: [u64; 10],
    pub key: Vec<u64>,
    pub groups: HashMap<u64, Vec<u16>>,
    pub cbm: [u64; 10],
    pub bitcnt: HashMap<u64, u32>,
    pub vl: Vec<u64>,
    pub vlanes: HashMap<u64, Vec<u16>>,
    pub gstack: Vec<u16>,
    pub non768: u32,
}

impl T {
    pub fn new(premise: bool, dup: bool) -> T {
        let mut t = T {
            st: vec![vec![(0u64, 0u64)]; NQ],
            stack: vec![0],
            touched: Default::default(),
            nextid: 1,
            ctr: 0,
            bits: vec![0; 65536],
            premise,
            dup,
            zr: [0; 10],
            on: [0; 10],
            dupm: [0; 10],
            key: vec![0; NL],
            groups: Default::default(),
            cbm: [0; 10],
            bitcnt: Default::default(),
            vl: vec![0; NL],
            vlanes: Default::default(),
            gstack: Vec::new(),
            non768: 0,
        };
        for l in 0..NL { t.upd(l); }
        t
    }

    pub fn fresh(&mut self) -> u64 {
        self.ctr += 1;
        let h = mix(self.ctr ^ 0xd1b5_4a32_d192_ed03);
        if h == 0 || h == ONE { mix(h ^ 7) } else { h }
    }

    #[inline]
    pub fn val(&self, l: usize) -> u64 { self.st[l].last().unwrap().1 }

    pub fn sig(&self, l: usize, flip: u64) -> u64 {
        let mut h = 0x243f_6a88_85a3_08d3u64;
        for e in &self.st[l] {
            h = mix(h ^ e.0.wrapping_mul(0x9e37) ^ mix(e.1 ^ flip));
        }
        h
    }

    #[inline]
    pub fn setbit(m: &mut [u64; 10], l: usize, v: bool) {
        let (w, b) = (l / 64, 1u64 << (l % 64));
        if v { m[w] |= b } else { m[w] &= !b }
    }

    pub fn upd(&mut self, l: usize) {
        if l >= NL { return; }
        let (all0, all1, slen, stop) = {
            let s = &self.st[l];
            (s.iter().all(|e| e.1 == 0), s.iter().all(|e| e.1 == ONE), s.len(), s[0].1)
        };
        T::setbit(&mut self.zr, l, all0);
        T::setbit(&mut self.on, l, all1);
        if self.dup {
            let nv = if slen == 1 && !all0 && !all1 { stop } else { 0 };
            let ov = self.vl[l];
            if nv != ov {
                if ov != 0 {
                    let g = self.vlanes.get_mut(&ov).unwrap();
                    let i = g.iter().position(|&x| x as usize == l).unwrap();
                    g.swap_remove(i);
                    if g.is_empty() { self.vlanes.remove(&ov); }
                }
                if nv != 0 { self.vlanes.entry(nv).or_default().push(l as u16); }
                self.vl[l] = nv;
            }
            let held = nv != 0 && (self.bitcnt.contains_key(&nv) || self.bitcnt.contains_key(&(nv ^ ONE)));
            T::setbit(&mut self.cbm, l, held);
        }
        if !self.dup { return; }
        let nk = if all0 || all1 {
            0
        } else {
            let a = self.sig(l, 0);
            let b = self.sig(l, ONE);
            let k = a.min(b);
            if k == 0 { 1 } else { k }
        };
        let ok = self.key[l];
        if nk == ok { return; }
        if ok != 0 {
            let g = self.groups.get_mut(&ok).unwrap();
            let i = g.iter().position(|&x| x as usize == l).unwrap();
            g.swap_remove(i);
            if g.len() == 1 {
                let o = g[0] as usize;
                T::setbit(&mut self.dupm, o, false);
            }
            if g.is_empty() { self.groups.remove(&ok); }
        }
        T::setbit(&mut self.dupm, l, false);
        self.key[l] = nk;
        if nk != 0 {
            let g = self.groups.entry(nk).or_default();
            g.push(l as u16);
            if g.len() >= 2 {
                let mem: Vec<u16> = g.clone();
                for m in mem { T::setbit(&mut self.dupm, m as usize, true); }
            }
        }
    }

    pub fn set(&mut self, l: usize, h: u64) {
        let cur = *self.stack.last().unwrap();
        let e = self.st[l].last_mut().unwrap();
        if e.0 == cur {
            e.1 = h;
        } else {
            self.st[l].push((cur, h));
            self.touched.entry(cur).or_default().push(l);
        }
        let n = self.st[l].len();
        if n >= 2 && self.st[l][n - 1].0 == cur && self.st[l][n - 2].1 == h {
            self.st[l].pop();
        }
        self.upd(l);
    }

    pub fn bit(&mut self, b: usize) -> u64 {
        if b == NONE { return ONE; }
        if self.bits[b] == 0 {
            let f = self.fresh();
            self.bits[b] = f;
            if self.dup { *self.bitcnt.entry(f).or_default() += 1; }
        }
        self.bits[b]
    }

    pub fn wbit(&mut self, b: usize) {
        if b != NONE && b < self.bits.len() {
            let o = self.bits[b];
            let f = self.fresh();
            self.bits[b] = f;
            if self.dup {
                *self.bitcnt.entry(f).or_default() += 1;
                if o != 0 {
                    let c = self.bitcnt.get_mut(&o).unwrap();
                    *c -= 1;
                    if *c == 0 {
                        self.bitcnt.remove(&o);
                        for v in [o, o ^ ONE] {
                            if let Some(g) = self.vlanes.get(&v) {
                                let ls: Vec<u16> = g.clone();
                                for l in ls {
                                    let l = l as usize;
                                    let nv = self.vl[l];
                                    let held = self.bitcnt.contains_key(&nv) || self.bitcnt.contains_key(&(nv ^ ONE));
                                    T::setbit(&mut self.cbm, l, held);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    pub fn step(&mut self, r: &Row) {
        let (k, x, y, z) = (r[0] as usize, r[1] as usize, r[2] as usize, r[3] as usize);
        match k {
            1 | 18 | 0 | 17 | 7 | 9 | 14 => {}
            2 => {
                if y < NQ {
                    let f = self.fresh();
                    self.st[y] = vec![(0, f)];
                    self.upd(y);
                }
            }
            3 | 4 | 5 => self.wbit(x),
            6 => {
                let c = self.bit(y);
                let h = self.val(x) ^ c;
                self.set(x, h);
            }
            8 => {
                let c = if z == NONE { self.val(x) } else { let b = self.bit(z); and(b, self.val(x)) };
                let h = self.val(y) ^ c;
                self.set(y, h);
            }
            10 => {
                let (a, b) = (self.val(x), self.val(y));
                self.set(x, b);
                self.set(y, a);
            }
            11 => self.set(x, 0),
            12 => { self.set(x, 0); self.wbit(y); }
            13 => { let h = self.val(z) ^ and(self.val(x), self.val(y)); self.set(z, h); }
            15 => {
                self.gstack.push(x as u16);
                if x != 768 { self.non768 += 1; }
                let p = *self.stack.last().unwrap();
                if self.premise && x == 768 { self.stack.push(p); } else { let id = self.nextid; self.nextid += 1; self.stack.push(id); }
            }
            16 => {
                let gb = self.gstack.pop().expect("gstack underflow");
                if gb != 768 { self.non768 -= 1; }
                let s = self.stack.pop().unwrap();
                let p = *self.stack.last().unwrap();
                if s == p { return; }
                let mut ls = self.touched.remove(&s).unwrap_or_default();
                ls.sort_unstable();
                ls.dedup();
                for l in ls {
                    let n = self.st[l].len();
                    if n == 0 || self.st[l][n - 1].0 != s { continue; }
                    let (_, hin) = self.st[l].pop().unwrap();
                    let hout = self.st[l].last().unwrap().1;
                    let m = if hin == hout { hin } else { self.fresh() };
                    let e = self.st[l].last_mut().unwrap();
                    if e.0 == p { e.1 = m; } else if m != hout { self.st[l].push((p, m)); self.touched.entry(p).or_default().push(l); }
                    self.upd(l);
                }
            }
            _ => panic!("kind {}", k),
        }
    }

    pub fn disable_dup(&mut self) {
        if !self.dup { return; }
        self.dup = false;
        self.dupm = [0; 10];
        self.cbm = [0; 10];
        self.groups.clear();
        self.vlanes.clear();
        self.bitcnt.clear();
        self.key.fill(0);
        self.vl.fill(0);
    }

    pub fn enable_dup(&mut self) {
        if self.dup { return; }
        self.dup = true;
        self.dupm = [0; 10];
        self.cbm = [0; 10];
        self.key.fill(0);
        self.vl.fill(0);
        self.groups.clear();
        self.vlanes.clear();
        self.bitcnt.clear();
        for &bv in &self.bits {
            if bv != 0 {
                *self.bitcnt.entry(bv).or_default() += 1;
            }
        }
        for l in 0..NL {
            self.upd(l);
        }
    }

    pub fn is_p0(&self, l: usize) -> bool { l < NL && ((self.zr[l / 64] >> (l % 64)) & 1) == 1 }
    pub fn is_p1(&self, l: usize) -> bool { l < NL && ((self.on[l / 64] >> (l % 64)) & 1) == 1 }

    #[inline(always)]
    pub fn row_has_p0(&self, r: &Row) -> bool {
        let (nm, cnt) = named_arr(r);
        let mut m = self.zr;
        for idx in 0..cnt {
            let l = nm[idx];
            m[l / 64] &= !(1u64 << (l % 64));
        }
        (m[0] | m[1] | m[2] | m[3] | m[4] | m[5] | m[6] | m[7] | m[8] | m[9]) != 0
    }

    pub fn p0_lanes(&self) -> Vec<u16> {
        let mut out = Vec::new();
        for l in 0..NL { if self.is_p0(l) { out.push(l as u16); } }
        out
    }

    pub fn pc_partner(&self, l: usize) -> Option<(u16, bool)> {
        if ((self.dupm[l / 64] >> (l % 64)) & 1) == 0 { return None; }
        let g = self.groups.get(&self.key[l])?;
        let s0 = self.sig(l, 0);
        for &o in g {
            let ou = o as usize;
            if ou == l { continue; }
            let os0 = self.sig(ou, 0);
            if s0 == os0 { return Some((o, false)); }
            let os1 = self.sig(ou, ONE);
            if s0 == os1 { return Some((o, true)); }
        }
        None
    }

    pub fn pb_bit(&self, l: usize) -> Option<(u16, bool)> {
        if ((self.cbm[l / 64] >> (l % 64)) & 1) == 0 { return None; }
        let nv = self.vl[l];
        if nv == 0 || self.st[l].len() != 1 { return None; }
        for (bi, &bv) in self.bits.iter().enumerate() {
            if bv == nv { return Some((bi as u16, false)); }
            if bv == (nv ^ ONE) { return Some((bi as u16, true)); }
        }
        None
    }
}
