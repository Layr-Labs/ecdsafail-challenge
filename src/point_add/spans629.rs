//! Pure in-memory deterministic base-stream rewriters (`D2`, `F_A`, `F_B`, `s12_d2`, `I_h1b`,
//! `Dp_A`, `Dp_B`, `Fp_p3x`, `s28_d2`) reproducing every transformed span of the 629-qubit tree.

use super::aux629::AuxData;
use super::Row;

const N: u16 = u16::MAX;
const NQ: usize = 1024;
const PT_NL: usize = 630;
const PT_ONE: u64 = 0x9e37_79b9_7f4a_7c15;
const PT_NZ: u64 = 0x1234_5678_9abc_def1;

#[inline]
fn pt_mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[inline]
fn pt_nz(h: u64) -> u64 {
    if h == 0 || h == PT_ONE {
        PT_NZ
    } else {
        h
    }
}

#[inline]
fn pt_and(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 {
        return 0;
    }
    if a == PT_ONE {
        return b;
    }
    if b == PT_ONE {
        return a;
    }
    if a == b {
        return a;
    }
    let (x, y) = if a < b { (a, b) } else { (b, a) };
    pt_nz(pt_mix(pt_mix(x ^ 0x5851_f42d_4c95_7f2d) ^ y.rotate_left(17)))
}

/// Exact C `ptrk.h` / `l629p::T` proven value-numbering tracker (premise768 = true).
pub struct PtTracker {
    st: Vec<Vec<(u64, u64)>>,
    stack: Vec<u64>,
    ts_ids: Vec<u64>,
    ts_lanes: Vec<Vec<usize>>,
    nextid: u64,
    ctr: u64,
    bits: Vec<u64>,
    premise: bool,
    zr: [u64; 10],
    pub gs: Vec<u16>,
}

impl PtTracker {
    pub fn new(premise: bool) -> Self {
        let st = vec![vec![(0u64, 0u64)]; NQ];
        let mut t = Self {
            st,
            stack: vec![0],
            ts_ids: vec![0],
            ts_lanes: vec![Vec::new()],
            nextid: 1,
            ctr: 0,
            bits: vec![0u64; 65536],
            premise,
            zr: [0u64; 10],
            gs: Vec::new(),
        };
        for l in 0..PT_NL {
            t.upd(l);
        }
        t
    }

    #[inline]
    fn upd(&mut self, l: usize) {
        if l >= PT_NL {
            return;
        }
        let all0 = self.st[l].iter().all(|&(_, v)| v == 0);
        let (w, b) = (l / 64, 1u64 << (l % 64));
        if all0 {
            self.zr[w] |= b;
        } else {
            self.zr[w] &= !b;
        }
    }

    #[inline]
    fn rfree(&self, l: usize) -> bool {
        l < PT_NL && ((self.zr[l / 64] >> (l % 64)) & 1 != 0)
    }

    #[inline]
    fn val(&self, l: usize) -> u64 {
        self.st[l].last().unwrap().1
    }

    #[inline]
    fn fresh(&mut self) -> u64 {
        self.ctr += 1;
        pt_nz(pt_mix(self.ctr ^ 0xd1b5_4a32_d192_ed03))
    }

    fn touch(&mut self, id: u64, l: usize) {
        for i in (0..self.ts_ids.len()).rev() {
            if self.ts_ids[i] == id {
                self.ts_lanes[i].push(l);
                return;
            }
        }
        self.ts_ids.push(id);
        self.ts_lanes.push(vec![l]);
    }

    fn set(&mut self, l: usize, h: u64) {
        let cur = *self.stack.last().unwrap();
        let mut need_touch = false;
        {
            let p = &mut self.st[l];
            let last = p.last_mut().unwrap();
            if last.0 == cur {
                last.1 = h;
            } else {
                p.push((cur, h));
                need_touch = true;
            }
            let n = p.len();
            if n >= 2 && p[n - 1].0 == cur && p[n - 2].1 == h {
                p.pop();
            }
        }
        if need_touch {
            self.touch(cur, l);
        }
        self.upd(l);
    }

    #[inline]
    fn bit(&mut self, b: u16) -> u64 {
        if b == N {
            return PT_ONE;
        }
        let bi = b as usize;
        if self.bits[bi] == 0 {
            self.bits[bi] = self.fresh();
        }
        self.bits[bi]
    }

    #[inline]
    fn wbit(&mut self, b: u16) {
        if b != N {
            self.bits[b as usize] = self.fresh();
        }
    }

    #[inline]
    pub fn step(&mut self, r: &Row) {
        let (k, x, y, z) = (r[0], r[1] as usize, r[2], r[3]);
        match k {
            0 | 1 | 17 | 18 => {}
            2 => {
                let yi = y as usize;
                if yi < NQ {
                    let f = self.fresh();
                    self.st[yi].clear();
                    self.st[yi].push((0, f));
                    self.upd(yi);
                }
            }
            3 | 4 | 5 => self.wbit(r[1]),
            6 => {
                let c = self.bit(y);
                let h = self.val(x) ^ c;
                self.set(x, h);
            }
            7 | 9 => {}
            8 => {
                let c = if z == N {
                    self.val(x)
                } else {
                    pt_and(self.bit(z), self.val(x))
                };
                let yi = y as usize;
                let h = self.val(yi) ^ c;
                self.set(yi, h);
            }
            12 => {
                self.set(x, 0);
                self.wbit(y);
            }
            13 => {
                let zi = z as usize;
                let h = self.val(zi) ^ pt_and(self.val(x), self.val(y as usize));
                self.set(zi, h);
            }
            15 => {
                self.gs.push(r[1]);
                let p = *self.stack.last().unwrap();
                if self.premise && r[1] == 768 {
                    self.stack.push(p);
                } else {
                    let nid = self.nextid;
                    self.nextid += 1;
                    self.stack.push(nid);
                }
            }
            16 => {
                self.gs.pop();
                let s = self.stack.pop().unwrap();
                let p = *self.stack.last().unwrap();
                if s == p {
                    return;
                }
                let mut ls = None;
                for i in (0..self.ts_ids.len()).rev() {
                    if self.ts_ids[i] == s {
                        self.ts_ids.remove(i);
                        ls = Some(self.ts_lanes.remove(i));
                        break;
                    }
                }
                if let Some(mut ls) = ls {
                    ls.sort_unstable();
                    ls.dedup();
                    for l in ls {
                        let pl = &mut self.st[l];
                        if pl.is_empty() || pl.last().unwrap().0 != s {
                            continue;
                        }
                        let hin = pl.pop().unwrap().1;
                        let hout = pl.last().unwrap().1;
                        let m = if hin == hout {
                            hin
                        } else {
                            pt_nz(pt_mix(
                                pt_mix(s ^ 0x6a09_e667_f3bc_c909)
                                    ^ hin.rotate_left(7)
                                    ^ hout.rotate_left(29),
                            ))
                        };
                        let last = pl.last_mut().unwrap();
                        if last.0 == p {
                            last.1 = m;
                        } else if m != hout {
                            pl.push((p, m));
                            self.touch(p, l);
                        }
                        self.upd(l);
                    }
                }
            }
            _ => panic!("PtTracker: unexpected row kind {k}"),
        }
    }
}

#[inline]
fn row_qubit_mask(r: &Row) -> [usize; 4] {
    match r[0] {
        13 | 14 => [1, 2, 3, 0],
        8 | 9 | 10 => [1, 2, 0, 0],
        6 | 7 | 12 => [1, 0, 0, 0],
        2 => [2, 0, 0, 0],
        _ => [0, 0, 0, 0],
    }
}

#[inline]
fn row_names_slot(r: &Row, slot: u16) -> bool {
    match r[0] {
        13 | 14 => r[1] == slot || r[2] == slot || r[3] == slot,
        8 | 9 | 10 => r[1] == slot || r[2] == slot,
        6 | 7 | 12 => r[1] == slot,
        2 => r[2] == slot,
        _ => false,
    }
}

/// Generates `D2` (`v1f1.span`, `326,683,137` rows) from `base[275,334,927 .. 468,825,912)`
/// with `t` already stepped over `base[0 .. 275,334,927)`.
pub fn transform_d2(t: &mut PtTracker, s04_s06: &[Row], inplace_d2: &[u16]) -> Vec<Row> {
    const N4: usize = 18;
    const N5: usize = 60_044_950;
    const N6: usize = 133_446_017;
    const ERASE: usize = 18;
    const E5: usize = N4 + N5;
    const L_LANE: usize = 111;
    const F_LANE: usize = 228;
    const XF: usize = 107_463_617;
    const PAE: usize = 133_446_000;
    const EID: u16 = 65498;
    const S_LANE: usize = 118;

    assert_eq!(s04_s06.len(), N4 + N5 + N6);
    // All 10 proven-exception 2-CX VCAR move indices in s05 where target was 0 on 1024 shots
    // (proven by fh2 + f1_4096 in v1f1.span.rows.zst.exc.tsv).
    const EXC_POS: [usize; 10] = [
        689_035, 12_331_763, 25_819_574, 31_564_718, 31_570_243, 31_573_893, 45_349_800,
        45_505_546, 58_832_670, 60_044_938,
    ];

    let mut islab = [false; NQ];
    for l in 112..=127 {
        islab[l] = true;
    }
    islab[250] = true;

    let mut phys = [0u16; NQ];
    for l in 0..NQ {
        phys[l] = l as u16;
    }
    let mut virt = [-1i8; NQ];
    let mut car: Option<usize> = None;
    let mut region: u8 = 0;
    let mut in_a = false;
    let mut cur_r: usize = 0;

    let mut out = Vec::with_capacity(327_000_000);

    #[inline]
    fn uncond(t: &PtTracker) -> bool {
        t.gs.iter().all(|&g| g == 768)
    }

    #[inline]
    fn put(out: &mut Vec<Row>, t: &mut PtTracker, r: Row) {
        out.push(r);
        t.step(&r);
    }

    fn unwrap(out: &mut Vec<Row>, t: &mut PtTracker) -> Vec<u16> {
        if uncond(t) {
            return Vec::new();
        }
        let sv = t.gs.clone();
        for _ in 0..sv.len() {
            put(out, t, [16, N, N, N]);
        }
        sv
    }

    fn rewrap(out: &mut Vec<Row>, t: &mut PtTracker, sv: &[u16]) {
        for &g in sv {
            put(out, t, [15, g, N, N]);
        }
    }

    fn matz(
        l: usize,
        phys: &[u16; NQ],
        virt: &mut [i8; NQ],
        out: &mut Vec<Row>,
        t: &mut PtTracker,
    ) {
        if virt[l] < 0 {
            return;
        }
        if virt[l] == 1 {
            let sv = unwrap(out, t);
            put(out, t, [6, phys[l], N, N]);
            rewrap(out, t, &sv);
        }
        virt[l] = -1;
    }

    #[inline]
    fn phflip(
        z: u16,
        phys: &[u16; NQ],
        out: &mut Vec<Row>,
        t: &mut PtTracker,
    ) {
        let y = phys[F_LANE];
        put(out, t, [7, y, z, N]);
        put(out, t, [6, y, N, N]);
        put(out, t, [7, y, z, N]);
        put(out, t, [6, y, N, N]);
    }

    let mut proc_row = |o: Row,
                        region: u8,
                        in_a: bool,
                        car: &mut Option<usize>,
                        phys: &mut [u16; NQ],
                        virt: &mut [i8; NQ],
                        out: &mut Vec<Row>,
                        t: &mut PtTracker| {
        let k = o[0];
        let slots = row_qubit_mask(&o);
        let mut anyv = false;
        for &si in &slots {
            if si == 0 {
                break;
            }
            let l = o[si] as usize;
            if l < NQ && virt[l] >= 0 {
                anyv = true;
                break;
            }
        }
        if anyv {
            match k {
                8 => {
                    let (x, y, z) = (o[1] as usize, o[2] as usize, o[3]);
                    if virt[x] >= 0 {
                        let c = virt[x];
                        if c == 0 {
                            return;
                        }
                        if virt[y] >= 0 {
                            if z == N && uncond(t) {
                                virt[y] ^= 1;
                                return;
                            }
                            matz(y, phys, virt, out, t);
                        }
                        put(out, t, [6, phys[y], z, N]);
                        return;
                    }
                    matz(y, phys, virt, out, t);
                    put(out, t, [8, phys[x], phys[y], z]);
                    return;
                }
                13 => {
                    let (a, b, tt) = (o[1] as usize, o[2] as usize, o[3] as usize);
                    if virt[a] >= 0 || virt[b] >= 0 {
                        let ca = if virt[a] >= 0 { virt[a] } else { -1 };
                        let cb = if virt[b] >= 0 { virt[b] } else { -1 };
                        if ca == 0 || cb == 0 {
                            return;
                        }
                        if ca == 1 && cb == 1 {
                            if virt[tt] >= 0 && uncond(t) {
                                virt[tt] ^= 1;
                                return;
                            }
                            matz(tt, phys, virt, out, t);
                            put(out, t, [6, phys[tt], N, N]);
                            return;
                        }
                        let o2 = if ca == 1 { b } else { a };
                        if virt[tt] >= 0 {
                            matz(tt, phys, virt, out, t);
                        }
                        put(out, t, [8, phys[o2], phys[tt], N]);
                        return;
                    }
                    matz(tt, phys, virt, out, t);
                    put(out, t, [13, phys[a], phys[b], phys[tt]]);
                    return;
                }
                9 => {
                    let (x, y, z) = (o[1] as usize, o[2] as usize, o[3]);
                    let ca = if virt[x] >= 0 { virt[x] } else { -1 };
                    let cb = if virt[y] >= 0 { virt[y] } else { -1 };
                    if ca == 0 || cb == 0 {
                        return;
                    }
                    if ca == 1 && cb == 1 {
                        phflip(z, phys, out, t);
                        return;
                    }
                    let o2 = if ca == 1 { y } else { x };
                    put(out, t, [7, phys[o2], z, N]);
                    return;
                }
                7 => {
                    let x = o[1] as usize;
                    if virt[x] == 0 {
                        return;
                    }
                    phflip(o[2], phys, out, t);
                    return;
                }
                6 => {
                    let (x, y, z) = (o[1] as usize, o[2], o[3]);
                    if y == N && uncond(t) {
                        virt[x] ^= 1;
                        return;
                    }
                    matz(x, phys, virt, out, t);
                    put(out, t, [6, phys[x], y, z]);
                    return;
                }
                12 => {
                    let x = o[1] as usize;
                    matz(x, phys, virt, out, t);
                    put(out, t, [12, phys[x], o[2], o[3]]);
                    return;
                }
                _ => panic!("D2: virtual lane in kind {k}"),
            }
        }

        let mut r = o;
        for &si in &slots {
            if si == 0 {
                break;
            }
            let l = o[si] as usize;
            if l < NQ {
                r[si] = phys[l];
            }
        }
        put(out, t, r);

        let tl = if in_a {
            Some(L_LANE)
        } else if region == 1 {
            *car
        } else {
            None
        };
        if let Some(tl) = tl {
            if virt[tl] < 0 && uncond(t) {
                let p = phys[tl];
                if row_names_slot(&r, p) {
                    let pl = &t.st[p as usize];
                    let v0 = pl[0].1;
                    if (v0 == 0 || v0 == PT_ONE) && pl.iter().all(|&(_, v)| v == v0) {
                        if v0 == PT_ONE {
                            put(out, t, [6, p, N, N]);
                        }
                        virt[tl] = if v0 == PT_ONE { 1 } else { 0 };
                    }
                }
            }
        }
    };

    #[inline]
    fn cxu(o: &Row) -> bool {
        o[0] == 8 && o[1] < 630 && o[2] < 630 && (o[3] == N || o[3] == 768)
    }

    let mut q3: [Row; 3] = [[0; 4]; 3];
    let mut nq3: usize = 0;

    for (r, &o) in s04_s06[..E5].iter().enumerate() {
        cur_r = r;
        if r == ERASE {
            assert_eq!(nq3, 0);
            put(&mut out, t, [12, phys[L_LANE], EID, N]);
            car = Some(L_LANE);
            virt[L_LANE] = 0;
        }
        if r == N4 {
            region = 1;
        }
        if r < N4 {
            proc_row(o, region, in_a, &mut car, &mut phys, &mut virt, &mut out, t);
        } else {
            q3[nq3] = o;
            nq3 += 1;
            if nq3 == 3 {
                let mut consumed = false;
                if let Some(c_lane) = car {
                    if virt[c_lane] >= 0 && uncond(t) {
                        let [a, b, c] = q3;
                        if cxu(&a)
                            && cxu(&b)
                            && cxu(&c)
                            && a[3] == b[3]
                            && b[3] == c[3]
                            && b[1] == a[2]
                            && b[2] == a[1]
                            && c[1] == a[1]
                            && c[2] == a[2]
                            && (a[1] as usize == c_lane || a[2] as usize == c_lane)
                        {
                            let d = if a[1] as usize == c_lane {
                                a[2] as usize
                            } else {
                                a[1] as usize
                            };
                            if virt[d] < 0 {
                                phys.swap(c_lane, d);
                                virt[d] = virt[c_lane];
                                virt[c_lane] = -1;
                                car = Some(d);
                                nq3 = 0;
                                consumed = true;
                            }
                        } else if cxu(&a)
                            && cxu(&b)
                            && a[3] == b[3]
                            && a[1] as usize == c_lane
                            && b[1] == a[2]
                            && b[2] as usize == c_lane
                            && virt[a[2] as usize] < 0
                        {
                            let d = a[2] as usize;
                            let pd = phys[d] as usize;
                            let pos = cur_r - 2;
                            assert!(
                                t.rfree(pd) || EXC_POS.contains(&pos),
                                "D2 unexpected 2-CX pair at span row {pos} pd={pd}"
                            );
                            phys.swap(c_lane, d);
                            virt[d] = virt[c_lane];
                            virt[c_lane] = -1;
                            car = Some(d);
                            q3[0] = q3[2];
                            nq3 = 1;
                            consumed = true;
                        }
                    }
                }
                if !consumed {
                    proc_row(q3[0], region, in_a, &mut car, &mut phys, &mut virt, &mut out, t);
                    q3[0] = q3[1];
                    q3[1] = q3[2];
                    nq3 = 2;
                }
            }
        }
    }
    for i in 0..nq3 {
        proc_row(q3[i], region, in_a, &mut car, &mut phys, &mut virt, &mut out, t);
    }

    // restore identity before s06
    region = 2;
    {
        let sv = unwrap(&mut out, t);
        for l in 0..NQ as u16 {
            if phys[l as usize] == l {
                continue;
            }
            let m = (0..NQ).find(|&j| phys[j] == l).unwrap();
            let a = phys[l as usize];
            let b = l;
            put(&mut out, t, [8, a, b, N]);
            put(&mut out, t, [8, b, a, N]);
            put(&mut out, t, [8, a, b, N]);
            phys[m] = a;
            phys[l as usize] = b;
        }
        rewrap(&mut out, t, &sv);
    }
    car = None;
    for l in 0..NQ {
        if virt[l] >= 0 && l != L_LANE {
            matz(l, &phys, &mut virt, &mut out, t);
        }
    }

    // Pass A' over s06[0..PAE)
    in_a = true;
    region = 3;
    assert!(t.rfree(phys[L_LANE] as usize), "D2: L not rfree at s06 entry");
    virt[L_LANE] = 1;
    let mut cur: Option<u16> = None;
    let s06 = &s04_s06[E5..E5 + N6];
    for (r6, &o) in s06[..PAE].iter().enumerate() {
        if o[0] == 8 && o[1] as usize == F_LANE && (o[2] as usize) < NQ && islab[o[2] as usize] && o[3] == N && r6 < XF {
            continue;
        }
        if r6 == XF {
            assert_eq!(o, [6, F_LANE as u16, N, N]);
            let pf = phys[F_LANE];
            let sv = unwrap(&mut out, t);
            put(&mut out, t, [8, pf, S_LANE as u16, N]);
            put(&mut out, t, [8, S_LANE as u16, pf, N]);
            rewrap(&mut out, t, &sv);
            cur = Some(S_LANE as u16);
            continue;
        }
        if let Some(c) = cur {
            assert!(!row_names_slot(&o, c), "D2 unexpected hop at s06 row {r6}");
        }
        proc_row(o, region, in_a, &mut car, &mut phys, &mut virt, &mut out, t);
    }
    in_a = false;

    // End of A' + glue + resets
    assert_eq!(virt[L_LANE], 1);
    virt[L_LANE] = -1;
    let h = cur.unwrap();
    {
        let sv = unwrap(&mut out, t);
        put(&mut out, t, [8, h, L_LANE as u16, N]);
        put(&mut out, t, [8, L_LANE as u16, h, N]);
        for &(a, b) in &[(0u16, 113u16), (113, 209), (131, 209), (133, 240)] {
            put(&mut out, t, [8, a, b, N]);
            put(&mut out, t, [8, b, a, N]);
            put(&mut out, t, [8, a, b, N]);
        }
        for &x in &[
            135u16, 136, 253, 254, 255, 397, 401, 403, 404, 405, 406, 407, 408, 434, 445, 446,
            447, 448, 450, 451, 452, 458, 460, 461, 462, 468, 469, 489, 490, 502,
        ] {
            put(&mut out, t, [6, x, N, N]);
        }
        rewrap(&mut out, t, &sv);
    }
    for &id in inplace_d2 {
        put(&mut out, t, [4, id, N, N]);
    }

    // Pass B + Z fix (don't even need t updates anymore after B starts, but keep clean)
    out.extend_from_slice(s06);
    out.push([7, L_LANE as u16, EID, N]);
    assert_eq!(out.len(), 326_683_137);
    out
}

/// Generates `F_A` (`f4.span[0..342,904,995)`) from `base[468,825,912 .. 812,212,270)` (`s07..s10`).
pub fn transform_fa(s07_s10: &[Row], gm_f3: &[(u16, u16, bool)], inplace_f: &[u16]) -> Vec<Row> {
    const N20: usize = 18;
    const N21: usize = 97_595_239;
    const N22: usize = 20_779;
    const N23: usize = 245_770_322;
    const L_LANE: u16 = 613;
    const H_LANE: u16 = 533;
    const F_LANE: u16 = 234;
    const XF: usize = 215_927_290;
    const SW0: usize = 42_980_000;
    const PAE: usize = 245_770_304;
    const EID: u16 = 25938;
    const S_LANE: u16 = 224;
    const RA: usize = 10_908_806;
    const RB: usize = 34_169_673;

    assert_eq!(s07_s10.len(), N20 + N21 + N22 + N23);
    let mut islab = [false; NQ];
    for &l in &[
        615usize, 614, 618, 624, 626, 627, 617, 628, 600, 240, 623, 622, 510, 258, 619, 224, 238,
        616,
    ] {
        islab[l] = true;
    }

    let mut out = Vec::with_capacity(342_905_000);
    // s07 + HMR(613 -> 25938)
    out.extend_from_slice(&s07_s10[..N20]);
    out.push([12, L_LANE, EID, N]);

    // s08 with rnl 613 -> 533 in [RA, RB)
    let s08 = &s07_s10[N20..N20 + N21];
    out.extend_from_slice(&s08[..RA]);
    for &orig in &s08[RA..RB] {
        let mut r = orig;
        let nn = match r[0] {
            13 => 3,
            8 | 9 => 2,
            6 | 7 | 12 => 1,
            _ => 0,
        };
        for t in 0..nn {
            debug_assert_ne!(r[1 + t], H_LANE);
            if r[1 + t] == L_LANE {
                r[1 + t] = H_LANE;
            }
        }
        out.push(r);
    }
    out.extend_from_slice(&s08[RB..]);

    // s09
    out.extend_from_slice(&s07_s10[N20 + N21..N20 + N21 + N22]);

    // A'
    out.push([6, L_LANE, N, N]);
    let s10 = &s07_s10[N20 + N21 + N22..];
    for (r23, &o) in s10[..PAE].iter().enumerate() {
        if r23 >= SW0 && r23 < XF && o[0] == 8 && o[1] == F_LANE && (o[2] as usize) < NQ && islab[o[2] as usize] && o[3] == N {
            continue;
        }
        if r23 == XF {
            assert_eq!(o, [6, F_LANE, N, N]);
            out.push([8, F_LANE, S_LANE, N]);
            out.push([8, S_LANE, F_LANE, N]);
            continue;
        }
        if r23 > XF {
            debug_assert!(!row_names_slot(&o, S_LANE), "F_A unexpected hop at {r23}");
        }
        out.push(o);
    }

    // end A' + PERMF + resets
    out.push([6, L_LANE, N, N]);
    out.push([8, S_LANE, L_LANE, N]);
    out.push([8, L_LANE, S_LANE, N]);

    let mut need = [0u16; NQ];
    let mut cmp = [false; NQ];
    let mut has = [false; NQ];
    for &(x, y, c) in gm_f3 {
        need[x as usize] = y;
        cmp[x as usize] = c;
        has[x as usize] = true;
    }
    let mut where_slot = [0u16; NQ];
    let mut at_slot = [0u16; NQ];
    for i in 0..NQ {
        where_slot[i] = i as u16;
        at_slot[i] = i as u16;
    }
    for x in 0..NQ {
        if !has[x] {
            continue;
        }
        let y = need[x] as usize;
        let l = where_slot[y] as usize;
        if l == x {
            continue;
        }
        let xu = x as u16;
        let lu = l as u16;
        out.push([8, xu, lu, N]);
        out.push([8, lu, xu, N]);
        out.push([8, xu, lu, N]);
        let vx = at_slot[x] as usize;
        let vl = at_slot[l] as usize;
        at_slot[x] = vl as u16;
        at_slot[l] = vx as u16;
        where_slot[vl] = xu;
        where_slot[vx] = lu;
    }
    for x in 0..NQ {
        if has[x] && cmp[x] {
            out.push([6, x as u16, N, N]);
        }
    }
    for &id in inplace_f {
        out.push([4, id, N, N]);
    }
    out.push(s10[0]);
    assert_eq!(out.len(), 342_904_995);
    out
}

/// CorePB `pbr.c` chain-head park (`OFFSET=1`, `BIT=65490`, `MINGAP=20`, `MAXLOOK=20000`).
/// Fast O(N) bit-reference lookahead matching `pbr.c` bit-for-bit.
pub fn transform_pbr(r: &[Row], xl: u16, lo: usize, hi: usize) -> Vec<Row> {
    const BIT: u16 = 65490;
    const MINGAP: usize = 20;
    const MAXLOOK: usize = 20_000;

    let n = r.len();
    #[inline]
    fn bref(o: &Row, b: u16) -> u8 {
        match o[0] {
            3 => u8::from(o[1] == b || o[2] == b),
            4 | 5 => {
                if o[1] == b {
                    if o[2] == N { 2 } else { 1 }
                } else {
                    u8::from(o[2] == b)
                }
            }
            6 | 7 => u8::from(o[2] == b),
            8 | 9 => u8::from(o[3] == b),
            12 => {
                if o[2] == b { 2 } else { 0 }
            }
            15 => u8::from(o[1] == b),
            _ => 0,
        }
    }
    #[inline]
    fn writes(o: &Row, q: u16) -> bool {
        match o[0] {
            13 => o[3] == q,
            8 => o[2] == q,
            6 | 12 => o[1] == q,
            _ => false,
        }
    }
    #[inline]
    fn nameq(o: &Row, q: u16) -> bool {
        match o[0] {
            13 => o[1] == q || o[2] == q || o[3] == q,
            8 | 9 => o[1] == q || o[2] == q,
            6 | 7 | 12 => o[1] == q,
            _ => false,
        }
    }

    // next_bref_is_write[i] == true iff first non-zero bref(r[j], BIT) for j > i is 2.
    let mut next_write = vec![false; n];
    {
        let mut st = false;
        for i in (0..n).rev() {
            next_write[i] = st;
            let t = bref(&r[i], BIT);
            if t != 0 {
                st = t == 2;
            }
        }
    }

    let mut ctr = 0u64;
    let mut fresh = || {
        ctr += 1;
        pt_nz(pt_mix(ctr ^ 0xd1b5_4a32_d192_ed03))
    };
    let mut v = vec![0u64; NQ];
    for q in 0..NQ {
        v[q] = fresh();
    }
    let mut bv = vec![0u64; 65536];
    let mut pstk: Vec<usize> = Vec::with_capacity(64);
    let mut depth = 0usize;

    let mut cv = vec![false; n];
    let mut ia = vec![false; n];
    let mut ib = vec![false; n];
    let mut pa = vec![[0u16; 3]; n];
    let mut credit: usize = 0;

    for i in 0..n {
        let o = &r[i];
        if credit > 0
            && i >= lo
            && i < hi
            && o[0] == 13
            && !ia[i]
            && !ib[i]
            && v[o[3] as usize] != 0
            && v[o[3] as usize] == pt_and(v[o[1] as usize], v[o[2] as usize])
            && o[3] != o[1]
            && o[3] != o[2]
            && next_write[i]
        {
            cv[i] = true;
            credit -= 1;
        }
        if i >= lo && i < hi && i + 1 < n && o[0] == 13 {
            let (a, b, x) = (o[1], o[2], o[3]);
            let p = &r[i + 1];
            if p[0] == 13 && (p[1] == x || p[2] == x) && p[3] != x && a != x && b != x && x == xl {
                if v[x as usize] == 0 {
                    let lim = n.min(i + MAXLOOK);
                    let mut big_j = None;
                    let mut bad = false;
                    for j in (i + 2)..lim {
                        let q = &r[j];
                        if nameq(q, x) {
                            big_j = Some(j);
                            break;
                        }
                        if q[0] == 15 || q[0] == 16 || writes(q, a) || writes(q, b) {
                            bad = true;
                            break;
                        }
                    }
                    if !bad {
                        if let Some(j) = big_j {
                            if j - i - 1 >= MINGAP
                                && r[j][0] != 15
                                && r[j][0] != 16
                                && next_write[i + 1]
                                && !ib[j]
                            {
                                ia[i + 1] = true;
                                ib[j] = true;
                                credit += 1;
                                pa[i + 1] = [a, b, x];
                                pa[j] = [a, b, x];
                            }
                        }
                    }
                }
            }
        }

        if o[0] == 15 {
            pstk.push(usize::from(o[1] != 768));
        } else if o[0] == 16 {
            if let Some(d) = pstk.pop() {
                depth -= d;
            }
        }
        if o[0] != 16 {
            match o[0] {
                15 => depth += usize::from(o[1] != 768),
                3 | 4 | 5 => bv[o[1] as usize] = fresh(),
                6 => {
                    let c = if o[2] == N {
                        PT_ONE
                    } else {
                        let bi = o[2] as usize;
                        if bv[bi] == 0 {
                            bv[bi] = fresh();
                        }
                        bv[bi]
                    };
                    v[o[1] as usize] = if depth != 0 { fresh() } else { v[o[1] as usize] ^ c };
                }
                8 => {
                    let c = if o[3] == N {
                        PT_ONE
                    } else {
                        let bi = o[3] as usize;
                        if bv[bi] == 0 {
                            bv[bi] = fresh();
                        }
                        bv[bi]
                    };
                    let t = pt_and(c, v[o[1] as usize]);
                    v[o[2] as usize] = if depth != 0 { fresh() } else { v[o[2] as usize] ^ t };
                }
                13 => {
                    let t = pt_and(v[o[1] as usize], v[o[2] as usize]);
                    v[o[3] as usize] = if depth != 0 { fresh() } else { v[o[3] as usize] ^ t };
                }
                12 => {
                    v[o[1] as usize] = 0;
                    if o[2] != N {
                        bv[o[2] as usize] = fresh();
                    }
                }
                _ => {}
            }
        }
    }

    let mut out = Vec::with_capacity(n + 1_100_000);
    for i in 0..n {
        if ib[i] {
            out.push([13, pa[i][0], pa[i][1], pa[i][2]]);
        }
        if cv[i] {
            out.push([12, r[i][3], BIT, N]);
            out.push([9, r[i][1], r[i][2], BIT]);
        } else {
            out.push(r[i]);
        }
        if ia[i] {
            out.push([12, pa[i][2], BIT, N]);
            out.push([9, pa[i][0], pa[i][1], BIT]);
        }
    }
    out
}

/// CoreU `uregw` (`s12_d2` or `s28_d2`).
fn apply_uregw(inp: &[Row], off: usize, edits: &[(usize, usize, bool, u16, u16)]) -> Vec<Row> {
    // edits: sorted non-overlapping (a0_local, b0_local, is_phase, lane, bit)
    let mut out = Vec::with_capacity(inp.len() + edits.len());
    let mut p = 0usize;
    for &(a_loc, b_loc, is_phase, lane, bit) in edits {
        let a0 = a_loc + off;
        let b0 = b_loc + off;
        assert!(a0 >= p);
        out.extend_from_slice(&inp[p..a0]);
        if !is_phase {
            out.push([12, lane, bit, N]);
            p = a0;
        } else {
            for &row in &inp[a0..b0] {
                let [k, x, y, z] = row;
                match k {
                    13 => {
                        assert!(x != lane && y != lane);
                        out.push(if z == lane { [9, x, y, bit] } else { row });
                    }
                    8 => {
                        assert!(x != lane);
                        out.push(if y == lane { [7, x, bit, N] } else { row });
                    }
                    _ => out.push(row),
                }
            }
            out.push([4, bit, N, N]);
            p = b0;
        }
    }
    out.extend_from_slice(&inp[p..]);
    out
}

pub fn transform_s12_d2(s11_s12: &[Row]) -> Vec<Row> {
    assert_eq!(s11_s12.len(), 38_885_149);
    apply_uregw(
        s11_s12,
        15,
        &[
            (35_631_172, 35_631_172, false, 502, 50765),
            (37_373_585, 37_373_622, true, 502, 50765),
            (37_878_150, 37_878_150, false, 504, 50766),
            (38_381_632, 38_381_656, true, 504, 50766),
        ],
    )
}

pub fn transform_s28_d2(s27_s28: &[Row]) -> Vec<Row> {
    assert_eq!(s27_s28.len(), 38_875_411);
    apply_uregw(
        s27_s28,
        15,
        &[
            (35_617_584, 35_617_584, false, 623, 50767),
            (37_363_856, 37_363_885, true, 623, 50767),
            (37_868_407, 37_868_407, false, 507, 50768),
            (38_371_888, 38_371_912, true, 507, 50768),
        ],
    )
}

/// Generates `I_h1b` (`fsI/out/h1b.span`, `272,469,483` rows) from `base[851,097,419 .. 1,083,694,460)`.
pub fn transform_i_h1b(s13_s14: &[Row], inplace_i: &[u16]) -> Vec<Row> {
    const N21: usize = 192_660_754;
    const N23: usize = 39_936_287;
    const L_LANE: u16 = 496;
    const F_LANE: u16 = 596;
    const S_LANE: u16 = 497;
    const XF: usize = 31_816_760;
    const SW0: usize = 5_406_000;
    const PAE: usize = 39_936_272;
    const EID: u16 = 65495;

    assert_eq!(s13_s14.len(), N21 + N23);
    let mut islab = [false; NQ];
    for &l in &[
        624usize, 497, 503, 502, 501, 570, 499, 504, 505, 506, 507, 508, 509, 621, 511,
    ] {
        islab[l] = true;
    }

    let mut out = Vec::with_capacity(272_470_000);
    // N20 = 0 => HMR(496, 65495) first, then s13
    out.push([12, L_LANE, EID, N]);
    out.extend_from_slice(&s13_s14[..N21]);

    // HYP0 = true => NO X(496) at A' start
    let s14 = &s13_s14[N21..];
    for (r23, &o) in s14[..PAE].iter().enumerate() {
        if r23 >= SW0 && r23 < XF && o[0] == 8 && o[1] == F_LANE && (o[2] as usize) < NQ && islab[o[2] as usize] && o[3] == N {
            continue;
        }
        if r23 == XF {
            assert_eq!(o, [6, F_LANE, N, N]);
            out.push([8, F_LANE, S_LANE, N]);
            out.push([8, S_LANE, F_LANE, N]);
            continue;
        }
        if r23 > XF {
            debug_assert!(!row_names_slot(&o, S_LANE), "I_h1b unexpected hop at {r23}");
        }
        out.push(o);
    }

    // recover bit (HYP0 => CX(S->L), CX(L->S), then X(L))
    out.push([8, S_LANE, L_LANE, N]);
    out.push([8, L_LANE, S_LANE, N]);
    out.push([6, L_LANE, N, N]);

    // PERM swaps
    let mut at = [0u16; NQ];
    for i in 0..NQ {
        at[i] = i as u16;
    }
    let perm = [
        (3u16, 2u16),
        (2, 3),
        (254, 185),
        (185, 254),
        (251, 234),
        (234, 251),
        (253, 248),
        (248, 253),
        (252, 249),
        (249, 252),
        (136, 571),
        (255, 518),
    ];
    for &(pd, ps) in &perm {
        let c = (0..NQ).find(|&x| at[x] == ps).unwrap() as u16;
        if c == pd {
            continue;
        }
        out.push([8, c, pd, N]);
        out.push([8, pd, c, N]);
        out.push([8, c, pd, N]);
        at.swap(c as usize, pd as usize);
    }
    // XS = [518]
    out.push([6, 518, N, N]);

    // resets
    for &id in inplace_i {
        out.push([4, id, N, N]);
    }
    // B + Z(496) if 65495
    out.extend_from_slice(s14);
    out.push([7, L_LANE, EID, N]);
    assert_eq!(out.len(), 272_469_483);
    out
}

/// Generates `Dp_A` (`v2.span[0..317,455,616)`) from `base[1,366,386,967 .. 1,684,307,425)` (`s20..s23`).
pub fn transform_dpa(
    s20_s23: &[Row],
    s21f_brk: &[(u32, u32, u16, u16, bool)],
    inplace_dp: &[u16],
) -> Vec<Row> {
    const N20: usize = 19;
    const N21: usize = 68_328_372;
    const N22: usize = 20_842;
    const N23: usize = 249_571_225;
    const L_LANE: u16 = 510;
    const F_LANE: u16 = 28;
    const S_LANE: u16 = 628;
    const XF: usize = 218_551_734;
    const SW0: usize = 28_900_000;
    const PAE: usize = 249_571_207;
    const EID: u16 = 25940;

    assert_eq!(s20_s23.len(), N20 + N21 + N22 + N23);
    let mut islab = [false; NQ];
    for &l in &[
        548usize, 547, 618, 518, 626, 627, 604, 569, 545, 128, 246, 570, 501, 502, 503, 543, 628,
        24,
    ] {
        islab[l] = true;
    }

    let mut out = Vec::with_capacity(317_500_000);
    // s20 + HMR(510 -> 25940)
    out.extend_from_slice(&s20_s23[..N20]);
    out.push([12, L_LANE, EID, N]);

    // s21 renamed via s21f_brk (note constant-flip X rows have row[3] == 0 per fsDp/rn/ren.c!)
    let s21 = &s20_s23[N20..N20 + N21];
    let mut bi = 0usize;
    let blen = s21f_brk.len();
    for (r, &orig) in s21.iter().enumerate() {
        while bi < blen && (s21f_brk[bi].1 as usize) <= r {
            bi += 1;
        }
        let mut row = orig;
        if bi < blen && r >= (s21f_brk[bi].0 as usize) && r < (s21f_brk[bi].1 as usize) {
            let bc = s21f_brk[bi].2;
            let bx = s21f_brk[bi].3;
            let ns = match row[0] {
                13 | 14 => 3,
                8 | 9 => 2,
                6 | 7 | 12 => 1,
                _ => 0,
            };
            for t in 0..ns {
                if row[1 + t] == bc {
                    row[1 + t] = bx;
                }
            }
            out.push(row);
            if r + 1 == (s21f_brk[bi].1 as usize) && s21f_brk[bi].4 {
                out.push([6, bx, N, 0]);
                out.push([6, bc, N, 0]);
            }
        } else {
            out.push(row);
        }
    }

    // s22
    out.extend_from_slice(&s20_s23[N20 + N21..N20 + N21 + N22]);

    // A'
    out.push([6, L_LANE, N, N]);
    let s23 = &s20_s23[N20 + N21 + N22..];
    for (r23, &o) in s23[..PAE].iter().enumerate() {
        if r23 >= SW0 && r23 < XF && o[0] == 8 && o[1] == F_LANE && (o[2] as usize) < NQ && islab[o[2] as usize] && o[3] == N {
            continue;
        }
        if r23 == XF {
            assert_eq!(o, [6, F_LANE, N, N]);
            out.push([8, F_LANE, S_LANE, N]);
            out.push([8, S_LANE, F_LANE, N]);
            continue;
        }
        if r23 > XF {
            debug_assert!(!row_names_slot(&o, S_LANE), "Dp_A unexpected hop at {r23}");
        }
        out.push(o);
    }

    // end A' + resets
    out.push([6, L_LANE, N, N]);
    out.push([8, S_LANE, L_LANE, N]);
    out.push([8, L_LANE, S_LANE, N]);
    for &id in inplace_dp {
        out.push([4, id, N, N]);
    }
    assert_eq!(out.len(), 317_455_616);
    out
}

/// Generates `Fp_p3x` (`coreS25/p3x.span`, `365,131,162` rows) from `base[1,684,307,425 .. 1,914,560,551)` (`s24..s26`).
pub fn transform_fp_p3x(s24_s26: &[Row], inplace_fp: &[u16]) -> Vec<Row> {
    const N24: usize = 21;
    const N25: usize = 95_116_844;
    const N26: usize = 135_136_261;
    const L_LANE: u16 = 111;
    const F_LANE: u16 = 246;
    const S_LANE: u16 = 114;
    const XF: usize = 109_983_436;
    const SW0: usize = 19_263_000;
    const PAE: usize = 135_136_244;
    const EID: u16 = 25941;

    assert_eq!(s24_s26.len(), N24 + N25 + N26);
    let mut islab = [false; NQ];
    for l in 112..=127 {
        islab[l] = true;
    }
    islab[139] = true;

    let mut out = Vec::with_capacity(365_131_200);
    // p3x places HMR(111 -> 25941) directly after s24 (row 21), followed by all of s25 unchanged!
    out.extend_from_slice(&s24_s26[..N24]);
    out.push([12, L_LANE, EID, N]);
    out.extend_from_slice(&s24_s26[N24..N24 + N25]);

    // A' on s26[0..PAE)
    out.push([6, L_LANE, N, N]);
    let s26 = &s24_s26[N24 + N25..];
    for (r26, &o) in s26[..PAE].iter().enumerate() {
        if r26 >= SW0 && r26 < XF && o[0] == 8 && o[1] == F_LANE && (o[2] as usize) < NQ && islab[o[2] as usize] && o[3] == N {
            continue;
        }
        if r26 == XF {
            assert_eq!(o, [6, F_LANE, N, N]);
            out.push([8, F_LANE, S_LANE, N]);
            out.push([8, S_LANE, F_LANE, N]);
            continue;
        }
        if r26 > XF {
            debug_assert!(!row_names_slot(&o, S_LANE), "Fp_p3x unexpected hop at {r26}");
        }
        out.push(o);
    }

    // end A' + GLUE=243:112,246:116 + resets
    out.push([6, L_LANE, N, N]);
    out.push([8, S_LANE, L_LANE, N]);
    out.push([8, L_LANE, S_LANE, N]);
    out.push([8, 243, 112, N]);
    out.push([8, 112, 243, N]);
    out.push([8, 246, 116, N]);
    out.push([8, 116, 246, N]);
    for &id in inplace_fp {
        out.push([4, id, N, N]);
    }

    // B + Z(111) if 25941
    out.extend_from_slice(s26);
    out.push([7, L_LANE, EID, N]);
    assert_eq!(out.len(), 365_131_162);
    out
}
