//! Embedded binary auxiliary data loader (`data/cand629_aux.bin.zst`) for the 629-qubit build.
use std::io::Read;

pub struct AuxData {
    pub inplace_d2: Vec<u16>,
    pub inplace_f: Vec<u16>,
    pub inplace_i: Vec<u16>,
    pub inplace_dp: Vec<u16>,
    pub inplace_fp: Vec<u16>,
    pub gm_f3: Vec<(u16, u16, bool)>,
    pub s21f_brk: Vec<(u32, u32, u16, u16, bool)>,
    pub bmap03: [u16; 631],
    pub bmap19: [u16; 631],
    pub bmap28_68: [u16; 631],
    pub m2_edits: Vec<(u8, u16, u16, u32, u32)>,
}

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn u8(&mut self) -> u8 {
        let v = self.0[0];
        self.0 = &self.0[1..];
        v
    }
    fn u16(&mut self) -> u16 {
        let v = u16::from_le_bytes([self.0[0], self.0[1]]);
        self.0 = &self.0[2..];
        v
    }
    fn u32(&mut self) -> u32 {
        let v = u32::from_le_bytes([self.0[0], self.0[1], self.0[2], self.0[3]]);
        self.0 = &self.0[4..];
        v
    }
    fn u16_vec(&mut self) -> Vec<u16> {
        let n = self.u32() as usize;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.u16());
        }
        out
    }
    fn bmap(&mut self) -> [u16; 631] {
        let mut out = [u16::MAX; 631];
        for slot in &mut out {
            *slot = self.u16();
        }
        out
    }
}

pub fn decode_zst(bytes: &[u8]) -> Vec<u8> {
    let mut dec = zstd::stream::read::Decoder::new(bytes).expect("zstd decoder");
    let mut out = Vec::new();
    dec.read_to_end(&mut out).expect("zstd decode");
    out
}

impl AuxData {
    pub fn load() -> Self {
        let raw = decode_zst(include_bytes!("data/cand629_aux.bin.zst"));
        assert!(raw.starts_with(b"C629AUX1"), "bad cand629_aux header");
        let mut c = Cursor(&raw[8..]);
        let inplace_d2 = c.u16_vec();
        let inplace_f = c.u16_vec();
        let inplace_i = c.u16_vec();
        let inplace_dp = c.u16_vec();
        let inplace_fp = c.u16_vec();

        let gm_n = c.u32() as usize;
        let mut gm_f3 = Vec::with_capacity(gm_n);
        for _ in 0..gm_n {
            let x = c.u16();
            let y = c.u16();
            let comp = c.u8() != 0;
            gm_f3.push((x, y, comp));
        }

        let brk_n = c.u32() as usize;
        let mut s21f_brk = Vec::with_capacity(brk_n);
        for _ in 0..brk_n {
            let a = c.u32();
            let b = c.u32();
            let cc = c.u16();
            let x = c.u16();
            let fl = c.u8() != 0;
            s21f_brk.push((a, b, cc, x, fl));
        }

        let bmap03 = c.bmap();
        let bmap19 = c.bmap();
        let bmap28_68 = c.bmap();

        let m2_n = c.u32() as usize;
        let mut m2_edits = Vec::with_capacity(m2_n);
        for _ in 0..m2_n {
            let t = c.u8();
            let lane = c.u16();
            let bit = c.u16();
            let s = c.u32();
            let e = c.u32();
            m2_edits.push((t, lane, bit, s, e));
        }
        assert!(c.0.is_empty(), "trailing bytes in cand629_aux");

        Self {
            inplace_d2,
            inplace_f,
            inplace_i,
            inplace_dp,
            inplace_fp,
            gm_f3,
            s21f_brk,
            bmap03,
            bmap19,
            bmap28_68,
            m2_edits,
        }
    }
}
