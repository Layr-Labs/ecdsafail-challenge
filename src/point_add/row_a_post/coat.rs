type Row = [u16; 4];
const N: u16 = 65535;
// Maintain an X frame across X, CX and CCX targets. Bring it back to
// identity before each measurement, control boundary or non-linear read.
pub struct Coat {
    f: [bool; 640],
    n: usize,
    pub saved: u64,
}
impl Coat {
    pub fn new() -> Self {
        Self {
            f: [false; 640],
            n: 0,
            saved: 0,
        }
    }
    fn flip(&mut self, i: usize) {
        if self.f[i] {
            self.n -= 1
        } else {
            self.n += 1
        }
        self.f[i] = !self.f[i]
    }
    fn flush(&mut self, i: usize, out: &mut Vec<Row>) {
        if self.f[i] {
            self.flip(i);
            out.push([6, i as u16, N, N])
        }
    }
    fn end(&mut self, span: &[Row], start: usize, out: &mut Vec<Row>) {
        if self.n > 0 {
            for j in 0..640 {
                self.flush(j, out);
            }
        }
        if out.len() - start >= span.len() {
            out.truncate(start);
            out.extend_from_slice(span)
        } else {
            self.saved += (span.len() + start - out.len()) as u64;
        }
    }
    pub fn block(&mut self, rows: &[Row], out: &mut Vec<Row>) {
        out.clear();
        let (mut prev, mut mark) = (0, 0);
        for (pos, &r) in rows.iter().enumerate() {
            let [k, x, y, z] = r;
            let a = x as usize;
            let b = y as usize;
            match k {
                6 if y == N => {
                    self.flip(a);
                    continue;
                }
                8 if z == N => {
                    if self.f[a] {
                        self.flip(b)
                    }
                }
                7 | 8 | 12 => self.flush(a, out),
                9 | 13 => {
                    self.flush(a, out);
                    self.flush(b, out);
                }
                15 | 16 => {
                    self.end(&rows[prev..pos], mark, out);
                    prev = pos + 1;
                    mark = out.len() + 1;
                }
                1 if x >= 0xF000 => {
                    self.end(&rows[prev..pos], mark, out);
                    prev = pos + 1;
                    mark = out.len() + 1;
                }
                1..=6 | 18 => (),
                _ => panic!(),
            }
            out.push(r)
        }
        self.end(&rows[prev..], mark, out);
        assert!(out.len() <= rows.len())
    }
}
