// Relation between two opposed CNOTs and a free relabel. The first target
// must not be touched and the first source must not be written in between.
type Row = [u16; 4];
const N: u16 = 65535;
const W: usize = 633;
pub struct Spin {
    pub hits: u64,
    pub fix: u64,
    pub skipped: u64,
    map: [u16; W],
    inv: [u16; W],
    last: [usize; W],
    write: [usize; W],
    swaps: Vec<usize>,
}
impl Spin {
    pub fn new() -> Self {
        Self {
            hits: 0,
            fix: 0,
            skipped: 0,
            map: std::array::from_fn(|i| i as u16),
            inv: std::array::from_fn(|i| i as u16),
            last: [0; W],
            write: [0; W],
            swaps: vec![],
        }
    }
    fn exchange(&mut self, i: usize, j: usize) {
        self.inv.swap(self.map[i] as usize, self.map[j] as usize);
        self.map.swap(i, j)
    }
    fn flush(&mut self, out: &mut Vec<Row>, src: &[Row], entry: usize) {
        if self.swaps.is_empty() {
            return;
        }
        let saved = self.swaps.len() / 2;
        let mut fix = 0;
        for k in 0..self.swaps.len() {
            let i = self.swaps[k];
            let j = self.map[i] as usize;
            if i == j {
                continue;
            }
            let a = i as u16;
            let b = j as u16;
            out.extend([[8, a, b, N], [8, b, a, N], [8, a, b, N]]);
            fix += 3;
            self.exchange(i, self.inv[i] as usize);
        }
        if saved <= fix {
            self.skipped += saved as u64;
            out.truncate(entry);
            out.extend_from_slice(src);
        } else {
            self.hits += saved as u64;
            self.fix += fix as u64;
        }
        self.swaps.clear();
    }
    pub fn block(&mut self, src: &[Row], out: &mut Vec<Row>) {
        out.clear();
        self.last.fill(0);
        self.write.fill(0);
        let mut base = 0;
        let mut entry = 0;
        for (k, &r) in src.iter().enumerate() {
            let mut g = r;
            if matches!(r[0], 1 | 2 | 15 | 16 | 18) {
                self.flush(out, &src[base..k], entry);
                out.push(r);
                entry = out.len();
                base = k + 1;
                continue;
            }
            let n = match r[0] {
                6 | 7 | 12 => 1,
                8 | 9 => 2,
                13 => 3,
                _ => 0,
            };
            if n == 0 {
                out.push(r);
                continue;
            }
            let a = r[1] as usize;
            if r[0] == 8 && r[3] == N && self.last[a] > entry {
                let j = self.last[a] - 1;
                let b = r[2] as usize;
                if self.write[b] <= j && out[j] == [8, self.map[b], self.map[a], N] {
                    out[j][0] = 0;
                    out.push([8, self.map[a], self.map[b], N]);
                    self.swaps.push(a);
                    self.swaps.push(b);
                    self.exchange(a, b);
                    // No subsequent pair may move either one through this position.
                    self.last[a] = 0;
                    self.last[b] = 0;
                    self.write[a] = out.len();
                    self.write[b] = out.len();
                    continue;
                }
            }
            let pos = out.len() + 1;
            for j in 1..=n {
                self.last[r[j] as usize] = pos;
                g[j] = self.map[r[j] as usize];
            }
            if !matches!(r[0], 7 | 9) {
                self.write[r[n] as usize] = pos;
            }
            out.push(g);
        }
        self.flush(out, &src[base..], entry);
        out.retain(|g| g[0] != 0);
        assert!(out.len() <= src.len());
    }
}
