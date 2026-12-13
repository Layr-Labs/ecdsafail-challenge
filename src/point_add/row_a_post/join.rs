// For each live target keep its latest unread CCX. We allow intervening
// toggles on that target, but no read, and no write to either old control.
type Row = [u16; 4];
const N: u16 = 65535;
const W: usize = 633;
#[derive(Default)]
pub struct Join {
    pub merged: u64,
    pub equal: u64,
    pub phase: u64,
    pub skipped: u64,
    pub limit: u64,
}
impl Join {
    pub fn block(&mut self, input: &[Row], out: &mut Vec<Row>) {
        let mut saved = [0usize; W];
        let mut writes = [0usize; W];
        let mut fence = 0;
        out.clear();
        for &r in input {
            let [k, x, y, z] = r;
            let a = x as usize;
            let b = y as usize;
            let t = z as usize;
            let now = out.len() + 1;
            match k {
                1..=5 | 18 => (),
                6 => writes[a] = now,
                7 => saved[a] = 0,
                8 => {
                    saved[a] = 0;
                    writes[b] = now;
                }
                9 => {
                    saved[a] = 0;
                    saved[b] = 0;
                }
                12 => {
                    let p = saved[a];
                    saved[a] = 0;
                    writes[a] = now;
                    if p > fence && y != N {
                        let [_, u, v, _] = out[p - 1];
                        if writes[u as usize] < p && writes[v as usize] < p {
                            out[p - 1] = [0; 4];
                            out.push(r);
                            out.push([9, u, v, y]);
                            self.phase += 1;
                            saved[u as usize] = 0;
                            saved[v as usize] = 0;
                            continue;
                        }
                    }
                }
                13 => {
                    let p = saved[t];
                    saved[t] = 0;
                    saved[a] = 0;
                    saved[b] = 0;
                    writes[t] = now;
                    if p > fence {
                        let [_, u, v, _] = out[p - 1];
                        if writes[u as usize] < p && writes[v as usize] < p {
                            let m = if u == x {
                                Some((u, v, y))
                            } else if u == y {
                                Some((u, v, x))
                            } else if v == x {
                                Some((v, u, y))
                            } else if v == y {
                                Some((v, u, x))
                            } else {
                                None
                            };
                            if let Some((common, old, new)) = m {
                                if old == new {
                                    self.equal += 1;
                                    out[p - 1] = [0; 4];
                                    continue;
                                }
                                if self.merged < self.limit {
                                    out[p - 1] = [0; 4];
                                    saved[old as usize] = 0;
                                    out.extend([
                                        [8, old, new, N],
                                        [13, common, new, z],
                                        [8, old, new, N],
                                    ]);
                                    self.merged += 1;
                                    continue;
                                } else {
                                    self.skipped += 1
                                }
                            }
                        }
                    }
                    saved[t] = now;
                }
                15 | 16 => fence = now,
                _ => panic!("unsupported kind {k}"),
            }
            out.push(r);
        }
        out.retain(|r| r[0] != 0);
    }
}
