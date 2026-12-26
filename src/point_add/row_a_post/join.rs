// For each live target keep up to K_SLOTS latest unread CCXs. We allow intervening
// toggles on that target, but no read, and no write to either old control.
type Row = [u16; 4];
const N: u16 = 65535;
const W: usize = 633;
const K_SLOTS: usize = 4;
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
        let mut saved = [[0usize; K_SLOTS]; W];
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
                1 if x >= 0xF000 => fence = now,
                1..=5 | 18 => (),
                6 => writes[a] = now,
                7 => saved[a] = [0; K_SLOTS],
                8 => {
                    saved[a] = [0; K_SLOTS];
                    writes[b] = now;
                }
                9 => {
                    saved[a] = [0; K_SLOTS];
                    saved[b] = [0; K_SLOTS];
                }
                12 => {
                    let slots = saved[a];
                    saved[a] = [0; K_SLOTS];
                    writes[a] = now;
                    if y != N {
                        let mut czs = [[0u16; 4]; K_SLOTS];
                        let mut n_cz = 0usize;
                        for p in slots {
                            if p > fence {
                                let [_, u, v, _] = out[p - 1];
                                if writes[u as usize] < p && writes[v as usize] < p {
                                    out[p - 1] = [0; 4];
                                    czs[n_cz] = [9, u, v, y];
                                    n_cz += 1;
                                    self.phase += 1;
                                    saved[u as usize] = [0; K_SLOTS];
                                    saved[v as usize] = [0; K_SLOTS];
                                }
                            }
                        }
                        if n_cz > 0 {
                            out.push(r);
                            out.extend_from_slice(&czs[..n_cz]);
                            continue;
                        }
                    }
                }
                13 => {
                    let mut slots = saved[t];
                    saved[a] = [0; K_SLOTS];
                    saved[b] = [0; K_SLOTS];
                    writes[t] = now;
                    let mut matched = false;
                    // Pass 1: exact cancellation (-2 CCX, -2 ops) across all live slots on `t`.
                    for si in 0..K_SLOTS {
                        let p = slots[si];
                        if p <= fence {
                            slots[si] = 0;
                            continue;
                        }
                        let [_, u, v, _] = out[p - 1];
                        if writes[u as usize] >= p || writes[v as usize] >= p {
                            slots[si] = 0;
                            continue;
                        }
                        if (u == x && v == y) || (u == y && v == x) {
                            self.equal += 1;
                            out[p - 1] = [0; 4];
                            slots[si] = 0;
                            matched = true;
                            break;
                        }
                    }
                    if matched {
                        saved[t] = slots;
                        continue;
                    }
                    // Pass 2: shared-control merge (-1 CCX, +1 op) across all live slots on `t`.
                    if self.merged < self.limit {
                        for si in 0..K_SLOTS {
                            let p = slots[si];
                            if p == 0 { continue; }
                            let [_, u, v, _] = out[p - 1];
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
                                out[p - 1] = [0; 4];
                                slots[si] = 0;
                                saved[t] = slots;
                                saved[old as usize] = [0; K_SLOTS];
                                out.extend([
                                    [8, old, new, N],
                                    [13, common, new, z],
                                    [8, old, new, N],
                                ]);
                                self.merged += 1;
                                matched = true;
                                break;
                            }
                        }
                        if matched {
                            continue;
                        }
                    } else {
                        for si in 0..K_SLOTS {
                            let p = slots[si];
                            if p == 0 { continue; }
                            let [_, u, v, _] = out[p - 1];
                            if u == x || u == y || v == x || v == y {
                                self.skipped += 1;
                                break;
                            }
                        }
                    }
                    let mut pushed = false;
                    for si in 0..K_SLOTS {
                        if slots[si] == 0 {
                            slots[si] = now;
                            pushed = true;
                            break;
                        }
                    }
                    if !pushed {
                        let mut min_i = 0;
                        for si in 1..K_SLOTS {
                            if slots[si] < slots[min_i] { min_i = si; }
                        }
                        slots[min_i] = now;
                    }
                    saved[t] = slots;
                }
                15 | 16 => fence = now,
                _ => panic!("unsupported kind {k}"),
            }
            out.push(r);
        }
        out.retain(|r| r[0] != 0);
    }
}
