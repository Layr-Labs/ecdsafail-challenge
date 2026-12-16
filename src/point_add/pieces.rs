//! Point replacements in the coordinates of the original vector. Each
//! unchanged range is borrowed, each changed point owns its replacement.
//! A later edit within a replacement stays attached to the same point.
use super::*;
use std::cell::Cell;

pub(super) trait Tape {
    fn len(&self) -> usize;
    fn get_op(&self, i: usize) -> Op;
    fn replace(&mut self, edits: Vec<Replace>);
}
impl Tape for Vec<Op> {
    fn len(&self) -> usize {
        Vec::len(self)
    }
    fn get_op(&self, i: usize) -> Op {
        self[i]
    }
    fn replace(&mut self, edits: Vec<Replace>) {
        splice(self, edits);
    }
}

#[derive(Clone, Copy)]
struct Piece {
    start: usize,
    end: usize,
    source: usize,
    edit: Option<usize>,
}
pub(super) struct Pieces<'a> {
    base: &'a mut Vec<Op>,
    edits: Vec<Replace>,
    pieces: Vec<Piece>,
    cache: Cell<usize>,
}
impl<'a> Pieces<'a> {
    pub(super) fn new(base: &'a mut Vec<Op>) -> Self {
        let mut x = Self {
            base,
            edits: vec![],
            pieces: vec![],
            cache: Cell::new(0),
        };
        x.index();
        x
    }
    fn index(&mut self) {
        self.cache.set(0);
        self.pieces.clear();
        let (mut source, mut start) = (0, 0);
        for (k, Replace(i, repl)) in self.edits.iter().enumerate() {
            if source < *i {
                let end = start + *i - source;
                self.pieces.push(Piece {
                    start,
                    end,
                    source,
                    edit: None,
                });
                start = end;
            }
            if !repl.is_empty() {
                let end = start + repl.len();
                self.pieces.push(Piece {
                    start,
                    end,
                    source: *i,
                    edit: Some(k),
                });
                start = end;
            }
            source = *i + 1;
        }
        if source < self.base.len() {
            self.pieces.push(Piece {
                start,
                end: start + self.base.len() - source,
                source,
                edit: None,
            });
        }
    }
    #[inline]
    fn find(&self, i: usize) -> Piece {
        let p = self.pieces[self.cache.get()];
        if i >= p.start && i < p.end {
            return p;
        }
        let k = self.pieces.partition_point(|p| p.end <= i);
        self.cache.set(k);
        self.pieces[k]
    }
    pub(super) fn finish(self) {
        splice(self.base, self.edits);
    }
}
impl Tape for Pieces<'_> {
    fn len(&self) -> usize {
        self.pieces.last().map_or(0, |p| p.end)
    }
    #[inline]
    fn get_op(&self, i: usize) -> Op {
        let p = self.find(i);
        let offset = i - p.start;
        match p.edit {
            Some(k) => self.edits[k].1[offset],
            None => self.base[p.source + offset],
        }
    }
    fn replace(&mut self, edits: Vec<Replace>) {
        if edits.is_empty() {
            return;
        }
        let mut adds = Vec::new();
        // Descending offsets keep earlier positions within the same
        // replacement valid. Piece boundaries still refer to the old tape.
        for Replace(i, gates) in edits.into_iter().rev() {
            let p = self.find(i);
            let offset = i - p.start;
            if let Some(k) = p.edit {
                self.edits[k].1.splice(offset..=offset, gates);
            } else {
                adds.push(Replace(p.source + offset, gates));
            }
        }
        self.edits.extend(adds);
        self.edits.sort_unstable_by_key(|r| r.0);
        self.index();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn dense_equivalence() {
        let gate = |i| Op {
            kind: K::X,
            q_target: QubitId(i),
            ..Op::empty()
        };
        let mut base: Vec<_> = (0..256).map(gate).collect();
        let mut reference = base.clone();
        let mut p = Pieces::new(&mut base);
        for j in 0..90 {
            let edits = || {
                (j % 7..reference.len())
                    .step_by(11)
                    .map(|i| {
                        Replace(
                            i,
                            (0..(i + j) % 3).map(|x| gate((x + i + j) as u64)).collect(),
                        )
                    })
                    .collect()
            };
            p.replace(edits());
            let mut v: Vec<Replace> = edits();
            for Replace(i, g) in v.drain(..).rev() {
                reference.splice(i..=i, g);
            }
            assert_eq!(p.len(), reference.len());
            for (i, o) in reference.iter().enumerate().rev() {
                assert_eq!(*o, p.get_op(i));
            }
        }
        p.finish();
        assert_eq!(base, reference);
    }
}
