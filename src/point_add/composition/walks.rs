use super::super::{post_pass, Row, NONE};
use super::{config, cap, columns};
use std::collections::HashMap;
const N:u16=NONE;

fn mapped(mut r:Row, map:&[u16])->Row {
    let n=super::arity(r[0]);
    for q in &mut r[1..1+n] { *q=map[*q as usize]; }
    r
}

// Same eight-lane protected set and last-writer/last-reader test as compact.cpp.
fn compact(code:&[u32], c:usize)->Vec<u32> {
    let mut reads=vec![Vec::<usize>::new();631];
    let mut writes=reads.clone();
    let mut recent=HashMap::<u32,usize>::new();
    let mut slots=Vec::<u32>::with_capacity(code.len());
    let last=|v:&mut Vec<usize>,s:&[u32]| {
        while v.last().is_some_and(|&i|s[i]==u32::MAX){v.pop();}
        v.last().copied()
    };
    for &w in code {
        let a=(w>>20) as usize; let b=((w>>10)&1023) as usize; let t=(w&1023) as usize;
        if let Some(&i)=recent.get(&w) {
            let protected=[256-c,257-c,256+c,384,385,386,630,257].contains(&t);
            if slots[i]!=u32::MAX && (!protected || i+1==slots.len()) &&
                last(&mut reads[t],&slots)<Some(i) &&
                [a,b].into_iter().all(|q|q==1023 || last(&mut writes[q],&slots)<=Some(i)) {
                slots[i]=u32::MAX;
                continue;
            }
        }
        let i=slots.len(); writes[t].push(i);
        for q in [a,b] {if q!=1023 {reads[q].push(i);}}
        recent.insert(w,i);slots.push(w);
    }
    slots.retain(|&w|w!=u32::MAX);slots
}

const WALK_OUTCOME: u16 = 65531;

struct Upper {
    anchor: u16,
    hole: u16,
    switches: &'static [(usize, u16)],
    at: usize,
    out: Vec<Row>,
}

impl Upper {
    fn move_hole(&mut self, new: u16) {
        if self.hole != new && self.hole != self.anchor && new != self.anchor {
            self.out.extend([[8, self.hole, new, N], [8, new, self.hole, N]]);
        }
        self.hole = new;
    }

    fn physical(&self, q: u16) -> u16 {
        assert_ne!(q, self.hole);
        if q == self.anchor { self.hole } else { q }
    }

    fn sync(&mut self) {
        if let Some(&(pos, new)) = self.switches.first() {
            assert!(self.at <= pos);
            if self.at == pos {
                self.move_hole(new);
                self.switches = &self.switches[1..];
            }
        }
    }

    fn emit(&mut self, mut row: Row) {
        self.sync();
        let n = super::arity(row[0]);
        for q in &mut row[1..1 + n] {
            *q = self.physical(*q);
        }
        self.out.push(row);
        self.at += 1;
    }

    fn span(&mut self, len: usize) -> u16 {
        self.sync();
        self.at += len;
        let mut end_hole = self.hole;
        while let Some(&(pos, new)) = self.switches.first() {
            if pos >= self.at { break; }
            end_hole = new;
            self.switches = &self.switches[1..];
        }
        end_hole
    }

    fn estimate(&mut self, len: usize, c: usize, m: &[usize; 631], wires: &[u16]) {
        let end_hole = self.span(len);
        self.move_hole(wires[m[256 - c]]);
        uw::narrowed_estimate(c, |w| {
            let p = |k: u32| self.physical(wires[m[k as usize]]);
            let (a, b, t) = (w >> 20, w >> 10 & 1023, p(w & 1023));
            let row = if a != 1023 { [13, p(a), p(b), t] }
                else if b != 1023 { [8, p(b), t, N] } else { [6, t, N, N] };
            self.out.push(row);
        });
        self.move_hole(end_hole);
    }

    // This oracle clears `flag` and has no reads of it. Convert its writes
    // to phase writes, then borrow the reset flag's slot as the free lane.
    fn retire(&mut self, rows: impl ExactSizeIterator<Item = Row>, flag: u16) {
        let end_hole = self.span(rows.len());
        if self.hole != flag {
            self.out.push([12, self.physical(flag), WALK_OUTCOME, N]);
            self.move_hole(flag);
            self.out.push([15, WALK_OUTCOME, N, N]);
            for [k, a, b, c] in rows {
                let p = |q| self.physical(q);
                let row = match k {
                    6 => [6, p(a), N, N],
                    8 if b == flag => [7, p(a), N, N],
                    8 => [8, p(a), p(b), N],
                    13 if c == flag => [9, p(a), p(b), N],
                    13 => [13, p(a), p(b), p(c)],
                    _ => unreachable!(),
                };
                self.out.push(row);
            }
            self.out.extend([[16, N, N, N], [4, WALK_OUTCOME, N, N]]);
        }
        self.move_hole(end_hole);
    }
}

pub fn upper(raw:&[Row],which:usize)->Vec<Row>{
    let tag=which*2;
    let anchor=[498,504][which];
    let wires=config::WIRES[tag];
    let mut tape = Upper { anchor, hole: anchor, switches: config::SWITCHES[which],
        at: 0, out: Vec::with_capacity(config::UPPER_LEN[which]) };
    for &r in config::PRE[tag]{tape.emit(r);}
    let mut ports=columns::Ports::handover();
    for c in 65..=127{
        let m=ports.canonical_map();
        let mut words=Vec::new();
        columns::canonical_column(c,|w|{
            let tr=|q:u32|if q==1023{q}else{m[q as usize] as u32};
            words.push(tr(w>>20)<<20 | tr(w>>10&1023)<<10 | tr(w&1023));
        });
        let mut start=0;
        for (stage, &end) in config::MARKS[c-65].iter().enumerate(){
            let code = compact(&words[start..end],c);
            let rows = code.into_iter().map(|w| {
                let a=(w>>20) as usize;let b=((w>>10)&1023) as usize;
                let t=wires[(w&1023) as usize];
                if a!=1023{[13,wires[a],wires[b],t]}else if b!=1023{[8,wires[b],t,N]}else{[6,t,N,N]}
            });
            match (c < 127, stage) {
                (true, 2) if c <= 96 => tape.estimate(rows.len(), c, &m, wires),
                (true, 6) => tape.retire(rows, wires[m[385]]), // quotient witness
                (true, 9) => tape.retire(rows, wires[m[630]]), // general dispatch
                _ => rows.for_each(|r| tape.emit(r)),
            }
            start=end;
        }
        assert_eq!(start,words.len());ports.advance();
    }
    for &r in config::POST[tag]{tape.emit(r);}
    for (i,&r) in raw.iter().enumerate(){
        if i>=config::FCORE[which] || matches!(r[0],15|16){tape.emit(r);}
    }
    assert!(tape.switches.is_empty());tape.out
}

pub fn adjoint(raw:&[Row],forward:&[Row],which:usize)->Vec<Row>{
    let tag=which*2+1;
    let mut out=Vec::with_capacity(forward.len()+65536);
    out.extend_from_slice(&raw[..381]);out.extend_from_slice(config::PRE[tag]);
    for &r in forward[..config::FCORE[which]].iter().rev(){
        if !matches!(r[0],15|16){out.push(mapped(r,config::WIRES[tag]));}
    }
    out.extend_from_slice(config::POST[tag]);
    for &r in &raw[381..]{
        match r[0]{3|4|5|15|16=>out.push(r),12=>out.push([12,config::CLEAN[which],r[2],r[3]]),_=>()}
    }
    for &(a,b) in config::FIX[which]{out.extend([[8,a,b,N],[8,b,a,N],[8,a,b,N]]);}
    out
}

pub fn front(which:usize,capped:bool)->Vec<Row>{
    let mut body=cap::generate(which,capped);
    let len=body.len();
    let n=super::super::peephole(&mut body,len);
    let n=super::super::neg_controls(&mut body,n);
    let n=super::super::peephole(&mut body,n); body.truncate(n);
    if capped{
        use post_pass::Step::*;
        let mut out=Vec::with_capacity(n);
        for chunk in body.chunks(4_000_000){
            out.extend(post_pass::run_chunk(post_pass::cap_rgp(chunk.to_vec()),&[Schn,Swp,Gm,Q23,Gm2,Q23b]));
        }
        body=out;
    }
    let mut out=Vec::with_capacity(body.len()+4096);
    let helper=[596,604][which];
    let pair=[[12,helper,65534,N],[4,65534,N,N]];
    if !capped{
        if which==0{for _ in 0..126{out.extend(pair);}}
        else{
            out.extend([[16,N,N,N],[3,768,N,N],[15,768,N,N],[8,507,614,N],[8,614,507,N],[16,N,N,N],[3,768,N,N],[15,768,N,N]]);
            out.extend(pair);out.extend(pair);
        }
    }
    for r in body{out.push(mapped(r,config::CAP_MAP[which]));}
    if !capped && which==0{out.extend(pair);out.extend(pair);}
    out.extend_from_slice(config::CAP_POST[which*2+usize::from(capped)]);
    out
}

use super::super::upperwalk_forward631 as uw;

// Generate the inverse in canonical walk coordinates and lower it through the
// same midpoint and capped-return adapters as the donor adjoint.
pub(super) fn replace_early_adjoint(rows: Vec<Row>, which: usize) -> Vec<Row> {
    let f = which * 2;
    let r = f + 1;
    let map = config::WIRES[r];

    let prefix = 381;
    assert!(rows[..prefix].chunks_exact(3).all(|r| [r[0][0], r[1][0], r[2][0]] == [15, 7, 16]));
    let end = prefix + rows[prefix..].iter().take_while(|r| matches!(r[0], 6 | 8 | 13)).count();
    assert!(end - prefix > 100_000_000);
    let legacy = &rows[end..];
    const RETIRE: usize = 61 + 62;
    const SCRATCH: u16 = 65530;
    assert_eq!([legacy[0][0], legacy[0][1], legacy[0][3]], [12, config::CLEAN[which], N]);
    let first = legacy[0][2];
    assert_eq!(legacy[1], [15, first, N, N]);
    let dead = legacy[2][2];
    for pair in legacy[2..2 * RETIRE].chunks_exact(2) {
        assert_eq!(pair, [[12, config::CLEAN[which], dead, N], [4, dead, N, N]]);
    }
    assert_ne!(first, dead);
    assert_ne!(first, SCRATCH);
    assert_ne!(dead, SCRATCH);
    let mut out = Vec::with_capacity(rows.len());
    out.extend_from_slice(&rows[..prefix]);
    out.extend_from_slice(config::PRE[r]);
    out.extend(config::POST[f].iter().rev().map(|&row| mapped(row, map)));
    let mut ports = uw::Ports::handover();
    let columns: Vec<_> = (65..=127).map(|c| {
        let map = ports.canonical_map();
        ports.advance();
        (c, map)
    }).collect();
    let pins = config::WIRES[f];
    let mut code = Vec::new();
    for (c, canonical) in columns.into_iter().rev() {
        uw::native_column(c, true, |w| code.push(w));
        let wire = |q: u32| map[pins[canonical[q as usize]] as usize];
        let lower = |w: u32| {
            if w & uw::PHASE_CZ != 0 {
                return [9, wire(w >> 10 & 1023), wire(w & 1023), N];
            }
            let (a, b, t) = (w >> 20, w >> 10 & 1023, wire(w & 1023));
            if a != 1023 {
                [13, wire(a), wire(b), t]
            } else if b != 1023 {
                [8, wire(b), t, N]
            } else {
                [6, t, N, N]
            }
        };
        for w in code.drain(..).rev() {
            if w & (1 << 30) == 0 {
                out.push(lower(w));
            } else if w & 1024 != 0 {
                let bit = if c == 126 { first } else { SCRATCH };
                out.extend([[12, wire(w & 1023), bit, N], [15, bit, N, N]]);
            } else {
                out.push([16, N, N, N]);
            }
        }
        if c <= 125 {
            let bit = SCRATCH;
            out.push([12, wire(uw::UNIT_FLAG as u32), bit, N]);
            out.push([15, bit, N, N]);
            uw::unit_phase(c, |w| out.push(lower(w)));
            out.push([16, N, N, N]);
        }
    }
    out.push([4, SCRATCH, N, N]);
    out.extend(config::PRE[f].iter().rev().map(|&row| mapped(row, map)));
    out.extend_from_slice(config::POST[r]);
    out.extend([legacy[1], [4, dead, N, N]]);
    out.extend_from_slice(&legacy[2 * RETIRE..]);
    out
}
