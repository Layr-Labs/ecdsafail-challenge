use super::Row;

const N: u16 = u16::MAX;
const A: [u16; 57] = [
    13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
    513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,531,
    533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,
];
const D: [u16; 57] = [
    0,1,2,3,4,5,6,617,618,619,620,621,622,552,553,554,555,556,557,558,559,
    560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,
    578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,
];
const FLAG: u16 = 596;
const CARRY: u16 = 597;
const HELP: [u16; 12] = [602,603,604,605,606,607,608,623,624,625,626,627];

fn x(a: u16) -> Row { [6,a,N,N] }
fn cx(a: u16, b: u16) -> Row { [8,a,b,N] }
fn cc(a: u16, b: u16, t: u16) -> Row { [13,a.min(b),a.max(b),t] }

// Reduced ripple with carry-in CARRY XOR D[0].
fn step(s: usize) -> Vec<Row> {
    let a = &A[s..];
    let d = &D[..a.len()];
    let mut up = vec![cx(d[0],a[0]),cc(a[0],CARRY,d[0])];
    let mut down = vec![[cc(a[0],CARRY,d[0]),cx(CARRY,a[0]),cx(d[0],a[0])]];
    let i = a.len() - 2;
    for j in 1..i {
        up.extend([cx(d[j],a[j]),cx(d[j],d[j-1]),cc(a[j],d[j-1],d[j])]);
        down.push([cc(a[j],d[j-1],d[j]),cx(d[j],d[j-1]),cx(d[j-1],a[j])]);
    }
    up.extend([cx(d[i],a[i]),cx(d[i],d[i-1]),cx(d[i],a[i+1]),cx(d[i+1],a[i+1]),
               cc(a[i],d[i-1],a[i+1]),cx(d[i],d[i-1]),cx(d[i-1],a[i])]);
    up.extend(down.into_iter().rev().flatten());
    up
}

fn predicate(mut controls: Vec<u16>) -> Vec<Row> {
    let mut pre = Vec::new();
    for &q in &HELP[..11] {
        pre.push(cc(controls[0],controls[1],q));
        controls.splice(..2,[q]);
    }
    let mut out = pre.clone();
    super::super::vm::Vm::new(&mut |r| {
        out.push(if r[0]==13 {cc(r[1],r[2],r[3])} else {r});
    },0).mcx_kg(&controls,FLAG,HELP[11]);
    for [_,a,b,t] in pre.into_iter().rev() {
        out.extend([[12,t,65490,N],[9,a,b,65490]]);
    }
    out
}

fn fan(j: usize, k: usize) -> impl Iterator<Item = Row> {
    (0..15).filter(move |i| (j ^ k) & (1 << i) != 0).map(|i| cx(FLAG,497+i))
}

pub(super) fn ip(rows: Vec<Row>) -> Vec<Row> {
    let marks: Vec<_> = rows.iter().enumerate().filter_map(|(i,&r)|
        (r == cc(41,551,FLAG)).then_some(i)).collect();
    if super::super::rb631::sp_on() && marks.len() != 65536 {
        return rows;
    }
    assert_eq!(marks.len(), 65536);
    assert!(marks.chunks_exact(2).all(|p| p[1] - p[0] == 58));
    let v: Vec<_> = marks.into_iter().step_by(2).collect();
    let mut scope = vec![768];
    let mut reset = [false; HELP.len()];
    for &[op,a,b,c] in &rows[..v[1]] {
        match op {
            15 => scope.push(a),
            16 => { scope.pop().unwrap(); }
            3..=5 => { assert_ne!(a,768); }
            _ => {}
        }
        let t = match op { 13 => c, 2 => b, 6 | 12 => a, 8 => b, _ => N };
        if let Some(i) = HELP.iter().position(|&q| q == t) {
            reset[i] = op == 12 && scope == [768];
        }
    }
    assert!(scope == [768] && reset.into_iter().all(|x| x));
    let old = &rows[v[1]..v[1]+116];
    let mut controls = A[26..].to_vec();
    controls.sort_unstable();
    let guard = predicate(controls);
    let add: Vec<_> = (0..16).map(step).collect();
    let sub: Vec<Vec<_>> = add.iter().map(|r| r.iter().rev().copied().collect()).collect();
    let mut bias = vec![false; v.len()];
    for j in 1..v.len()-1 {
        let gates = &rows[v[j]..v[j+1]];
        assert_eq!(&gates[..116], old);
        let f: Vec<_> = fan(j,j+1).collect();
        assert_eq!(&gates[116..116+f.len()], f);
        let rest = &gates[116+f.len()..];
        bias[j+1] = bias[j] ^ rest.contains(&x(A[56]));
        assert!(rest.iter().filter(|&&r| r != x(A[56]) && r != x(D[56])).eq(&add[0]));
        if rest.contains(&x(D[56])) { assert!(matches!(j,10508 | 16383), "{j}"); }
    }

    // Preserve the scope transition, the graded-frame switch and the exceptional slope flip.
    let mut out = Vec::with_capacity(rows.len());
    let mut copied = 0;
    for (lo,hi) in [(0usize,10508),(10508,16383),(16383,32767)] {
        let mut base = lo + 1;
        while base < hi {
            let log = base.trailing_zeros().min((hi-base).ilog2());
            let size = 1 << log;
            if size >= 8 {
                let end = base + size;
                let start = v[base];
                let stop = v[end];
                let gray = |k: usize| base + ((k ^ (k >> 1)).reverse_bits() >> (usize::BITS - log));
                out.extend_from_slice(&rows[copied..start]);
                for i in 0..size {
                    let j = gray(i);
                    let k = if i+1 == size { end } else { gray(i+1) };
                    out.extend_from_slice(&guard);
                    out.extend(fan(j,k));
                    if bias[j] != bias[k] { out.push(x(A[56])); }
                    let delta = k.abs_diff(j);
                    if !delta.is_power_of_two() {
                        assert_eq!(k-j, size-1);
                        out.extend_from_slice(&sub[0]);
                        out.extend_from_slice(&add[log as usize]);
                    } else {
                        out.extend_from_slice(&(if k > j { &add } else { &sub })[delta.ilog2() as usize]);
                    }
                }
                copied = stop;
            }
            base += size;
        }
    }
    out.extend_from_slice(&rows[copied..]);
    out
}
