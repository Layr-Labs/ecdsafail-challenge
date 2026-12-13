use super::Row;
use super::super::vm::Vm;

fn add(a: &[u16], b: &[u16], out: &mut Vec<Row>) {
    let mut src = a.to_vec();
    let pad: Vec<u16> = (0..(b.len()-a.len()) as u16).collect();
    src.extend(&pad);
    let mut sink = |r| out.push(r);
    let mut vm = Vm::new(&mut sink, 0);
    vm.zero_add(&src,b,0,-1,-1);
    if !pad.is_empty() { vm.zero_sub(&pad,&b[a.len()..],0,-1,-1); }
}

fn scale(word: &[u16], h: usize, out: &mut Vec<Row>) {
    for i in (0..word.len()-h).step_by(h).rev() {
        let b=&word[i+h..];
        add(&word[i..i+h.min(b.len())], b, out);
    }
}

pub(super) fn rewind(rows: Vec<Row>) -> Vec<Row> {
    let marks: Vec<_> = rows.iter().enumerate().filter_map(|(i,&r)|
        (r==[8,256,273,65535]).then_some(i)).collect();
    assert_eq!(marks.len(),3072);
    let marks=&marks[1024..2048];
    let a:Vec<_>=(269..290).chain(129..167).collect();
    let s:Vec<_>=(256..269).chain(167..213).collect();
    let label=|q| matches!(q,249..=255|498|504..=506|512|622|623);
    let mut out=Vec::with_capacity(rows.len());
    let mut copied=0;
    for (mut j,end) in [(2usize,254usize),(256,766),(768,938)] {
        while (end-j)/2>=9 {
            let h=(((end-j)/2-1).ilog2()) as usize;
            let n=1+(1<<h);
            let first=marks[j];
            let last=marks[j+2*n];
            out.extend_from_slice(&rows[copied..first]);
            let mut mul=Vec::new();
            scale(&a,h,&mut mul);
            scale(&s,h,&mut mul);
            let mut shear=Vec::new();
            add(&s[..59-h-4],&a[h+4..],&mut shear);
            out.extend(shear.iter().rev());
            out.extend(mul.iter().rev());
            for &r in &rows[first..marks[j+2]] {
                if !label(r[1]) {out.push(r);}
            }
            out.extend(&mul);
            out.extend(shear.iter().rev());
            for &r in &rows[first..last] {
                if label(r[1]) {assert!(r[0]==8 && label(r[2]));out.push(r);}
            }
            copied=last;
            j+=2*n;
        }
    }
    out.extend_from_slice(&rows[copied..]);
    out
}
