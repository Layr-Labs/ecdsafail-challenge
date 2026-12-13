use super::Row;
use super::super::post_pass::values::Values;

pub(super) fn folds(rows: Vec<Row>, begin:usize, end:usize, limit:usize)->Vec<Row>{
    let nil=u16::MAX;
    let mut v=Values::new(631);
    for q in 0..631 {v.unknown(q);}
    v.enter();
    let mut out=Vec::with_capacity(rows.len()+limit);
    let mut count=0;
    for (i,r) in rows.into_iter().enumerate() {
        let [op,a,b,c]=r;
        match op {
            2=>v.unknown(b as usize),
            6 if b==nil=>v.set(a as usize,v.wire[a as usize]^1),
            6=>v.unknown(a as usize),
            8 if c==nil=>{let x=v.sum(v.wire[a as usize],v.wire[b as usize]);v.set(b as usize,x);},
            8=>v.unknown(b as usize),
            13=>{
                let product=v.product(v.wire[a as usize],v.wire[b as usize]);
                let prior=v.wire[c as usize];
                let sum=v.sum(prior,product);
                v.set(c as usize,sum);
                if (begin..end).contains(&i) && count<limit && prior==product && product>1 && a!=c && b!=c {
                    out.extend([[12,c,65490,nil],[9,a,b,65490]]);
                    count+=1;
                    continue;
                }
            }
            12=>v.set(a as usize,0),
            15=>v.enter(),
            16=>v.leave(),
            _=>{}
        }
        out.push(r);
    }
    eprintln!("certified AND clears {count}");
    out
}
