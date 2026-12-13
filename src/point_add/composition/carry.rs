use super::Row;
use super::super::post_pass::values::Values;
const N:u16=u16::MAX;
fn cx(a:u16,b:u16)->Row{[8,a,b,N]}
fn cc(a:u16,b:u16,t:u16)->Row{[13,a.min(b),a.max(b),t]}
fn iscc(r:Row,a:u16,b:u16,t:u16)->bool{r[0]==13 && cc(r[1],r[2],r[3])==cc(a,b,t)}

pub(super) fn hybrid(name:&str,rows:Vec<Row>,limit:usize)->Vec<Row>{
    let (carry,lo,hi,helpers):(u16,usize,usize,&[u16])=match name {
        "s23"=>(230,20_000_000,220_000_000,&[228,231,234,235,236,237,238,239,243,244,245,246,247,248]),
        "s26_sweep"=>(230,18_964_000,108_820_000,&[231]),
        _=>unreachable!()
    };
    let mut vals=Values::new(631);
    for q in 0..631 {vals.unknown(q);}
    let mut out=Vec::with_capacity(rows.len()+3*limit);
    out.extend_from_slice(&rows[..lo]);
    let mut certified=std::collections::HashSet::new();
    let mut left=limit;
    let mut copy=lo;
    let mut skip=lo;
    for i in lo..hi {
        let [k,a,b,c]=rows[i];
        if i>=skip && left>0 && k==8 && c==N && rows[i+1][0]==8 && rows[i+1][2]==carry {
            let mut h:Vec<_>=helpers.iter().copied().filter(|&q|vals.wire[q as usize]==0).take(left).collect();
            let zero=vals.wire[carry as usize]==0;
            let mut regs=Vec::new();
            let mut prev=carry;
            let sub=a==carry;
            for j in 0..h.len(){
                let p=i+3*j;
                let x=rows[p+1][1];
                let y=rows[p][2];
                if rows[p]!=cx(if sub{prev}else{x},y) || rows[p+1]!=cx(x,prev) ||
                    !iscc(rows[p+2],prev,y,x){break;}
                regs.push((prev,x,y));
                prev=x;
            }
            h.truncate(regs.len());
            if !h.is_empty(){
                let (_,x,y)=regs[0];
                if let Some(end)=(i+3*h.len()..(i+800).min(hi)).find(|&p|iscc(rows[p],carry,y,x)){
                    let stop=end+3;
                    let split=stop-3*h.len();
                    let middle=&rows[i+3*h.len()..split.max(i+3*h.len())];
                    let valid=split>=i+3*h.len() && regs.iter().enumerate().all(|(j,&(v,x,y))|{
                        let p=end-3*j;
                        iscc(rows[p],v,y,x) && rows[p+1]==cx(x,v) && rows[p+2]==cx(if sub{x}else{v},y)
                    });
                    let mut denied=[false;631];
                    for &(_,x,y) in &regs{denied[x as usize]=true;denied[y as usize]=true;}
                    denied[carry as usize]=true;denied[prev as usize]=false;
                    for &q in &h{denied[q as usize]=true;}
                    if valid && middle.iter().all(|r|{
                        let n=match r[0]{8 if r[3]==N=>2,13=>3,_=>return false};
                        r[1..=n].iter().all(|&q|!denied[q as usize])
                    }) && h.iter().all(|q|!regs.iter().any(|&(v,x,y)|*q==v||*q==x||*q==y)){
                        if certified.insert((middle.to_vec(), prev)) {assert!(restores(middle,prev));}
                        let mut seen=std::collections::HashSet::from([carry]);
                        assert!(regs.iter().all(|&(_,x,y)|seen.insert(x)&&seen.insert(y)));
                        out.extend_from_slice(&rows[copy..i]);
                        for (j,&(_,x,y)) in regs.iter().enumerate(){
                            let v=if j==0{carry}else{h[j-1]};
                            if j==0 && zero {
                                if sub {out.push(cx(x,y));}
                            } else {out.extend(if sub{[cx(x,y),cx(v,x)]}else{[cx(v,x),cx(v,y)]});}
                            out.push(cc(x,y,h[j])); if j!=0 || !zero {out.push(cx(v,h[j]));}
                        }
                        for &r in middle{
                            let mut t=r;
                            for q in &mut t[1..]{if *q==prev{*q=*h.last().unwrap();}}
                            out.push(t);
                        }
                        for (j,&(_,x,y)) in regs.iter().enumerate().rev(){
                            let v=if j==0{carry}else{h[j-1]};
                            if j!=0 || !zero {out.push(cx(v,h[j]));} out.extend([[12,h[j],65490,N],[9,x,y,65490]]);
                            if j==0 && zero {
                                if !sub {out.push(cx(x,y));}
                            } else {out.extend(if sub{[cx(v,y),cx(v,x)]}else{[cx(v,x),cx(x,y)]});}
                        }
                        copy=stop;skip=stop;left-=h.len();
                    }
                }
            }
        }
        let (target,value)=match k {
            2=>{vals.unknown(b as usize);continue},
            13=>{let t=vals.product(vals.wire[a as usize],vals.wire[b as usize]);(c,vals.sum(vals.wire[c as usize],t))},
            8 if c==N=>(b,vals.sum(vals.wire[a as usize],vals.wire[b as usize])),
            6 if b==N=>(a,vals.wire[a as usize]^1),
            12=>(a,0),
            6=>{vals.unknown(a as usize);continue},8=>{vals.unknown(b as usize);continue},
            15|16=>{for q in 0..631{vals.unknown(q);}continue},
            _=>continue
        };vals.set(target as usize,value);
    }
    out.extend_from_slice(&rows[copy..]);
    eprintln!("{name} carries {} of {limit}", limit-left);
    out
}
// A canonical XOR of atoms suffices for the ripple's carry restoration.
// AND is opaque except for equal arguments, zero, and interning equal products.
fn restores(middle: &[Row], carry: u16) -> bool {
    use std::collections::{BTreeSet, HashMap};
    type Expression = BTreeSet<usize>;
    let mut wires: Vec<Expression> = (0..631).map(|q| [q].into()).collect();
    let mut products: HashMap<(Expression, Expression),usize> = HashMap::new();
    for &[op,a,b,t] in middle {
        let (dst, term) = match op {
            8 => (b, wires[a as usize].clone()),
            13 => {
                let (x,y) = (&wires[a as usize], &wires[b as usize]);
                let term = if x == y { x.clone() } else if x.is_empty() || y.is_empty() { Expression::new() } else {
                    let pair = if x <= y { (x.clone(),y.clone()) } else { (y.clone(),x.clone()) };
                    let new_id = 631 + products.len();
                    [*products.entry(pair).or_insert(new_id)].into()
                };
                (t, term)
            }
            _ => unreachable!()
        };
        wires[dst as usize] = wires[dst as usize].symmetric_difference(&term).copied().collect();
    }
    wires[carry as usize] == [carry as usize].into()
}
