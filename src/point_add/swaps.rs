// Generated post-routing schedule, all substitutions use the incoming physical operands.
const Q:u16=629;
const C:u16=65535;
const N:u16=u16::MAX;
const SPARE:u16=64890;
use super::{Row,post_pass::values::Values};
pub(super) struct Tracker{v:Values,owner:Vec<u16>}
impl Tracker {pub(super) fn finish(&self){self.v.finish();}}
pub(super) fn start()->Tracker{Tracker{v:Values::new(Q as usize+C as usize),owner:vec![N;1<<20]}}
#[allow(unused_variables)]
pub(super) fn step(st:&mut Tracker,r:Row,send:&mut impl FnMut(Row))->usize{
    let Tracker{v,owner}=st;
    let bucket=|z:u64| (z as usize>>1)&1048575;
    let [k,a,b,t]=r;
    let (i,j,h)=(a as usize,b as usize,t as usize);
    let ci=|b:u16| b as usize + Q as usize;
    let m=SPARE;
    assert!(a!=m && b!=m && t!=m);
    match k {
        1|7|9=>{},
        2=>v.unknown(j),
        18=>if b<C {v.unknown(ci(b))},
        3..=5=>if a<C {
            if b==N {let u=match k {3=>v.wire[ci(a)]^1,4=>0,_=>1};v.set(ci(a),u)}
            else {v.unknown(ci(a))}
        },
        6=>if b==N {v.set(i,v.wire[i]^1)}
           else if b<C {let u=v.sum(v.wire[i],v.wire[ci(b)]); v.set(i,u)}
           else {v.unknown(i)},
        8=>if t==N || t<C {
            let x=v.wire[i];
            let p=if t==N {x} else {v.product(x,v.wire[ci(t)])};
            let u=v.sum(v.wire[j],p);v.set(j,u);
        } else {v.unknown(j)},
        12=>{v.set(i,0);if b<C {v.unknown(ci(b));}},
        13=>{
            let (x,y)=(v.wire[i],v.wire[j]);
            let p=v.product(x,y);
            let after=v.sum(p,v.wire[h]);
            let diff=v.sum(x,y);
            let class=|id| {
                let d=owner[bucket(id)];
                if d==N || id<2 {return None;}
                let e=id^v.wire[ci(d)];
                if e<=1 {Some((d,e!=0))} else {None}
            };
            let decision=if p==0 {
                
                1
            } else if p==1 {
                send([6,t,N,N]);
                2
            } else if p==x {
                send([8,a,t,N]);
                3
            } else if p==y {
                send([8,b,t,N]);
                4
            } else if let Some((u,n))=v.alias(p,t) {
                if u<Q {send([8,u,t,N]);} else {send([6,t,u-Q,N]);}
                if n {send([6,t,N,N]);}
                5
            } else if let Some((d,n))=class(x) {
                if n {send([8,b,t,N]);}
                send([8,b,t,d]);
                6
            } else if let Some((d,n))=class(y) {
                if n {send([8,a,t,N]);}
                send([8,a,t,d]);
                7
            } else if let Some((d,n))=class(diff) {
                if !n {send([8,a,t,N]);}
                send([8,a,t,d]);
                8
            } else if after==0 {
                send([12,t,m,N]);
                send([9,a,b,m]);
                send([4,m,N,N]);
                9
            } else if after==1 {
                send([6,t,N,N]);
                send([12,t,m,N]);
                send([9,a,b,m]);
                send([4,m,N,N]);
                send([6,t,N,N]);
                10
            } else if (after^x)<2 {
                send([8,a,t,N]);
                if after!=x {send([6,t,N,N]);}
                send([12,t,m,N]);
                send([9,a,b,m]);
                send([4,m,N,N]);
                send([8,a,t,N]);
                if after!=x {send([6,t,N,N]);}
                11
            } else if (after^y)<2 {
                send([8,b,t,N]);
                if after!=y {send([6,t,N,N]);}
                send([12,t,m,N]);
                send([9,a,b,m]);
                send([4,m,N,N]);
                send([8,b,t,N]);
                if after!=y {send([6,t,N,N]);}
                12
            } else if let Some((u,n))=v.alias(after,t) {
                if u<Q {send([8,u,t,N]);} else {send([6,t,u-Q,N]);}
                if n {send([6,t,N,N]);}
                send([12,t,m,N]);
                send([9,a,b,m]);
                send([4,m,N,N]);
                if u<Q {send([8,u,t,N]);} else {send([6,t,u-Q,N]);}
                if n {send([6,t,N,N]);}
                13
            } else if let Some((d,n))=class(after) {
                send([6,t,d,N]);
                if n {send([6,t,N,N]);}
                send([12,t,m,N]);
                send([9,a,b,m]);
                send([4,m,N,N]);
                send([6,t,d,N]);
                if n {send([6,t,N,N]);}
                14
            } else {send(r);0};
            v.set(h,after);
            return decision;
        },
        15=>v.enter(),
        16=>v.leave(),
        _=>panic!("unexpected row"),
    }
    let bit=match k {3..=5=>a,12|18=>b,_=>N};
    if bit<C && v.wire[ci(bit)]>1 {owner[bucket(v.wire[ci(bit)])]=bit;}
    send(r);0
}
