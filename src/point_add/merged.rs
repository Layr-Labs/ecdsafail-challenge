// Exact post-router composition. Scratch bits: shorten 65532, slack 65533, swaps 64890.
use std::collections::VecDeque;
use super::{Row,shorten,slack,swaps,peephole};
const ORDER:u8=2;
const BOUNDS:&[u64]=&[211264436,285939287,345985149,477657842,610300450,707902102,947037735,947059048,1201192017,1432400690,1465883097,1510032381,1699780223,1787879055,1856371220,2095360695,2095384127,2335809101,2430801248,2539766590,2564127051,2564130974,2673356234,2714242401,2945724233,2971688611];
fn peep<F:FnMut(Row)>(h:&mut peephole::Pass,tail:&mut VecDeque<Row>,sink:&mut F,r:Row){
    tail.push_back(r);
    if tail.len()>96 {h.push(tail.pop_front().unwrap(),sink);}
}
pub struct Chain<'a,F:FnMut(Row)> {
    p:shorten::Pass,s:slack::Planner,v:swaps::Tracker,h:Option<peephole::Pass>,
    tail:VecDeque<Row>,sink:&'a mut F,incoming:u64,bound_idx:usize,
}
impl<'a,F:FnMut(Row)> Chain<'a,F> {
    pub fn new(sink:&'a mut F)->Self {
        Self{p:shorten::Pass::new(),s:slack::Planner::new(),v:swaps::start(),
            h:Some(peephole::Pass::new()),tail:VecDeque::with_capacity(97),sink,incoming:0,bound_idx:0}
    }
    pub fn push(&mut self,r:Row){
        if ORDER==1 && self.bound_idx<BOUNDS.len() && BOUNDS[self.bound_idx]==self.incoming {
            self.bound_idx+=1;
            let (s,p,v,h,tail,sink)=(&mut self.s,&mut self.p,&mut self.v,self.h.as_mut().unwrap(),&mut self.tail,&mut self.sink);
            s.flush(&mut |r|p.push(r,&mut |r|{swaps::step(v,r,&mut |r|peep(h,tail,sink,r));}));
        }
        self.incoming+=1;
        let (p,s,v,h,tail,sink)=(&mut self.p,&mut self.s,&mut self.v,self.h.as_mut().unwrap(),&mut self.tail,&mut self.sink);
        match ORDER {
            0=>p.push(r,&mut |r|s.feed(r,&mut |r|{swaps::step(v,r,&mut |r|peep(h,tail,sink,r));})),
            1=>s.feed(r,&mut |r|p.push(r,&mut |r|{swaps::step(v,r,&mut |r|peep(h,tail,sink,r));})),
            2=>p.push(r,&mut |r|{swaps::step(v,r,&mut |r|s.feed(r,&mut |r|peep(h,tail,sink,r)));}),
            _=>unreachable!(),
        }
    }
    pub fn finish(mut self){
        let (p,s,v,h,tail,sink)=(&mut self.p,&mut self.s,&mut self.v,self.h.as_mut().unwrap(),&mut self.tail,&mut self.sink);
        match ORDER {
            0=>{
                p.flush(&mut |r|s.feed(r,&mut |r|{swaps::step(v,r,&mut |r|peep(h,tail,sink,r));}));
                s.finish(&mut |r|{swaps::step(v,r,&mut |r|peep(h,tail,sink,r));});
            },
            1=>{
                s.finish(&mut |r|p.push(r,&mut |r|{swaps::step(v,r,&mut |r|peep(h,tail,sink,r));}));
                p.flush(&mut |r|{swaps::step(v,r,&mut |r|peep(h,tail,sink,r));});
            },
            2=>{
                p.flush(&mut |r|{swaps::step(v,r,&mut |r|s.feed(r,&mut |r|peep(h,tail,sink,r)));});
                s.finish(&mut |r|peep(h,tail,sink,r));
            },
            _=>unreachable!(),
        }
        v.finish();
        self.h.take().unwrap().finish(self.sink);
        assert_eq!(self.tail.len(),96);
        for r in self.tail {(self.sink)(r);}
    }
}
