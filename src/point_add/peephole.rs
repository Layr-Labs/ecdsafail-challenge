// Exact finite-window pass over the 629-slot physical Row stream.
use super::Row;
const N:u16=u16::MAX;
fn same(a:Row,b:Row)->bool {
    a==b || (a[0]==13 && b[0]==13 && a[1]==b[2] && a[2]==b[1] && a[3]==b[3])
}
fn cx(a:u16,t:u16)->Row {[8,a,t,N]}
pub(super) struct Pass {
    seen:u64,
    output:u64,
    buf:Vec<Row>,
}
impl Pass {
    pub(super) fn new()->Self {
        Self{seen:0,output:0,buf:Vec::with_capacity(262_144)}
    }
    pub(super) fn push(&mut self,r:Row,sink:&mut impl FnMut(Row)) {
        self.buf.push(r);
        self.seen+=1;
        if self.buf.len()==262_144 {self.flush(sink);}
    }
    fn flush(&mut self,sink:&mut impl FnMut(Row)) {
        let first=self.seen-self.buf.len() as u64;
        let mut stack:Vec<Row>=Vec::with_capacity(self.buf.len());
        for (index,&r) in self.buf.iter().enumerate() {
            let k=r[0];
            if (k==6 || k==8 || k==13) && !stack.is_empty() && same(r,*stack.last().unwrap()) {
                stack.pop();
            } else {stack.push(r);}
        }
        let mut pending=[-1i32;629];
        let mut written=[-1i32;629];
        let mut last_frame=-1i32;
        let mut out:Vec<Row>=Vec::with_capacity(stack.len()+4096);
        for r in stack {
            let [k,mut a,mut b,t]=r;
            let i=out.len() as i32;
            match k {
                15|16=>{last_frame=i;}
                6=>{pending[a as usize]=-1;written[a as usize]=i;}
                7=>{pending[a as usize]=-1;}
                9=>{pending[a as usize]=-1;pending[b as usize]=-1;}
                8=>{pending[a as usize]=-1;pending[b as usize]=-1;written[b as usize]=i;}
                12|13=>{
                    let q=if k==13 {t} else {a};
                    if k==13 {pending[a as usize]=-1;pending[b as usize]=-1;}
                    let j=pending[q as usize];pending[q as usize]=-1;
                    if j>last_frame {
                        let [op,mut l,mut h,v]=out[j as usize];
                        assert!(op==13 && v==q);
                        if written[l as usize]<j && written[h as usize]<j {
                            if k==12 {
                                assert!(b!=N);
                                out[j as usize]=[0;4];
                                out.push(r);
                                out.push([9,l,h,b]);
                                written[q as usize]=i;
                                continue;
                            }
                            if same(out[j as usize],r) {
                                out[j as usize]=[0;4];
                                out.push([0;4]);
                                written[t as usize]=i;
                                continue;
                            }
                            if l==a || l==b || h==a || h==b {
                                if l==a || l==b {std::mem::swap(&mut l,&mut h);}
                                if h==b {std::mem::swap(&mut a,&mut b);}
                                assert!(h==a && l!=b);
                                out[j as usize]=[0;4];
                                out.push(cx(l,b));
                                out.push([13,a,b,t]);
                                out.push(cx(l,b));
                                last_frame=i;
                                continue;
                            }
                        }
                    }
                    if k==13 {pending[q as usize]=i;}
                    written[q as usize]=i;
                }
                1|2|18|3..=5=>{}
                _=>panic!("unsupported physical row kind {k}"),
            }
            out.push(r);
        }
        for r in out {if r[0]!=0 {sink(r);self.output+=1;}}
        self.buf.clear();
    }
    pub(super) fn finish(mut self,sink:&mut impl FnMut(Row)) {
        if !self.buf.is_empty(){self.flush(sink);}
    }
}
