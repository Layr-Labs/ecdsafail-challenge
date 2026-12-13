// Streaming measured product schedule for the routed scan windows.
// Source of configuration: passes/tools/schedule.json.  No sampling.
use super::Row;
const N:u16=65535;
const M:u16=65532;
const TILE:usize=65536;
const SPANS:&[(usize,usize)]=&[(211264436,285939287),(345985149,477657842),(477657842,610300450),(707902102,947037735),(947059048,1201192017),(1432400690,1465883097),(1465883097,1510032381),(1699780223,1787879055),(1856371220,2095360695),(2095384127,2335809101),(2430801248,2539766590),(2539766590,2564127051),(2564130974,2673356234),(2673356234,2714242401),(2945724233,2971688611)];
#[derive(Clone,Copy,Default)]
struct Node {k:u8,a:u64,b:u64,v:u64}
struct Proof {
    unique:Vec<Node>, undo:Vec<Node>, next:u64, q:[u64;629],
    zero:[u64;10], depth:Vec<u16>, scope:Vec<u8>, active:u8, c768:u8,
}
impl Proof {
    fn new()->Self {
        // Unknown entry even for the ancillas. HMR is a zero source.
        let mut s=Self {unique:vec![Node::default();65536],undo:vec![Node::default();65536],
            next:2,q:[0;629],zero:[0;10],depth:Vec::new(),scope:Vec::new(),active:1,c768:0};
        for i in 0..629 {s.q[i]=s.fresh();}
        s
    }
    fn fresh(&mut self)->u64 {self.next+=2;self.next}
    fn intern(&mut self,k:u8,a:u64,b:u64)->u64 {
        let (a,b)=(a.min(b),a.max(b));
        let h=a.wrapping_mul(0x9e3779b97f4a7c15)^b.wrapping_mul(0xc2b2ae3d27d4eb4f)^k as u64;
        let i=((h^(h>>32))&65535) as usize;
        let n=self.unique[i];
        if n.k==k && n.a==a && n.b==b {return n.v}
        let v=self.fresh();
        let n=Node{k,a,b,v};
        self.unique[i]=n;self.undo[(v as usize/2)&65535]=n;v
    }
    fn and(&mut self,a:u64,b:u64)->u64 {
        if a==0||b==0||a^b==1 {0} else if a==1||a==b {b} else if b==1 {a} else {self.intern(1,a,b)}
    }
    fn xor(&mut self,x:u64,y:u64)->u64 {
        let s=(x^y)&1;let a=x&!1;let b=y&!1;
        if a==0||b==0||a==b{return x^y}
        for (v,w) in [(a,b),(b,a)] {
            let n=self.undo[(v as usize/2)&65535];
            if n.v==v && n.k==2 && (n.a==w||n.b==w) {return n.a^n.b^w^s}
        }
        self.intern(2,a,b)^s
    }
    fn set(&mut self,i:usize,v:u64) {
        self.q[i]=v;
        let m=1u64<<(i%64);
        if v==0 {self.zero[i/64]|=m} else {self.zero[i/64]&=!m}
    }
}
fn tri_and(a:u8,b:u8)->u8 {if a==0||b==0 {0} else if a==1&&b==1 {1} else {2}}
#[derive(Clone,Copy,Default)]
struct Edit {kind:u8,slot:u16}
pub struct Pass {
    p:Proof, at:usize, span:usize, buf:Vec<Row>, previous:Vec<(u64,usize)>,
    touch:[usize;629], pub counts:[usize;8], pub byspan:Vec<[usize;8]>,
}
impl Pass {
    pub fn new()->Self {Self {p:Proof::new(),at:0,span:0,buf:Vec::with_capacity(TILE),
        previous:vec![(0,0);65536],touch:[0;629],counts:[0;8],byspan:vec![[0;8];SPANS.len()]}}
    pub fn push(&mut self,r:Row,sink:&mut impl FnMut(Row)) {
        self.buf.push(r);if self.buf.len()==TILE {self.flush(sink)}
    }
    pub fn flush(&mut self,sink:&mut impl FnMut(Row)) {
        let mut edits=vec![Edit::default();self.buf.len()];
        let mut from=self.at+1;
        let mut wrote=[0usize;629];
        let p=&mut self.p;
        for (i,&r) in self.buf.iter().enumerate() {
            let [k,x,y,z]=r;
            let (a,b,c)=(x as usize,y as usize,z as usize);
            let pos=self.at+i;let t=pos+1;
            if self.span<SPANS.len() && pos==SPANS[self.span].1 {self.span+=1;from=t;}
            if self.span<SPANS.len() && pos==SPANS[self.span].0 {from=t;}
            let enabled=self.span<SPANS.len() && pos>=SPANS[self.span].0;
            // Source-valid input makes c768=1 after the initialization OR.
            // Track later toggles and only rewrite under a proved live scope.
            let ok=p.active==1;
            let mut h=0;
            let d=match k {
                1|2=>continue,
                18=>{assert_ne!(y,M);continue},
                3..=5=>{assert!(x!=M&&y!=M);
                    if x==768 {
                        let ctl=tri_and(p.active,if y==N {1}else if y==768 {p.c768}else{2});
                        p.c768=match k {
                            3=>if ctl==2 {2}else if ctl==1 {if p.c768==2 {2}else{1-p.c768}}else{p.c768},
                            4=>if ctl==1 {0}else if ctl==2 && p.c768!=0 {2}else{p.c768},
                            _=>if ctl==1 {1}else if ctl==2 && p.c768!=1 {2}else{p.c768},
                        };
                        from=t+1;
                    }
                    if pos==1796 {p.c768=1;}
                    continue
                },
                6|7|12=>{assert_ne!(y,M);self.touch[a]=t;
                    if k==7{continue}
                    h=if p.active==0 {p.q[a]}
                      else if !ok {p.fresh()}
                      else if k==12 {0}
                      else if y==N||y==768&&p.c768==1 {p.q[a]^1}
                      else {p.fresh()};a
                },
                8|9=>{assert_ne!(z,M);self.touch[a]=t;self.touch[b]=t;
                    if k==9{continue}
                    h=if p.active==0 {p.q[b]}
                      else if ok && (z==N||z==768&&p.c768==1) {p.xor(p.q[a],p.q[b])}
                      else {p.fresh()};b
                },
                13=>{
                    self.touch[a]=t;self.touch[b]=t;self.touch[c]=t;
                    h=if p.active==0 {p.q[c]}else if !ok {p.fresh()}else {
                        let (u,v)=(p.q[a],p.q[b]);let prod=p.and(u,v);
                        let h=p.xor(p.q[c],prod);
                        if enabled && !p.depth.is_empty() {
                            let j=(prod as usize/2)&65535;
                            let mut e=Edit::default();
                            if prod==0 {e.kind=1}
                            else if prod==1 {e.kind=2}
                            else if prod==u||prod==v {e=Edit{kind:3,slot:if prod==u{x}else{y}}}
                            else if h==0 {e.kind=4}
                            else {
                                let (old,s)=self.previous[j];
                                if old==prod && s>=from {
                                    let ix=s-1-self.at;
                                    if edits[ix].kind==0 {
                                        'find:for (w,&m) in p.zero.iter().enumerate(){
                                            let mut mask=m;
                                            while mask!=0 {
                                                let l=w*64+mask.trailing_zeros() as usize;mask&=mask-1;
                                                if self.touch[l]<s {
                                                    self.touch[l]=t;
                                                    edits[ix]=Edit{kind:5,slot:l as u16};
                                                    let changed=wrote[a]>s||wrote[b]>s;
                                                    e=Edit{kind:if changed{7}else{6},slot:l as u16};
                                                    break 'find;
                                                }
                                            }
                                        }
                                    }
                                }
                                self.previous[j]=(prod,t);
                            }
                            if e.kind>0 {
                                edits[i]=e;
                                self.counts[e.kind as usize]+=1;
                                self.byspan[self.span][e.kind as usize]+=1;
                            }
                        }
                        h
                    };c
                },
                15=>{assert_ne!(x,M);p.depth.push(x);p.scope.push(p.active);
                    p.active=tri_and(p.active,if x==768 {p.c768}else if x==N {1}else{2});
                    from=t+1;continue},
                16=>{p.depth.pop().unwrap();p.active=p.scope.pop().unwrap();from=t+1;continue},
                _=>panic!("kind {}",k),
            };
            wrote[d]=t;
            p.set(d,h);
        }
        self.at+=self.buf.len();
        for (r,e) in self.buf.drain(..).zip(edits) {
            let [_,a,b,c]=r; let l=e.slot;
            match e.kind {
                0=>sink(r),1=>(),2=>sink([6,c,N,N]),3=>sink([8,l,c,N]),
                4=>{sink([12,c,M,N]);sink([9,a,b,M]);},
                5=>{sink([13,a,b,l]);sink([8,l,c,N]);},
                6|7=>{sink([8,l,c,N]);sink([12,l,M,N]);sink([9,a,b,M]);},
                _=>unreachable!(),
            }
        }
    }
}
