// Generated from bank.json by generate.py. Runs after the 629-slot router.
use super::Row;
const N:u16=u16::MAX;
const W:usize=629;
const TILE:usize=131072;
const SZ:usize=1<<17;
const M:u16=65533;
#[derive(Copy,Clone,Default)]
struct Node {x:u64,y:u64,id:u64,op:u8}
struct Terms {next:u64,by_key:Vec<Node>,by_id:Vec<Node>}
impl Terms {
    fn fresh(&mut self)->u64{ self.next+=2; self.next }
    fn node(&mut self,op:u8,mut x:u64,mut y:u64)->u64{
        if x>y {std::mem::swap(&mut x,&mut y)}
        let h=x.wrapping_mul(0x9e3779b97f4a7c15)^y.wrapping_mul(0xc2b2ae3d27d4eb4f)^op as u64;
        let j=((h^(h>>32)) as usize)&(SZ-1);
        let v=self.by_key[j];
        if v.op==op && v.x==x && v.y==y {return v.id}
        let id=self.fresh();
        let n=Node{x,y,id,op};
        self.by_key[j]=n;
        self.by_id[(id as usize>>1)&(SZ-1)]=n;
        id
    }
    fn product(&mut self,a:u64,b:u64)->u64 {
        if a==0 || b==0 || a^b==1 {0}
        else if a==b || a==1 {b}
        else if b==1 {a}
        else {self.node(1,a,b)}
    }
    fn xor(&mut self,a:u64,b:u64)->u64 {
        let (x,y,s)=(a&!1,b&!1,(a^b)&1);
        if x==0 || y==0 || x==y {return a^b}
        for (u,v) in [(x,y),(y,x)] {
            let n=self.by_id[(u as usize>>1)&(SZ-1)];
            if n.id==u && n.op==2 && (n.x==v || n.y==v) {return n.x^n.y^v^s}
        }
        self.node(2,x,y)^s
    }
}
pub struct Planner {
    e:Terms,q:[u64;W],stack:Vec<[u64;W]>,zeros:[u64;10],class:Vec<u64>,
    last:[usize;W],barrier:usize,prev:Vec<(u64,usize)>,
    pub rows:Vec<Row>,pub tag:Vec<(u8,u16)>,pub added:usize,pub saved:usize,
    n:usize,started:bool,
}
impl Planner {
    pub fn new()->Self{
        let mut z=[u64::MAX;10]; z[9]=(1<<(W-576))-1;
        let mut class:Vec<_>=(1..=65536).map(|j|2*j).collect();
        class[N as usize]=1;
        Self{e:Terms{next:131072,by_key:vec![Node::default();SZ],by_id:vec![Node::default();SZ]},class,
            q:[0;W],stack:vec![],zeros:z,last:[0;W],barrier:0,prev:vec![(0,0);SZ],
            rows:Vec::with_capacity(TILE),tag:Vec::with_capacity(TILE),added:0,saved:0,n:0,started:false}
    }
    fn set(&mut self,t:usize,v:u64) {
        self.q[t]=v;
        let b=1u64<<(t%64);
        if v==0 {self.zeros[t/64]|=b} else {self.zeros[t/64]&=!b}
    }
    fn lend(&self,l:usize)->Option<usize>{
        for (i,&bits) in self.zeros.iter().enumerate(){
            let mut z=bits;
            while z!=0 {
                let t=i*64+z.trailing_zeros() as usize;
                if self.last[t]<l {return Some(t)}
                z&=z-1;
            }
        }
        None
    }
    pub fn push(&mut self,r:Row){
        self.n+=1;
        let i=self.n;
        let [k,a,b,c]=r.map(usize::from);
        let m=M as usize;
        assert!(match k {
            18=>b!=m, 3..=5=>a!=m && b!=m, 6|7|12=>b!=m, 8|9=>c!=m, 15=>a!=m, _=>true
        },"reserved measurement bit in donor");
        if k!=1 && k!=2 && k!=18 {self.started=true}
        match k {
            1|18=>assert!(!self.started),
            2=>{assert!(!self.started); let u=self.e.fresh(); self.set(b,u);}
            6|7|12=>self.last[a]=i,
            8|9=>{self.last[a]=i;self.last[b]=i;}
            13=>{assert!(a!=b && a!=c && b!=c);self.last[a]=i;self.last[b]=i;self.last[c]=i;}
            15|16=>self.barrier=i,
            3..=5=>(),
            _=>panic!("unknown row")
        }
        let mut tag=(0,N);
        if false && k==13 && self.rows.len()>=3 {
            let j=self.rows.len();
            let (x,y,z)=(self.rows[j-3],self.rows[j-2],self.rows[j-1]);
            let canon=|r:Row| {let [k,a,b,c]=r; if a<b {(k,a,b,c)} else {(k,b,a,c)}};
            if [x,y,z].iter().all(|v|v[0]==13)
                && self.tag[j-3..].iter().all(|v|v.0==0)
                && canon(x)==canon(z) && canon(y)==canon(r)
            {
                let forward=y[1]==x[3] || y[2]==x[3];
                let (p,r)=if forward {(x,y)} else {(y,x)};
                let d=p[3];
                let g=if r[1]==d {r[2]} else if r[2]==d {r[1]} else {N};
                let wires=[p[1],p[2],d,g,r[3]];
                if g!=N && (0..5).all(|u|!wires[..u].contains(&wires[u])) {
                    if let Some(h)=self.lend(i-3) {
                        let z=if forward {0} else {4};
                        self.tag[j-3]=(4+z,h as u16);
                        self.tag[j-2]=(5+z,h as u16);
                        self.tag[j-1]=(6+z,h as u16);
                        tag=(7+z,h as u16);
                        self.saved+=1;
                    }
                }
            }
        }
        match k {
            3..=5=>self.class[a]=self.e.fresh(),
            6=>{let v=self.e.xor(self.q[a],self.class[b]);self.set(a,v)}
            8=>{let p=self.e.product(self.q[a],self.class[c]);let v=self.e.xor(p,self.q[b]);self.set(b,v)}
            12=>{self.set(a,0);self.class[b]=self.e.fresh()},
            13=>{
                let p=self.e.product(self.q[a],self.q[b]);
                let j=(p as usize>>1)&(SZ-1);
                if p>1 && self.added+3<=610000000 {
                    if true && self.q[c]==p {
                        tag=(1,N);self.added+=1;
                    } else if true {
                        let (id,l)=self.prev[j];
                        if id==p && l>self.barrier {
                            if let Some(h)=self.lend(l) {
                                let start=self.rows.len()-(i-l);
                                self.tag[start]=(2,h as u16); tag=(3,h as u16);
                                self.last[h]=i; self.added+=3;
                            }
                        }
                        self.prev[j]=if tag.0==3 {(0,0)} else {(p,i)};
                    }
                }
                let v=self.e.xor(self.q[c],p);
                self.set(c,v)
            }
            15=>self.stack.push(self.q),
            16=>{
                let old=self.stack.pop().unwrap();
                for t in 0..W {if old[t]!=self.q[t] {let u=self.e.fresh();self.set(t,u)}}
            }
            _=>()
        }
        self.rows.push(r); self.tag.push(tag);
    }
    pub fn flush(&mut self,emit:&mut impl FnMut(Row)){
        for (j,(&r,&(kind,h))) in self.rows.iter().zip(&self.tag).enumerate() {
            let [_,a,b,t]=r;let m=M;
            match kind {
                0=>emit(r),
                1=>{emit([12,t,m,N]);emit([9,a,b,m]);}
                2=>{emit([13,a,b,h]);emit([8,h,t,N]);}
                3=>{emit([8,h,t,N]);emit([12,h,m,N]);emit([9,a,b,m]);}
                4|8=>{
                    let p=if kind==4 {r} else {self.rows[j+1]};
                    emit([13,p[1],p[2],h]);
                }
                5|9=>{
                    let (p,c)=if kind==5 {(self.rows[j-1],r)} else {(r,self.rows[j-1])};
                    let d=p[3];
                    let g=if c[1]==d {c[2]} else {c[1]};
                    emit([13,g,h,c[3]]);
                }
                6|10=>{
                    let p=if kind==6 {r} else {self.rows[j-1]};
                    emit([13,p[1],p[2],h]);
                }
                7|11=>{},
                _=>unreachable!()
            }
        }
        self.rows.clear();self.tag.clear();self.barrier=self.n;
    }
    pub fn feed(&mut self,r:Row,emit:&mut impl FnMut(Row)){
        self.push(r);
        if self.rows.len()==TILE { self.flush(emit) }
    }
    pub fn finish(&mut self,emit:&mut impl FnMut(Row)){
        self.flush(emit);
        assert!(self.stack.is_empty());
    }
}
