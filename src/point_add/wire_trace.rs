use std::io::{BufWriter,Write};
use std::fs::File;
use std::collections::HashMap;
// Diagnostic trace output. Off unless WIRE_TRACE=1: the official build stage may not write files, and nothing in
// the build reads these traces back.
fn wf(n:&str)->BufWriter<Box<dyn Write>>{
    let w:Box<dyn Write>=if std::env::var("WIRE_TRACE").is_ok_and(|v| v=="1") {Box::new(File::create(n).unwrap())} else {Box::new(std::io::sink())};
    BufWriter::new(w)
}
struct WireAudit {
    events:BufWriter<Box<dyn Write>>, peaks:BufWriter<Box<dyn Write>>, logical:BufWriter<Box<dyn Write>>, scopes:BufWriter<Box<dyn Write>>, origins:BufWriter<Box<dyn Write>>, vfree:BufWriter<Box<dyn Write>>,
    seq:u64, pending:usize, syms:HashSet<SymbolId>, names:HashMap<String,usize>,
    st:Value, payload:Option<(Value,Value,Value)>, captured:HashSet<String>, loans:HashMap<u64,String>
}
impl WireAudit {
    fn new()->Self{Self{events:wf("events.bin"),peaks:wf("peaks.tsv"),logical:wf("logical.tsv"),scopes:wf("scopes.tsv"),origins:wf("origins.tsv"),vfree:wf("vfree.tsv"),seq:0,pending:0,syms:HashSet::new(),names:HashMap::new(),st:Value::Bool(false),payload:None,captured:HashSet::new(),loans:HashMap::new()}}
    fn origin(&mut self,name:String){
        let next=self.names.len()+1;
        self.pending=match self.names.get(&name){Some(x)=>*x,None=>{writeln!(self.origins,"{next}\t{name}").unwrap();self.names.insert(name,next);next}};
    }
    fn event(&mut self,op:u64,q:u64,sym:SymbolId,index:usize,add:bool){
        self.seq+=1;self.syms.insert(sym);
        let a=if add {self.pending as u32+1} else {0};
        for v in [op as u32,q as u32,sym.0,index as u32,a]{self.events.write_all(&v.to_le_bytes()).unwrap();}
    }
    fn layout(&mut self,op:u64,s:SymbolId,e:&LayoutEntry,add:bool){
        match e {LayoutEntry::Single(q)=>self.event(op,*q,s,0,add),
             LayoutEntry::Contig(base,w)=>for i in 0..*w{self.event(op,base+i,s,i as usize,add)},
             LayoutEntry::Wires(v)=>for (i,q) in v.iter().enumerate(){self.event(op,*q,s,i,add)}}
        if add{self.pending=0;}
    }
}
impl FastSink {
    fn audit_q(&self,v:&Value)->Option<u64>{unpack_wire(v).ok().and_then(|(s,i)|self.resolve_q(s,i).ok())}
    fn audit_peak(&mut self){
        if self.active_q<1200 || self.active_q>1400{return}
        let ph=self.phase_stack.iter().map(|f|f.name.as_str()).collect::<Vec<_>>().join("/");
        let fields:Vec<_>=ph.split('/').collect();
        let row=fields.last().and_then(|s|s.strip_prefix("tick-")).and_then(|s|s.parse::<usize>().ok());
        let side=fields.first().and_then(|s|s.strip_prefix("leapfrog-")).unwrap_or("");
        let cap=super::engineer_cap(side,row.unwrap_or(usize::MAX)) as u64;
        if self.active_q!=cap{return;}
        let seq=self.audit.seq;
        writeln!(self.audit.peaks,"{seq}\t{}\t{ph}",self.count).unwrap();
        if !self.audit.captured.insert(ph.clone()){return}
        let mut labels=Vec::<(u64,String)>::new();
        let mut mark=|v:&Value,n:String|if let Some(q)=self.audit_q(v){labels.push((q,n));};
        if let Value::Vec(st)=&self.audit.st{
            let s=st.borrow();
            for (ri,wi) in [(0,2),(1,11)]{if let (Value::Vec(rv),Value::Int(w))=(&s[ri],&s[wi]){
                for (j,v) in rv.borrow().iter().take(*w as usize).enumerate(){mark(v,format!("R{ri}[{j}]"))}
            }}
            let mut free=s[4].clone();
            while let Value::Pair(p)=free{let(v,next)=p.borrow().clone();mark(&v,"den.reserve".into());free=next;}
            if let Value::Vec(tape)=&s[5]{for (t,tv) in tape.borrow().iter().enumerate(){
                if let Value::Vec(tv)=tv{for (j,ent) in tv.borrow().iter().enumerate(){
                    if let Value::Pair(p)=ent{mark(&p.borrow().0,format!("tape[{t}].{}",["s0","s1","s2","k1","k2","sf2"][j]));}
                }}
            }}
            if let Value::HashTable(ht)=&s[7]{for (key,ent) in ht.borrow().iter(){if let (HashKey::Int(t),Value::Pair(p))=(key,ent){mark(&p.borrow().0,format!("record[{t}]"));}}}
        }
        if let Some((t,s,letters))=&self.audit.payload{
            for (v,name) in [(t,"T"),(s,"S"),(letters,"letter")]{if let Value::Vec(items)=v{
                for (j,x) in items.borrow().iter().enumerate(){mark(x,format!("{name}[{j}]"));}
            }}
        }
        for (q,name) in &self.audit.loans{labels.push((*q,format!("scratch-loan:{name}")));}
        for(q,n)in labels{writeln!(self.audit.logical,"{seq}\t{q}\t{n}").unwrap();}
    }
}
impl Vm {
    fn audit_origin(&mut self,v:Value){
        let name=match v{Value::Str(n)=>(*n).clone(),_=>v.display_str(&self.interner,false)};
        let mut trail=Vec::new();
        for f in self.frames.iter().rev().take(12){trail.push(format!("{}@{}",f.closure.proto.name,f.ip));}
        self.fast_sink.as_mut().unwrap().audit.origin(format!("{}\t{}",name,trail.join("/")));
    }
    fn wire_state(&mut self,args:&[Value])->Result<Value,String>{
        let s=self.fast_sink.as_mut().unwrap();
        let Value::Str(tag)=&args[0] else {return Err("mark".into())};
        match tag.as_str(){
            "st"=>{s.audit.st=args[1].clone();s.audit.payload=None;}
            "payload"=>{s.audit.payload=Some((args[1].clone(),args[2].clone(),args[3].clone()));}
            "loan+"=>{let q=s.audit_q(&args[1]).unwrap();if let Value::Str(p)=&args[2]{s.audit.loans.insert(q,(**p).clone());}}
            "loan-"=>{if let Some(q)=s.audit_q(&args[1]){s.audit.loans.remove(&q);}}
            "vfree"=>{
                let mut qs=Vec::<u64>::new();
                let mut free=args[1].clone();
                while let Value::Pair(p)=free{let(v,next)=p.borrow().clone();if let Some(q)=s.audit_q(&v){qs.push(q);}free=next;}
                let list:Vec<String>=qs.iter().map(|q|q.to_string()).collect();
                writeln!(s.audit.vfree,"{}\t{}",s.count,list.join(",")).unwrap();
            }
            _=>return Err("unknown marker".into())
        }
        Ok(Value::Void)
    }
    pub(super) fn wire_finish(&mut self){
        let s=self.fast_sink.as_mut().unwrap();
        let mut f=wf("symbols.tsv");for &id in &s.audit.syms{writeln!(f,"{}\t{}",id.0,self.interner.resolve(id)).unwrap();}
        s.audit.events.flush().unwrap();s.audit.origins.flush().unwrap();s.audit.scopes.flush().unwrap();s.audit.peaks.flush().unwrap();s.audit.logical.flush().unwrap();s.audit.vfree.flush().unwrap();
        crate::ops_io::write_ops_file(&self.ops,std::path::Path::new("emitted.bin")).unwrap();
    }
}
