use super::Row;
fn same(a:Row,b:Row)->bool{a[0]==13 && b[0]==13 && a[3]==b[3] && (a[1]==b[1]&&a[2]==b[2]||a[1]==b[2]&&a[2]==b[1])}
fn link(a:Row,b:Row)->bool{b[1]==a[3]||b[2]==a[3]}
fn packet(r:&[Row])->Option<(usize,Vec<u16>,u16,Vec<u16>)>{
    if r.len()<4||r[0][0]!=13||r[1][0]!=13{return None;}
    let forward=link(r[0],r[1]);
    if !forward&&!link(r[1],r[0]){return None;}
    let mut h=1;
    loop{
        if 4*h>r.len(){return None;}
        if same(r[h+1],r[h-1]){break;}
        if r[h+1][0]!=13 || !(if forward{link(r[h],r[h+1])}else{link(r[h+1],r[h])}){return None;}
        h+=1;
    }
    if !(0..4*h).all(|i|same(r[i],r[(i%(2*h)).min(2*h-i%(2*h))])){return None;}
    let at=|i:usize|r[if forward{i}else{h-i}];
    let a=at(0);let mut c=vec![a[1],a[2]];let mut d=vec![a[3]];
    for i in 1..=h{let u=at(i);let z=*d.last().unwrap();c.push(if u[1]==z{u[2]}else if u[2]==z{u[1]}else{return None;});d.push(u[3]);}
    let t=d.pop().unwrap();let mut bits=[0u64;10];
    for &u in c.iter().chain(&d).chain([&t]){let i=u as usize;let b=1<<(i%64);if bits[i/64]&b!=0{return None;}bits[i/64]|=b;}
    Some((4*h,c,t,d))
}

pub(super) fn scan_hit(rows:Vec<Row>)->Vec<Row>{
    let z=624;
    let mut out=Vec::new();let mut count=0;let mut i=0;let mut scope=vec![768];let mut reset=false;
    while i<rows.len(){
        let r=rows[i];
        if let Some((len,c,t,_))=packet(&rows[i..]).filter(|(_,c,_,_)|c.len()==29){
            assert!(reset && scope==[768]);assert!(!c.contains(&z) && t!=z);
            super::super::vm::Vm::new(&mut |r|out.push(r),0).mcx_kg(&c,t,z);i+=len;count+=1;continue;
        }
        match r[0]{15=>scope.push(r[1]),16=>{scope.pop();},3..=5=>assert_ne!(r[1],768),
        12=>{assert_ne!(r[2],768);if r[1]==z{reset=scope.is_empty()||scope==[768];}},
        6 if r[1]==z=>reset=false,8 if r[2]==z=>reset=false,13 if r[3]==z=>reset=false,_=>{}}
        out.push(r);i+=1;
    }
    assert_eq!(count,32768);out
}

pub(super) fn increment_runs(rows:&[Row])->Vec<Row>{
    let mut out=Vec::new();
    let mut at=0;
    while at<rows.len(){
        let Some((first,c,t,d))=packet(&rows[at..]) else {out.push(rows[at]);at+=1;continue;};
        if c.len()<4 {out.extend_from_slice(&rows[at..at+first]);at+=first;continue;}
        let mut parts=vec![(at,c,t,d)];
        let mut end=at+first;
        let mut sign=0;
        while let Some((n,c,t,d))=packet(&rows[end..]){
            let (_,prev,target,_)=parts.last().unwrap();
            let orient=if c.len()==prev.len()+1 && c.contains(target) && prev.iter().all(|x|c.contains(x)){1}
                else if prev.len()==c.len()+1 && prev.contains(&t) && c.iter().all(|x|prev.contains(x)){-1}else{break};
            if sign!=0 && orient!=sign{break;}
            sign=orient;parts.push((end,c,t,d));end+=n;
        }
        if parts.len()<16{out.extend_from_slice(&rows[at..end]);at=end;continue;}
        if sign<0{parts.reverse();}
        let keep=parts.len()-3;
        let prefix=&parts[0].1;
        let mut word=prefix.clone();word.extend(parts[..keep].iter().map(|p|p.2));
        let loan=&parts.last().unwrap().3[..word.len()];
        assert!(word.iter().all(|q|!loan.contains(q)));
        let mut gates=Vec::new();
        {
            let mut sink=|r|gates.push(r);
            let mut vm=super::super::vm::Vm::new(&mut sink,0);
            for _ in 0..2{vm.zero_sub(loan,&word,0,-1,-1);vm.xs(loan);}
            for _ in 0..2{vm.zero_add(&loan[..prefix.len()],prefix,0,-1,-1);vm.xs(&loan[..prefix.len()]);}
        }
        if sign>0{gates.reverse();}
        let low=parts[..keep].iter().map(|p|p.0).min().unwrap();
        let last=parts[..keep].iter().map(|p|p.0+4*(p.1.len()-2)).max().unwrap();
        out.extend_from_slice(&rows[at..low]);out.extend(gates);out.extend_from_slice(&rows[last..end]);
        at=end;
    }
    out
}

pub(super) fn merge(name:&str, rows:Vec<Row>)->Vec<Row>{
    use super::super::post_pass::qmerge::mode23;
    let quantum=|r:&Row|matches!(r[0],6|8|13);
    let mut out=Vec::with_capacity(rows.len());
    for (j,c) in rows.chunks(65536).enumerate(){
        if matches!(name,"s05"|"s21") && j*65536+c.len()>10_000_000{out.extend_from_slice(c);continue;}
        for v in c.chunk_by(|a,b|quantum(a)==quantum(b)){
            if quantum(&v[0]) && v.len()>1 {out.extend(mode23(v.to_vec()).0);}
            else {out.extend_from_slice(v);}
        }
    }
    out
}
