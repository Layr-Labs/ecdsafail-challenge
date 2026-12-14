//! Route-C scan boundary checks.
#[cfg(test)]
mod audit {
#[test]#[ignore]
fn diag_walkscans_breakdown(){
 use super::*;
 let count=|f:&dyn Fn(&mut dyn FnMut(Row))|->(u64,u64,u64){
  let (mut ops,mut ccx,mut hmr)=(0u64,0u64,0u64);
  f(&mut |r|{ops+=1;if r[0]==13{ccx+=1}else if r[0]==12{hmr+=1}});
  (ops,ccx,hmr)
 };
 for (name,f) in [
  ("Scan B  total",&emit_b as &dyn Fn(&mut dyn FnMut(Row))),
  ("Scan Bp total",&emit_bp as &dyn Fn(&mut dyn FnMut(Row))),
  ("Scan I  total",&emit_i as &dyn Fn(&mut dyn FnMut(Row))),
  ("Scan Ip total",&emit_ip as &dyn Fn(&mut dyn FnMut(Row))),
 ] {
  let (o,c,h)=count(f);
  eprintln!("{:<26} ops={:>11} ({:>6.2}M)  ccx={:>11} ({:>6.2}M)  hmr={:>7}",name,o,o as f64/1e6,c,c as f64/1e6,h);
 }
 // Sub-component breakdown of Scan B, Scan Bp, Scan I, Scan Ip:
 let measure_vm=|name:&str,f:&dyn Fn(&mut Vm)|{
  let (mut ops,mut ccx,mut hmr)=(0u64,0u64,0u64);
  let mut cb=|r:Row|{ops+=1;if r[0]==13{ccx+=1}else if r[0]==12{hmr+=1}};
  let mut vm=Vm::new(&mut cb,62500);
  f(&mut vm);
  eprintln!("  sub {:<28} ops={:>10} ({:>5.2}M)  ccx={:>10} ({:>5.2}M)  hmr={:>6}",name,ops,ops as f64/1e6,ccx,ccx as f64/1e6,hmr);
 };
 // Scan B pieces
 {
  let pool_rest:Vec<u16>=(129..256u16).chain([498u16,499,500,501,502,512]).filter(|q|!B_OUT_LANES.contains(q)).collect();
  let mut y_clean:Vec<u16>=Vec::with_capacity(33);
  y_clean.extend_from_slice(&pool_rest[0..15]);y_clean.extend_from_slice(&B_OUT_LANES[3..18]);y_clean.extend_from_slice(&B_OUT_LANES[0..3]);
  let v_clean=&pool_rest[15..63];let a_clean=&pool_rest[63..113];let z=pool_rest[113];let hit=pool_rest[114];
  let y_lo_7=&pool_rest[15..22];let sp_y=&pool_rest[22..115];let sp_v=&pool_rest[63..115];
  let y_reg:Vec<u16>=(256..295u16).chain(y_clean.iter().copied()).collect();
  let v_reg:Vec<u16>=(295..311u16).chain(0..8u16).chain(v_clean.iter().copied()).collect();
  let v_acc56:Vec<u16>=(0..8u16).chain(v_clean.iter().copied()).collect();
  let s206:Vec<u16>=(8..129u16).chain(311..396u16).collect();
  let pad_d:Vec<u16>=(405..494u16).collect();
  let pad_s:Vec<u16>=(256..311u16).chain(0..8u16).chain(396..494u16).chain(y_clean.iter().copied()).chain(v_clean.iter().copied()).collect();
  let y_acc40:Vec<u16>=y_lo_7.iter().copied().chain(y_clean.iter().copied()).collect();
  let mut dummy=|_:Row|{};
  let mut cl0=Cl::new(13000,23200);
  let ps133:Vec<u32>=(3..=1021u32).rev().filter(|&x|(2..x).all(|d|x%d!=0)).take(133).collect();
  let a_cl:Vec<u16>=(0..256).collect();let b_cl:Vec<u16>=(256..512).collect();
  let mut cl0_res=Vec::new();
  for l in ps133{let rb=cl0.residue(&mut dummy,&b_cl,l as u64,10);let ra=cl0.residue(&mut dummy,&a_cl,l as u64,10);cl0_res.push((l,rb,ra));}
  measure_vm("B: b_rns_y (1x of 2.18x)",&|vm|{let mut cl=Cl::new(25200,51700);b_rns_y(vm,&mut cl,25200,&cl0_res,&y_acc40,sp_y,false)});
  measure_vm("B: b_rns_v (1x of 2x)",&|vm|{let mut cl=Cl::new(25200,51700);b_rns_v(vm,&mut cl,25200,&cl0_res,&v_acc56,sp_v,false)});
  measure_vm("B: 128x b_q_offdiag(s194)",&|vm|{for _ in 0..128{b_q_offdiag(vm,&s206[..194],&pad_s,z,false)}});
  measure_vm("B: 256x b_mul_vs(67b)",&|vm|{for _ in 0..256{b_mul_vs(vm,&v_reg[5..72],&s206[..194],z,177,false)}});
  measure_vm("B: 128x b_v3_diag(67b)",&|vm|{for _ in 0..128{b_v3_diag(vm,&v_reg[5..72],&pad_d,z,177,false)}});
  measure_vm("B: 8192x sub_jump",&|vm|{for _ in 0..8192{add_shifted(vm,&y_reg,&v_reg[0..30],5,&pad_d,z);add_signed_shifted(vm,&v_reg,&a_clean[0..8],27,&pad_d,z,false)}});
  measure_vm("B: 262k mcx_kg(30)",&|vm|{for _ in 0..262144{vm.mcx_kg(&y_reg[42..72],hit,z)}});
  measure_vm("B: 262k inner adds(2x42b)",&|vm|{for _ in 0..262144{vm.add(&v_reg[30..72],&y_reg[30..72],z,-1,-1);vm.add(&a_clean[8..50],&v_reg[30..72],z,-1,-1)}});
  measure_vm("B: 32k step_mod8(18b)",&|vm|{for _ in 0..32768{vm.add(&pad_d[..18],&y_reg[54..72],z,-1,-1);vm.sub(&pad_d[..18],&y_reg[54..72],hit,-1,-1)}});
 }
 // Scan Bp pieces
 {
  let pool:Vec<u16>=(129u16..244).collect();
  let mut y_clean:Vec<u16>=pool[0..25].to_vec();y_clean.extend_from_slice(&BP_OUT_LANES[4..18]);
  let rest=&pool[25..115];let v_clean=&rest[0..64];let sp_v=&rest[64..90];let sp_y=rest;
  let z=sp_v[0];let hit=sp_v[1];
  let y_reg:Vec<u16>=(256..256+33).chain(y_clean.iter().copied()).collect();
  let v_reg:Vec<u16>=(256+33..256+41).chain(v_clean.iter().copied()).collect();
  let a72:Vec<u16>=(55..127).collect();let pad:Vec<u16>=(256+50..256+178).collect();
  let nafs=build_bp_naf(64);
  let c2_top:Vec<Vec<u32>>=(0..261).map(|_|(0..64).map(|j|j as u32+30000).collect()).collect();
  let c1:Vec<u16>=(25200..25456).collect();let c2:Vec<u16>=(25456..25712).collect();let c3:Vec<u16>=(25712..25968).collect();
  measure_vm("Bp: bp_rns_y (1x of 2x)",&|vm|{let mut cl=Cl::new(26000,51700);bp_rns_y(vm,&mut cl,26000,&c1,&c2,&c3,&y_clean,sp_y,false)});
  measure_vm("Bp: bp_v_eval (1x of 2x)",&|vm|{bp_v_eval(vm,v_clean,&c2_top,&nafs,sp_v,&pad,false)});
  measure_vm("Bp: 8192x blk_reload",&|vm|{for _ in 0..8192{add_shifted(vm,&y_reg,&v_reg[0..32],5,&pad,z);sub_shifted(vm,&y_reg,&a72[0..32],4,&pad,z);add_shifted(vm,&v_reg,&a72[0..32],5,&pad,z)}});
  measure_vm("Bp: 262k mcx_kg(32)",&|vm|{for _ in 0..262144{vm.mcx_kg(&y_reg[40..72],hit,z)}});
  measure_vm("Bp: 262k inner adds(2x40b)",&|vm|{for _ in 0..262144{vm.add(&v_reg[32..72],&y_reg[32..72],z,-1,-1);vm.add(&a72[32..72],&v_reg[32..72],z,-1,-1)}});
 }
 // Scan I pieces
 {
  let pool:Vec<u16>=(512..628).filter(|&q|q!=532).collect();
  let y_clean=&pool[0..38];let v_clean=&pool[38..96];let sp_v=&pool[96..115];let sp_y=&pool[38..115];
  let z=sp_v[0];let hit=sp_v[1];
  let y_reg:Vec<u16>=(256..256+34).chain(y_clean.iter().copied()).collect();
  let v_reg:Vec<u16>=(256+34..256+48).chain(v_clean.iter().copied()).collect();
  let a72:Vec<u16>=(183..255).collect();let pad:Vec<u16>=(0..60).collect();
  let c1:Vec<u16>=(25200..25456).collect();let c2:Vec<u16>=(25456..25712).collect();let c3:Vec<u16>=(25712..25968).collect();
  measure_vm("I: i_rns_y (1x of 2x)",&|vm|{let mut cl=Cl::new(26000,51700);i_rns_y(vm,&mut cl,26000,&c1,&c2,&c3,y_clean,sp_y,false)});
  measure_vm("I: i_diag_v (1x of 2x)",&|vm|{i_diag_v(vm,v_clean,sp_v,&pad,false)});
  measure_vm("I: 8192x blk_reload",&|vm|{for _ in 0..8192{add_shifted(vm,&y_reg,&v_reg[0..32],5,&pad,z);sub_shifted(vm,&y_reg,&a72[0..32],4,&pad,z);add_shifted(vm,&v_reg,&a72[0..32],5,&pad,z)}});
  measure_vm("I: 262k mcx_kg(32)",&|vm|{for _ in 0..262144{vm.mcx_kg(&y_reg[40..72],hit,z)}});
  measure_vm("I: 262k inner adds(2x40b)",&|vm|{for _ in 0..262144{vm.add(&v_reg[32..72],&y_reg[32..72],z,-1,-1);vm.add(&a72[32..72],&v_reg[32..72],z,-1,-1)}});
 }
 // Scan Ip pieces
 {
  let mut free:Vec<_>=(513..628).filter(|&q|q!=532&&q!=597).collect();free.insert(0,597);
  let (sp,hi)=free.split_at(76);let z=sp[0];let hit=sp[1];
  let vel=&sp[2..57];let acc:Vec<_>=sp[57..74].iter().chain(hi).copied().collect();
  let pad:Vec<u16>=(0..60).collect();
  measure_vm("Ip: ip_rns (1x of 2x)",&|vm|{ip_rns(vm,hi,sp,false)});
  measure_vm("Ip: 4096x blk_reload",&|vm|{for _ in 0..4096{add_shifted(vm,&acc,&vel[0..15],6,&pad,z)}});
  measure_vm("Ip: 262k mcx_kg(32)",&|vm|{for _ in 0..262144{vm.mcx_kg(&acc[23..],hit,z)}});
  measure_vm("Ip: 262k inner add(40b)",&|vm|{for _ in 0..262144{vm.add(&vel[15..55],&acc[15..55],z,-1,-1)}});
 }
}
#[test]#[ignore]
fn diag(){
 let src=snap(14,"cut");let mut z=xof(b"ip");let mut s=Simulator::new(628,65536,&mut z);
 s.qubits.copy_from_slice(&src[..628]);s.bits.copy_from_slice(&src[633..633+65536]);s.phase=src[633+65536];
 let mut v=vec![];let mut st=SimExecState::new();let mut c=0;
 super::emit_ip(&mut |r|{
 if c>87{return}
 v.push(r);
 if r==[4,26600,65535,65535]||r==[6,597,65535,65535]&&c==87{
 sim(&mut s,&mut st,&v);v.clear();c+=1;
 let read=|a:usize,b:usize,n:usize|(a..b).filter(|&q|q!=597&&q!=532).enumerate().fold(0u64,|x,(j,q)|x|((s.qubits[q]>>n&1)<<j));
 eprintln!("D {c} {:x} {:x} {:x} {:x}",(read(589,628,0)+32)% (1<<38),(read(589,628,1)+32)%(1<<38),read(514,570,0),read(514,570,1));
 }
 });
}
#[test]#[ignore]
fn scan_b(){
 let mut coins=xof(b"paired");let mut a=Simulator::new(633,65536,&mut coins);restore(&mut a,1);
 let mut sta=SimExecState::new();
 sim(&mut a,&mut sta,&load(1));sim(&mut a,&mut sta,&load(16));
 for post in [false,true]{
  let src=snap(1,"cut");let mut z=xof(b"scan_b");let mut s=Simulator::new(628,65536,&mut z);
  s.qubits.copy_from_slice(&src[..628]);s.bits.copy_from_slice(&src[633..633+65536]);s.phase=src[633+65536];
  let mut chunk=Vec::with_capacity(4_000_000);
  let mut vals=[0;4];let mut st=SimExecState::new();
  let mut run=|chunk:&mut Vec<Row>|{
   let mut r=std::mem::take(chunk);
   if post{r=super::fixed::pp::run_chunk(r,super::fixed::pp::RECIPE)}
   let stats=cuts::piece_stats(&r);vals[0]+=stats.ops;vals[1]+=stats.ccx;vals[2]+=stats.hmr;vals[3]=vals[3].max(stats.max_q.unwrap_or(0) as usize+1);
   for g in &r{
    let bit=match g[0]{3..=5=>g[1],12=>g[2],_=>65535};
    assert!(!(18500..20900).contains(&bit));
    assert!(!(9986..=10224).contains(&bit));
   }
   sim(&mut s,&mut st,&r);
  };
  let mut depth=0;
  super::emit_b(&mut |r|{
   if r[0]==15{depth+=1}else if r[0]==16{depth-=1}
   chunk.push(r);
   if chunk.len()>=4_000_000&&depth==0{run(&mut chunk)}
  });
  if !chunk.is_empty(){run(&mut chunk)}
  let mut bad=0;let mut diff=vec![];let mut ws=0;
  for j in 0..628{
   let exp=if (243..248).contains(&j){a.qubits[494+(j-243)]}
    else if (494..498).contains(&j){a.qubits[628+(j-494)]}
    else if j==498{a.qubits[632]}
    else{a.qubits[j]};
   if exp!=s.qubits[j]{diff.push(j);bad|=s.qubits[j]^exp;if exp==0{ws|=s.qubits[j]}}
  }
  let phase=a.phase^s.phase;
  let mut cl=0;
  for j in 14400..17060{cl|=s.bits[j]^a.bits[j]}
  for j in 17060..20900{cl|=s.bits[j]^src[j+633]}
  for j in 9986..=10224{cl|=s.bits[j]^src[j+633]}
  sim(&mut s,&mut st,&[[7,243,64000,65535]]);
  let mutant=s.phase^a.phase;
  eprintln!("B  post={post} ops/ccx/hmr/Q={vals:?} bad={bad:016x} ws={ws:016x} phase={phase:016x} cl={cl:016x} mutant={mutant:016x} diff={diff:?}");
  assert_eq!(bad|phase|cl,0);assert_ne!(mutant,0);assert!(vals[3]<=628);
 }
}
#[test]#[ignore]
fn scan_bp(){
 let mut coins=xof(b"paired");let mut a=Simulator::new(633,65536,&mut coins);restore(&mut a,9);
 sim(&mut a,&mut SimExecState::new(),&load(9));
 for post in [false,true]{
  let src=snap(9,"cut");let mut z=xof(b"scan_bp");let mut s=Simulator::new(628,65536,&mut z);
  s.qubits.copy_from_slice(&src[..628]);s.bits.copy_from_slice(&src[633..633+65536]);s.phase=src[633+65536];
  let mut chunk=Vec::with_capacity(4_000_000);
  let mut vals=[0;4];let mut st=SimExecState::new();
  let mut run=|chunk:&mut Vec<Row>|{
   let mut r=std::mem::take(chunk);
   if post{r=super::fixed::pp::run_chunk(r,super::fixed::pp::RECIPE)}
   let stats=cuts::piece_stats(&r);vals[0]+=stats.ops;vals[1]+=stats.ccx;vals[2]+=stats.hmr;vals[3]=vals[3].max(stats.max_q.unwrap_or(0) as usize+1);
   for g in &r{
    let bit=match g[0]{3..=5=>g[1],12=>g[2],_=>65535};
    assert!(!(14400..20900).contains(&bit));
    assert!(!(9986..=10224).contains(&bit));
   }
   sim(&mut s,&mut st,&r);
  };
  let mut depth=0;
  super::emit_bp(&mut |r|{
   if r[0]==15{depth+=1}else if r[0]==16{depth-=1}
   chunk.push(r);
   if chunk.len()>=4_000_000&&depth==0{run(&mut chunk)}
  });
  if !chunk.is_empty(){run(&mut chunk)}
  let mut bad=0;let mut diff=vec![];let mut ws=0;
  for j in 0..628{
   let exp=if (244..249).contains(&j){a.qubits[494+(j-244)]}
    else if (494..499).contains(&j){a.qubits[628+(j-494)]}
    else{a.qubits[j]};
   if exp!=s.qubits[j]{diff.push(j);bad|=s.qubits[j]^exp;if exp==0{ws|=s.qubits[j]}}
  }
  let phase=a.phase^s.phase;
  let mut cl=0;for j in 14400..20900{cl|=s.bits[j]^src[j+633]}
  for j in 9986..=10224{cl|=s.bits[j]^src[j+633]}
  sim(&mut s,&mut st,&[[7,244,64016,65535]]);
  let mutant=s.phase^a.phase;
  eprintln!("Bp post={post} ops/ccx/hmr/Q={vals:?} bad={bad:016x} ws={ws:016x} phase={phase:016x} cl={cl:016x} mutant={mutant:016x} diff={diff:?}");
  assert_eq!(bad|phase|cl,0);assert_ne!(mutant,0);assert!(vals[3]<=628);
 }
}
#[test]#[ignore]
fn scan_i(){
 let mut coins=xof(b"paired");let mut a=Simulator::new(633,65536,&mut coins);restore(&mut a,7);
 sim(&mut a,&mut SimExecState::new(),&load(7));
 for post in [false,true]{
  let src=snap(7,"cut");let mut z=xof(b"scan_i");let mut s=Simulator::new(628,65536,&mut z);
  s.qubits.copy_from_slice(&src[..628]);s.bits.copy_from_slice(&src[633..633+65536]);s.phase=src[633+65536];
  let mut chunk=Vec::with_capacity(4_000_000);
  let mut vals=[0;4];let mut st=SimExecState::new();
  let mut run=|chunk:&mut Vec<Row>|{
   let mut r=std::mem::take(chunk);
   if post{r=super::fixed::pp::run_chunk(r,super::fixed::pp::RECIPE)}
   let stats=cuts::piece_stats(&r);vals[0]+=stats.ops;vals[1]+=stats.ccx;vals[2]+=stats.hmr;vals[3]=vals[3].max(stats.max_q.unwrap_or(0) as usize+1);
   for g in &r{
    let bit=match g[0]{3..=5=>g[1],12=>g[2],_=>65535};
    assert!(!(14400..20900).contains(&bit));
    assert!(!(9986..=10224).contains(&bit));
   }
   sim(&mut s,&mut st,&r);
  };
  let mut depth=0;
  super::emit_i(&mut |r|{
   if r[0]==15{depth+=1}else if r[0]==16{depth-=1}
   chunk.push(r);
   if chunk.len()>=4_000_000&&depth==0{run(&mut chunk)}
  });
  if !chunk.is_empty(){run(&mut chunk)}
  let mut bad=0;let mut diff=vec![];let mut ws=0;
  for j in 0..628{if a.qubits[j]!=s.qubits[j]{diff.push(j);bad|=s.qubits[j]^a.qubits[j];if j>=512{ws|=s.qubits[j]}}}
  let phase=a.phase^s.phase;
  let mut cl=0;for j in 14400..20900{cl|=s.bits[j]^src[j+633]}
  for j in 9986..=10224{cl|=s.bits[j]^src[j+633]}
  sim(&mut s,&mut st,&[[7,494,64008,65535]]);
  let mutant=s.phase^a.phase;
  eprintln!("I  post={post} ops/ccx/hmr/Q={vals:?} bad={bad:016x} ws={ws:016x} phase={phase:016x} cl={cl:016x} mutant={mutant:016x} diff={diff:?}");
  assert_eq!(bad|phase|cl,0);assert_ne!(mutant,0);assert!(vals[3]<=628);
 }
}
#[test]#[ignore]
fn ip(){
 let mut coins=xof(b"paired");let mut a=Simulator::new(633,65536,&mut coins);restore(&mut a,14);
 sim(&mut a,&mut SimExecState::new(),&load(14));
 for post in [false,true]{
 let src=snap(14,"cut");let mut z=xof(b"ip");let mut s=Simulator::new(628,65536,&mut z);
 s.qubits.copy_from_slice(&src[..628]);s.bits.copy_from_slice(&src[633..633+65536]);s.phase=src[633+65536];
 let mut chunk=Vec::with_capacity(4_000_000);
 let mut vals=[0;4];let mut st=SimExecState::new();
 let mut run=|chunk:&mut Vec<Row>|{
 let mut r=std::mem::take(chunk);
 if post{r=super::fixed::pp::run_chunk(r,super::fixed::pp::RECIPE)}
 let stats=cuts::piece_stats(&r);vals[0]+=stats.ops;vals[1]+=stats.ccx;vals[2]+=stats.hmr;vals[3]=vals[3].max(stats.max_q.unwrap_or(0) as usize+1);
 for g in &r{
 let bit=match g[0]{3..=5=>g[1],12=>g[2],_=>65535};
 assert!(!(14400..20900).contains(&bit));
 assert!(!(9986..=10224).contains(&bit));
 }
 sim(&mut s,&mut st,&r);
 };
 let mut depth=0;
 super::emit_ip(&mut |r|{
 if r[0]==15{depth+=1}else if r[0]==16{depth-=1}
 chunk.push(r);
 if chunk.len()>=4_000_000&&depth==0{run(&mut chunk)}
 });
 if !chunk.is_empty(){run(&mut chunk)}
 let mut bad=0;let mut diff=vec![];let mut ws=0;
 for j in 0..628{if a.qubits[j]!=s.qubits[j]{diff.push(j);bad|=s.qubits[j]^a.qubits[j];if j>=513{ws|=s.qubits[j]}}}
 let phase=a.phase^s.phase;
 let mut cl=0;for j in 14400..20900{cl|=s.bits[j]^src[j+633]}
 for j in 9986..=10224{cl|=s.bits[j]^src[j+633]}
 sim(&mut s,&mut st,&[[7,494,64024,65535]]);
 let mutant=s.phase^a.phase;
 eprintln!("IP post={post} ops/ccx/hmr/Q={vals:?} bad={bad:016x} ws={ws:016x} phase={phase:016x} cl={cl:016x} mutant={mutant:016x} diff={diff:?}");
 assert_eq!(bad|phase|cl,0);assert_ne!(mutant,0);assert!(vals[3]<=628);
 }
}
#[test]#[ignore]
fn walkscans_mbu_verify(){
 // Verify mcx_clean_hmr on Scan Bp (cap=22), Scan I (cap=17), Scan Ip (cap=2):
 // 64/64 coupled RAW + POST628 + bit 62550 clean + mutant + mixed-b768 disabled-mask check!
 for (name, piece_i, cap, mutant_row, is_bp) in [
  ("IP_MBU2", 14usize, 2usize, [7u16,494,64024,65535], false),
  ("I_MBU17",  7usize, 17usize, [7u16,494,64008,65535], false),
  ("BP_MBU22", 9usize, 22usize, [7u16,244,64016,65535], true),
 ] {
  let mut coins=xof(b"paired");let mut a=Simulator::new(633,65536,&mut coins);restore(&mut a,piece_i);
  sim(&mut a,&mut SimExecState::new(),&load(piece_i));
  for post in [false,true] {
   let src=snap(piece_i,"cut");let mut z=xof(name.as_bytes());let mut s=Simulator::new(628,65536,&mut z);
   s.qubits.copy_from_slice(&src[..628]);s.bits.copy_from_slice(&src[633..633+65536]);s.phase=src[633+65536];
   let mut chunk=Vec::with_capacity(4_000_000);
   let mut vals=[0usize;4];let mut st=SimExecState::new();
   let mut run=|chunk:&mut Vec<Row>|{
    let mut r=std::mem::take(chunk);
    if post{r=super::fixed::pp::run_chunk(r,super::fixed::pp::RECIPE)}
    let stats=cuts::piece_stats(&r);vals[0]+=stats.ops;vals[1]+=stats.ccx;vals[2]+=stats.hmr;vals[3]=vals[3].max(stats.max_q.unwrap_or(0) as usize+1);
    for g in &r{
     let bit=match g[0]{3..=5=>g[1],12=>g[2],_=>65535};
     assert!(!(14400..20900).contains(&bit));
     assert!(!(9986..=10224).contains(&bit));
    }
    sim(&mut s,&mut st,&r);
   };
   let mut depth=0i32;
   let mut emit_row=|r:Row|{
    if r[0]==15{depth+=1}else if r[0]==16{depth-=1}
    chunk.push(r);
    if chunk.len()>=4_000_000&&depth==0{run(&mut chunk)}
   };
   match piece_i {
    14 => super::emit_ip_cfg(&mut emit_row, cap),
    7  => super::emit_i_cfg(&mut emit_row, cap),
    9  => super::emit_bp_cfg(&mut emit_row, cap),
    _ => unreachable!(),
   }
   if !chunk.is_empty(){run(&mut chunk)}
   let mut bad=0u64;let mut ws=0u64;let mut diff=vec![];
   for j in 0..628{
    let exp=if is_bp{
     if (244..249).contains(&j){a.qubits[494+(j-244)]}
     else if (494..499).contains(&j){a.qubits[628+(j-494)]}
     else{a.qubits[j]}
    } else { a.qubits[j] };
    if exp!=s.qubits[j]{diff.push(j);bad|=s.qubits[j]^exp;if exp==0{ws|=s.qubits[j]}}
   }
   let phase=a.phase^s.phase;
   let mut cl=0u64;
   for j in 14400..20900{cl|=s.bits[j]^src[j+633]}
   for j in 9986..=10224{cl|=s.bits[j]^src[j+633]}
   cl|=s.bits[super::WS_MBU_BIT as usize];
   sim(&mut s,&mut st,&[mutant_row]);
   let mutant=s.phase^a.phase;
   eprintln!("{name:<9} post={post} ops/ccx/hmr/Q={vals:?} bad={bad:016x} ws={ws:016x} phase={phase:016x} cl={cl:016x} mutant={mutant:016x} diff={diff:?}");
   assert_eq!(bad|phase|cl,0);assert_ne!(mutant,0);assert!(vals[3]<=628);
  }
  // Mixed b768 (0xaaaa_aaaa_aaaa_aaaa) check on RAW stream: enabled 32 lanes match, disabled 32 lanes 0 leak!
  {
   let en_mask: u64 = 0xaaaa_aaaa_aaaa_aaaa;
   let dis_mask: u64 = !en_mask;
   let src=snap(piece_i,"cut");let mut z=xof(format!("{name}_mix").as_bytes());let mut s=Simulator::new(628,65536,&mut z);
   s.qubits.copy_from_slice(&src[..628]);s.bits.copy_from_slice(&src[633..633+65536]);s.phase=src[633+65536];
   s.bits[768]=en_mask;
   let mut st=SimExecState::new();
   sim(&mut s,&mut st,&[[15,768,65535,65535]]);
   let mut chunk=Vec::with_capacity(4_000_000);
   let mut emit_row=|r:Row|{
    chunk.push(r);
    if chunk.len()>=4_000_000{sim(&mut s,&mut st,&chunk);chunk.clear();}
   };
   match piece_i {
    14 => super::emit_ip_cfg(&mut emit_row, cap),
    7  => super::emit_i_cfg(&mut emit_row, cap),
    9  => super::emit_bp_cfg(&mut emit_row, cap),
    _ => unreachable!(),
   }
   if !chunk.is_empty(){sim(&mut s,&mut st,&chunk);}
   sim(&mut s,&mut st,&[[16,65535,65535,65535]]);
   let mut en_bad=0u64;let mut dis_leak=0u64;
   for j in 0..628{
    let exp=if is_bp{
     if (244..249).contains(&j){a.qubits[494+(j-244)]}
     else if (494..499).contains(&j){a.qubits[628+(j-494)]}
     else{a.qubits[j]}
    } else { a.qubits[j] };
    en_bad|=(s.qubits[j]^exp)&en_mask;
    dis_leak|=(s.qubits[j]^src[j])&dis_mask;
   }
   let en_ph=(a.phase^s.phase)&en_mask;
   let dis_ph=(src[633+65536]^s.phase)&dis_mask;
   let dis_sb=s.bits[super::WS_MBU_BIT as usize]&dis_mask;
   eprintln!("{name:<9} mixed_b768 en_bad={en_bad:016x} en_ph={en_ph:016x} dis_leak={dis_leak:016x} dis_ph={dis_ph:016x} dis_sb={dis_sb:016x}");
   assert_eq!(en_bad|en_ph|dis_leak|dis_ph|dis_sb, 0);
  }
 }
}
use crate::point_add::{self as pa,Row,cuts::{self,PieceId},cuts_walks::*};
use quantum_ecc::{eval_stream::generate_test_points,sim::{Simulator,SimExecState}};
use sha3::{Shake256,digest::{ExtendableOutput,Update,XofReader}};
use std::io::{Read,Write};
use std::fs::File;
const HIST: [(usize, usize); 16] = [(0, 23371274), (23371274, 308050643), (0, 0), (0, 0), (576918852, 18), (576918870, 400428080), (977346950, 18), (977346968, 311794263), (1289141231, 1391484), (1290532715, 283504659), (0, 0), (2138127630, 16), (2138127646, 234045784), (0, 0), (2372173430, 305402772), (2677576202, 114036)];
fn name(i:usize)->String{format!("target/case{i}.rows")}
fn store(i:usize,v:&[Row]){
 let mut f=File::create(name(i)).unwrap();
 for chunk in v.chunks(1<<18){
  let mut bytes=Vec::with_capacity(8*chunk.len());
  for r in chunk{for x in r{bytes.extend_from_slice(&x.to_le_bytes())}}
  f.write_all(&bytes).unwrap();
 }
 eprintln!("SAVED {i} {}",v.len());
}
#[test]#[ignore]
fn parts(){
 for group in [&[0usize,1,7,8,9,14,15][..],&[2,3,4,5,6,10,11,12,13][..]] {
  let mut hist=[(0,0);16];for &i in group{hist[i]=HIST[i]}
  let base:Vec<Row>=pa::build_slots_for_hist(&hist);
  let g=pa::gir::Girs::open(include_bytes!("data/patch.girs"));
  for &i in group{
   let (off,n)=HIST[i];let mut v=vec![];g.decode_hist(i,&base[off..off+n],&mut v);
   store(i,&v);
  }
 }
}
fn load(i:usize)->Vec<Row>{
 let mut f=File::open(name(i)).unwrap();
 let n=f.metadata().unwrap().len() as usize/8;
 let mut out=Vec::with_capacity(n);
 let mut buf=vec![0;1<<21];
 while out.len()<n {
  let b=&mut buf[..((n-out.len())*8).min(1<<21)];
  f.read_exact(b).unwrap();
  for r in b.chunks_exact(8){out.push(std::array::from_fn(|k|u16::from_le_bytes([r[2*k],r[2*k+1]])))}
 }out
}
fn sim<R:XofReader>(s:&mut Simulator<R>,x:&mut SimExecState,v:&[Row]){
 for chunk in v.chunks(16384){
 let z:Vec<_>=chunk.iter().map(|&r|pa::row_to_op(r)).collect();s.apply_chunk(x,z.iter());
 }}
fn e0()->Vec<Row>{
 let mut v=Vec::with_capacity(55_234_529);
 let tr=pa::lzma::decode(include_bytes!("data/e0.trc.lzma")).unwrap();
 pa::e0::emit(&tr,include_bytes!("e0/scan.map"),249,&mut v);v
}
fn xof(label:&[u8])->impl XofReader{
 let mut h=Shake256::default();h.update(b"t125-track2d-e18-20261213-v1");h.update(label);h.finalize_xof()
}
#[test]#[ignore]
fn points(){
 let mut h=Shake256::default();h.update(b"t125-track2d-e18-20261213-v1");h.update(b"adds");
 let v=generate_test_points(&mut h.finalize_xof(),65536,8);
 let mut f=File::create("target/adds.bin").unwrap();
 for i in 0..v.targets.len(){
 for (x,y) in [v.targets[i],v.offsets[i],v.expected[i]]{for a in [x,y]{f.write_all(&a.to_le_bytes::<32>()).unwrap()}}
 }
}
fn snapshot<R:XofReader>(s:&Simulator<R>,i:usize,part:&str){
 let mut f=File::create(format!("target/{i}-{part}")).unwrap();
 for v in s.qubits.iter().chain(&s.bits).chain([&s.phase]){f.write_all(&v.to_le_bytes()).unwrap()}
 eprintln!("{i} {part} live={} phase={:x}",s.qubits.iter().filter(|&&w|w!=0).count(),s.phase);
}
#[test]#[ignore]
fn original(){
 let mut x=xof(b"sim");let mut s=Simulator::new(633,65536,&mut x);
 let mut st=SimExecState::new();
 let mut h=Shake256::default();h.update(b"t125-track2d-e18-20261213-v1");h.update(b"stock");
 let p=generate_test_points(&mut h.finalize_xof(),64,8);
 for i in 0..64{
 for j in 0..256{
  for (r,z) in [p.targets[i].0,p.targets[i].1,p.offsets[i].0,p.offsets[i].1].into_iter().enumerate(){
   let t=if r<2{&mut s.qubits}else{&mut s.bits};
   t[256*(r%2)+j]|=(z.bit(j) as u64)<<i;
  }
 }}
 for i in [0,1,16,2,17,3,4,5,18,6,7,8,9,19,10,11,12,20,13,14,15]{
  let mut v=vec![];
  match i{
   16=>{v=e0();store(i,&v)},
   17=>pa::e1::emit(&mut v),19=>pa::e5::emit(&mut v),
   18=>{let tr=pa::lzma::decode(include_bytes!("data/f18.trc.lzma")).unwrap();pa::f18::emit(&tr,include_bytes!("f18/map.bin"),235,&mut v)},
   20=>{let tr=pa::lzma::decode(include_bytes!("data/fp17.trc.lzma")).unwrap();pa::fp17::emit(&tr,include_bytes!("fp17/map.bin"),231,&mut v)},
   _=>v=load(i)
  }
  eprintln!("piece {i} len={}",v.len());
  if let Some(c)=walk_anchor_for(PieceId::Patch(i)){
   snapshot(&s,i,"in");
   let n=c.walk_raw_end.unwrap_or(v.len());
   sim(&mut s,&mut st,&v[..n]);snapshot(&s,i,"walk");
   sim(&mut s,&mut st,&v[n..]);snapshot(&s,i,"out");
  }else{sim(&mut s,&mut st,&v);if i==16{snapshot(&s,1,"out")}}
 }
 let mut err=s.phase;for &q in &s.qubits[512..]{err|=q}
 for i in 0..64 {for j in 0..256{
  for(r,z)in [p.expected[i].0,p.expected[i].1].into_iter().enumerate(){err|=(((s.qubits[r*256+j]>>i)&1)^z.bit(j) as u64)<<i;}
 }}
 eprintln!("STOCK err={err:016x}");assert_eq!(err,0);
}
fn snap(i:usize,k:&str)->Vec<u64>{
 std::fs::read(format!("target/{i}-{k}")).unwrap().chunks_exact(8).map(|b|u64::from_le_bytes(b.try_into().unwrap())).collect()
}
fn restore<R:XofReader>(s:&mut Simulator<R>,i:usize){
 let p=snap(i,"in");s.qubits.copy_from_slice(&p[..633]);s.bits.copy_from_slice(&p[633..633+65536]);s.phase=p[633+65536];
}
struct Coupled<R:XofReader,S:XofReader>{base:R,extra:S,coin:usize,inject:Vec<usize>}
impl<R:XofReader,S:XofReader> XofReader for Coupled<R,S>{
 fn read(&mut self,b:&mut[u8]){assert_eq!(b.len(),8);if self.inject.contains(&self.coin){self.extra.read(b)}else{self.base.read(b)}self.coin+=1}
}
#[test]#[ignore]
fn route(){
 let mut bad=0;
 for i in [1,7,9,14]{
 let mut v=load(i);let id=PieceId::Patch(i);let cfg=walk_anchor_for(id).unwrap();
 let mut coins=xof(b"paired");let mut a=Simulator::new(633,65536,&mut coins);restore(&mut a,i);
 sim(&mut a,&mut SimExecState::new(),&v[..cfg.walk_raw_end.unwrap_or(v.len())]);
 let rc=cut_walk_route_c(id,&mut v,&cfg,628);v.truncate(rc.walk_end_after);
 let mut inj=vec![];let mut n=0;
 for r in &v[..60050]{if r[0]==12{if (cfg.bit_base..cfg.bit_base+5).contains(&r[2]){inj.push(n)}n+=1}}
 assert_eq!(inj.len(),5);
 let mut stream=Coupled{base:xof(b"paired"),extra:xof(b"hmr"),coin:0,inject:inj};
 let mut b=Simulator::new(633,65536,&mut stream);restore(&mut b,i);
 let mut moves=vec![];
 for (j,&park) in super::parking(i).iter().enumerate(){
 assert_eq!(b.qubits[park as usize],0);
 b.qubits.swap(628+j,park as usize);moves.push((628+j,park));
 }
 assert!(b.qubits[628..].iter().all(|&x|x==0));
 let old=v.len();super::adapt_entry(i,&rc,&mut v);
 sim(&mut b,&mut SimExecState::new(),&v);
 let mut err=0;let mut qd=vec![];
 for j in 0..633{if !(494..499).contains(&j){
 let e=a.qubits[j]^b.qubits[rc.exit_lane_map[j] as usize];err|=e;if e!=0{qd.push(j)}
 }}
 let mut phase=a.phase^b.phase;let debt=phase;
 for &(q,k) in &rc.hmr_bits{phase^=a.qubits[q as usize]&b.bits[k as usize]}
 let mut cl=0;
 for j in 0..65536{if !(cfg.bit_base as usize..cfg.bit_base as usize+5).contains(&j){cl|=a.bits[j]^b.bits[j]}}
 eprintln!("ROUTE {i} moved={moves:?} tmp={:?} added={} raw={} max={} err={err:016x} qd={} first={:?} debt={debt:016x} residual={phase:016x} cl={cl:016x}",rc.prefix_temp_hosts,v.len()-old,v.len(),rc.max_q_after,qd.len(),&qd[..qd.len().min(8)]);
 bad|=err|phase|cl;
 snapshot(&b,i,"cut");
 }
 assert_eq!(bad,0);
}
}
use super::{Row,NONE,cuts_walks::WalkCutReceipt};
/// Entry permutation. Logical 628..632 must arrive in these zero-workspace slots.
pub fn parking(i:usize)->&'static [u16]{
 match i{1=>&[],7|14=>&[129,130,131,132,133],9=>&[619,620,621,616,617],_=>panic!("unexpected piece")}
}
/// Apply to the cut prefix only, before appending the new scan.
pub fn adapt_entry(i:usize,rc:&WalkCutReceipt,v:&mut Vec<Row>){
 assert_eq!(rc.target_width,628);assert_eq!(v.len(),rc.walk_end_after);
 if i==1{return}
 let mut at=0;
 if i==9{
 assert_eq!(rc.prefix_temp_hosts,[(628,549),(629,550)]);
 // Both nominal temps are live in the source Patch 8 output. Give them new hosts.
 let end=v.iter().position(|r|r[0]==12 && r[2]==64016).unwrap()+7;
 for r in &mut v[..end]{
 let nq=super::qubits(r[0]);for q in r.iter_mut().skip(1).take(nq){
 assert!(!parking(i).contains(q));
 if *q==549{*q=619}else if *q==550{*q=620}
 }}
 at=2;
 }
 let n=5-at;
 let mut swaps=vec![];
 for j in at..5{
 let a=parking(i)[j];let b=494+j as u16;
 assert_eq!(v[j-at],[12,b,rc.hmr_bits[j].1,NONE]);
 swaps.extend([[8,a,b,NONE],[8,b,a,NONE],[8,a,b,NONE]]);
 }
 v.splice(n..n,swaps);
}

use super::{cl::{Cl,Big,p256},walkscan_rns::{Rns,Form,Term,Cst,Prog,Rtk},walkscan_vm::Vm};
fn weights_neg2_max(count:usize,br:usize,neg_exp:usize,max_p:u32)->Vec<(u32,[u64;10])>{
 // S=floor((2^-neg_exp mod p) M / p). Mod l, S=-R/p with R=M*2^-neg_exp mod p.
 let ps:Vec<u32>=(3..=max_p).rev().filter(|&x|(2..x).all(|d|x%d!=0)).take(count).collect();
 let p=p256();let mut r=Big::from_u64(1);
 for &q in &ps {
  let mut a=r; r=Big::from_u64(0);
  for j in 0..10{
   if q>>j&1==1{r=r.add(&a);if !r.lt(&p){r=r.sub(&p)}}
   a=a.shl(1);if !a.lt(&p){a=a.sub(&p)}
   a.0.truncate(4);r.0.truncate(4);
  }}
 for _ in 0..neg_exp{
  if r.bit(0){r=r.add(&p)}
  let mut c=0;for x in r.0.iter_mut().rev(){let n=*x<<63;*x=(*x>>1)|c;c=n}
  r.0.truncate(4);
 }
 ps.iter().map(|&l|{
  let md=|z:&Big|->u64{(0..z.bitlen()).rev().fold(0,|s,j|(s*2+z.bit(j) as u64)%l as u64)};
  let m=l as u64;
  let den=ps.iter().filter(|&&x|x!=l).fold(md(&p),|s,&x|s*x as u64%m);
  let c=(0..m).find(|a|(a*den+md(&r))%m==0).unwrap();
  (l,std::array::from_fn(|j|{let cj=((c as u128)<<j)%(m as u128);(((cj<<br)+(m as u128)/2)/(m as u128)) as u64}))
 }).collect()
}
fn weights_neg2(count:usize,br:usize,neg_exp:usize)->Vec<(u32,[u64;10])>{weights_neg2_max(count,br,neg_exp,1021)}
fn weights(count:usize,br:usize)->Vec<(u32,[u64;10])>{weights_neg2(count,br,222)}
fn pow2_neg_mod_p(neg_exp:usize)->Big{
 let p=p256();let mut r=Big::from_u64(1);
 for _ in 0..neg_exp{
  if r.bit(0){r=r.add(&p)}
  let mut c=0;for x in r.0.iter_mut().rev(){let n=*x<<63;*x=(*x>>1)|c;c=n}
  r.0.truncate(4);
 }
 r
}
fn pow2_mod(exp:usize,m:u32)->u32{
 let mut r=1u64;for _ in 0..exp{r=(r*2)%(m as u64)}r as u32
}
fn round_div_p(val:&Big,br:usize)->u64{
 let p=p256();let mut rem=val.clone();let mut q=0u64;
 for _ in 0..br{
  rem=rem.shl(1);q<<=1;
  if !rem.lt(&p){rem=rem.sub(&p);q|=1}
 }
 rem=rem.shl(1);if !rem.lt(&p){q=q.wrapping_add(1)}
 q&((1u64<<br)-1)
}
fn inject_chunked(vm:&mut Vm,acc:&[u16],q:u16,value:u64,tmp:&[u16],pad:&[u16],z:u16){
 let cw=tmp.len();let mut sh=0;
 while sh<acc.len(){
  let n=(acc.len()-sh).min(cw);
  let mut any=false;
  for j in 0..n{if (value>>(sh+j))&1!=0{vm.cx(q,tmp[j]);any=true}}
  if any{
   add_shifted(vm,acc,&tmp[..n],sh,pad,z);
   for j in 0..n{if (value>>(sh+j))&1!=0{vm.cx(q,tmp[j])}}
  }
  sh+=cw;
 }
}
fn add_krt_chunked(vm:&mut Vm,acc:&[u16],ids:&[u32],tmp:&[u16],pad:&[u16],z:u16){
 let cw=tmp.len();let mut sh=0;
 while sh<acc.len(){
  let n=(acc.len()-sh).min(cw);
  vm.krt(&tmp[..n],&ids[sh..sh+n],-1);
  add_shifted(vm,acc,&tmp[..n],sh,pad,z);
  vm.krt(&tmp[..n],&ids[sh..sh+n],-1);
  sh+=cw;
 }
}
// Controlled classical constant addition (direct when enough clean scratch is free).
fn inject_direct(vm:&mut Vm,acc:&[u16],q:u16,value:u64,t:&[u16]){
 let n=acc.len();let tmp=&t[..n];let z=t[n];
 for(j,&y)in tmp.iter().enumerate(){if value>>j&1!=0{vm.cx(q,y)}}
 vm.add(tmp,acc,z,-1,-1);
 for(j,&y)in tmp.iter().enumerate(){if value>>j&1!=0{vm.cx(q,y)}}
}
// Uncontrolled runtime-classical-bit addition into even-length `acc` (2-way split).
fn add_krt_split(vm:&mut Vm,acc:&[u16],ids:&[u32],t:&[u16]){
 let n=acc.len()/2;assert_eq!(acc.len(),2*n);assert_eq!(ids.len(),2*n);
 let (a,b)=acc.split_at(n);let tmp=&t[..n];let z=t[n];let f=t[n+1];
 vm.krt(tmp,&ids[..n],-1);vm.carry(tmp,a,z,f,-1);vm.krt(tmp,&ids[..n],-1);
 vm.krt(tmp,&ids[n..],-1);vm.add(tmp,b,f,-1,-1);vm.krt(tmp,&ids[n..],-1);
 vm.krt(tmp,&ids[..n],-1);vm.carry(tmp,a,z,f,-1);vm.add(tmp,a,z,-1,-1);vm.krt(tmp,&ids[..n],-1);
}
// Exact mod 2^|dst|: dst += zero_extend(src) << sh using dirty `pad` disjoint from dst[sh..], src, z.
fn add_shifted(vm:&mut Vm,dst:&[u16],src:&[u16],sh:usize,pad:&[u16],z:u16){
 if sh>=dst.len(){return}
 let w=dst.len()-sh;
 if src.len()>=w{vm.add(&src[..w],&dst[sh..],z,-1,-1);return}
 let p=w-src.len();
 let mut a=Vec::with_capacity(w);a.extend_from_slice(src);a.extend_from_slice(&pad[..p]);
 vm.add(&a,&dst[sh..],z,-1,-1);
 vm.sub(&pad[..p],&dst[sh+src.len()..],z,-1,-1);
}
fn sub_shifted(vm:&mut Vm,dst:&[u16],src:&[u16],sh:usize,pad:&[u16],z:u16){
 if sh>=dst.len(){return}
 let w=dst.len()-sh;
 if src.len()>=w{vm.sub(&src[..w],&dst[sh..],z,-1,-1);return}
 let p=w-src.len();
 let mut a=Vec::with_capacity(w);a.extend_from_slice(src);a.extend_from_slice(&pad[..p]);
 vm.sub(&a,&dst[sh..],z,-1,-1);
 vm.add(&pad[..p],&dst[sh+src.len()..],z,-1,-1);
}
// Controlled classical constant addition supporting even or odd `acc.len()`.
fn inject(vm:&mut Vm,acc:&[u16],q:u16,value:u64,t:&[u16]){
 let n1=acc.len()/2;let n2=acc.len()-n1;let (a,b)=acc.split_at(n1);
 let tmp1=&t[..n1];let tmp2=&t[..n2];let z=t[n2];let f=t[n2+1];
 let load=|v:&mut Vm,tmp:&[u16],off:usize|{for(j,&y)in tmp.iter().enumerate(){if value>>(j+off)&1!=0{v.cx(q,y)}}};
 load(vm,tmp1,0);vm.carry(tmp1,a,z,f,-1);load(vm,tmp1,0);
 load(vm,tmp2,n1);vm.add(tmp2,b,f,-1,-1);load(vm,tmp2,n1);
 load(vm,tmp1,0);vm.carry(tmp1,a,z,f,-1);vm.add(tmp1,a,z,-1,-1);load(vm,tmp1,0);
}
fn add_krt_ctl_chunked(vm:&mut Vm,acc:&[u16],ids:&[u32],ctl:u16,tmp:&[u16],pad:&[u16],z:u16){
 let cw=tmp.len();let mut sh=0;
 while sh<acc.len(){
  let n=(acc.len()-sh).min(cw);
  vm.krt(&tmp[..n],&ids[sh..sh+n],ctl as i32);
  add_shifted(vm,acc,&tmp[..n],sh,pad,z);
  vm.krt(&tmp[..n],&ids[sh..sh+n],ctl as i32);
  sh+=cw;
 }
}
fn add_shifted_ctl(vm:&mut Vm,dst:&[u16],src:&[u16],sh:usize,ctl:u16,pad:&[u16],_z:u16,sub:bool){
 if sh>=dst.len(){return}
 let w=dst.len()-sh;
 if src.len()>=w{
  if sub{vm.ttk_ctrl_sub(ctl,&src[..w],&dst[sh..])}else{vm.ttk_ctrl_add(ctl,&src[..w],&dst[sh..],_z,-1)}
  return;
 }
 let p=w-src.len();
 let mut a=Vec::with_capacity(w);a.extend_from_slice(src);a.extend_from_slice(&pad[..p]);
 if sub{
  vm.ttk_ctrl_sub(ctl,&a,&dst[sh..]);
  vm.ttk_ctrl_add(ctl,&pad[..p],&dst[sh+src.len()..],_z,-1);
 }else{
  vm.ttk_ctrl_add(ctl,&a,&dst[sh..],_z,-1);
  vm.ttk_ctrl_sub(ctl,&pad[..p],&dst[sh+src.len()..]);
 }
}
fn build_bp_naf(v_br:usize)->Vec<Vec<(usize,i8)>>{
 // NAF of R_m = round(((2^(m-109) mod p) * 2^(127 + v_br)) / p) for m = 0..375.
 let p=p256();let total_bits=127+v_br;
 let mut cur=pow2_neg_mod_p(109);
 let mut out=Vec::with_capacity(375);
 for _ in 0..375{
  let mut rem=cur.clone();
  let mut q_bits=vec![0u8;total_bits+2];
  for j in (0..total_bits).rev(){
   rem=rem.shl(1);
   if !rem.lt(&p){rem=rem.sub(&p);q_bits[j]=1}
  }
  rem=rem.shl(1);
  if !rem.lt(&p){
   let mut c=1u8;
   for x in q_bits.iter_mut(){let s=*x+c;*x=s&1;c=s>>1;if c==0{break}}
  }
  // Convert q_bits (LE) to NAF:
  let mut digs=Vec::new();
  let mut pos=0usize;let mut carry=0i8;
  while pos<q_bits.len(){
   let cur_b=(q_bits[pos] as i8)+carry;
   if cur_b==0{carry=0}
   else if cur_b==2{carry=1}
   else{
    // odd (+1): peek next bit
    let nxt=if pos+1<q_bits.len(){q_bits[pos+1] as i8}else{0};
    if nxt==1{digs.push((pos,-1));carry=1}else{digs.push((pos,1));carry=0}
   }
   pos+=1;
  }
  if carry!=0{digs.push((pos,carry))}
  out.push(digs);
  cur=cur.shl(1);if !cur.lt(&p){cur=cur.sub(&p)}
  cur.0.truncate(4);
 }
 out
}
pub const BP_T_LANES:[u16;127]=[513,507,515,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,509,532,533,534,535,536,537,538,539,540,541,542,543,544,531,514,510,511,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,548,547,546,545,626,627,494,495,496,497,498,499,500,501,502,503,625,624];
pub const BP_OUT_LANES:[u16;18]=[244,245,246,247,248,249,250,251,252,253,504,505,506,623,622,512,255,254];
pub const BP_REPAY:[u16;18]=[64016,64017,64018,64019,64020,11883,11875,11867,11859,11851,11346,11347,11348,11349,11350,11351,11352,11353];
fn bp_rns_y(vm:&mut Vm,cl:&mut Cl,cl_mark:usize,c1:&[u16],c2:&[u16],c3:&[u16],acc:&[u16],sp:&[u16],rev:bool){
 let mut tables=weights_neg2(84,39,348);if rev{tables.reverse()}
 for (l,w) in tables{
  let k=10;let mut rtq=std::collections::VecDeque::new();
  let r1=cl.residue(&mut |g|vm.rec(g),c1,l as u64,k);
  let r2=cl.residue(&mut |g|vm.rec(g),c2,l as u64,k);
  let mut ks_ids:Vec<Vec<u32>>=Vec::with_capacity(k);
  ks_ids.push(r2.iter().map(|&x|x as u32+2).collect());
  for j in 1..k{
   let cp=cl.vec(k);for i in 0..k{cl.xor_pub(&mut |g|vm.rec(g),cp[i],r2[i])}
   let rj=cl.mul_const_small(&mut |g|vm.rec(g),&cp,1u64<<j,l as u64,k);
   ks_ids.push(rj.iter().map(|&x|x as u32+2).collect());
  }
  let r3=cl.residue(&mut |g|vm.rec(g),c3,l as u64,k);
  let mk_c2=||ks_ids.iter().map(|ids|Rtk{ids:ids.clone(),neg:false}).collect::<Vec<_>>();
  let mk_c3=||vec![Rtk{ids:r3.iter().map(|&x|x as u32+2).collect(),neg:true}];
  let mk_c1=||vec![Rtk{ids:r1.iter().map(|&x|x as u32+2).collect(),neg:true}];
  // kind=2 pops: c2, c3 (mk t2), c2, c3 (un t2), c1 (mk_sq_fast t1; un_blk replays block)!
  rtq.push_back(mk_c2());rtq.push_back(mk_c3());
  rtq.push_back(mk_c2());rtq.push_back(mk_c3());
  rtq.push_back(mk_c1());
  let h=&sp[23..33];
  let mut r=Rns{k,c0:sp[0],f:sp[1],ext:sp[2],sigma:508,scr:sp[3..14].to_vec(),scrx:sp[14..20].to_vec(),lk:sp[20..23].to_vec(),m:4,l,free:sp[33..].to_vec(),gar:Default::default(),rtq};
  let f_lam=Form{terms:vec![Term{r:(256..494).collect(),coef:1,sig:false}],k0:Cst::None,lazy:true};
  let f_nu=Form{terms:vec![Term{r:BP_T_LANES.to_vec(),coef:1,sig:true}],k0:Cst::None,lazy:true};
  let f_rho=Form{terms:vec![Term{r:(0..129).collect(),coef:1,sig:false}],k0:Cst::None,lazy:true};
  vm.cap_begin();
  r.prog(vm,h,&Prog{kind:2,forms:vec![f_lam,f_nu,f_rho],c:vec![Cst::Rt,Cst::Rt,Cst::Rt],raw:vec![],sig:false});
  let prog=vm.cap_end();vm.play(&prog,false);
  vm.cap_begin();
  for j in 0..k{inject(vm,acc,h[j],w[j],sp)}
  let add=vm.cap_end();vm.play(&add,rev);vm.play(&prog,true);
  cl.release(&mut |g|vm.rec(g),cl_mark);
 }
}
fn bp_v_eval(vm:&mut Vm,v_clean:&[u16],c2_top:&[Vec<u32>],nafs:&[Vec<(usize,i8)>],sp:&[u16],pad:&[u16],rev:bool){
 // Exact 64-bit V = K_{B'}_v * (c2 * v^2 + (-1)^sig * 2 * s * |v| * l_0) / p (0 V-RNS primes!).
 assert_eq!(v_clean.len(),64);assert!(sp.len()>=26);
 let cnt_all=&sp[0..8];let t=sp[8];let anc=&sp[9..16];
 let tmp=&sp[8..24];let z_inj=sp[24];let z_neg=sp[0];
 let sub1=|vm:&mut Vm,rev:bool|{
  let mut diags:Vec<usize>=(0..=252).collect();
  if rev{diags.reverse()}
  for d in diags{
   let has_sq=(d&1)==0;
   let (i0,i1,has_pairs)=if d>=2{let sm=d-1;let a=sm.saturating_sub(126);let b=(sm-1)/2;(a,b.min(126),a<=b.min(126))}else{(0,0,false)};
   let np=(has_sq as usize)+if has_pairs{i1-i0+1}else{0};
   if np==0{continue}
   let w_d=(usize::BITS-np.leading_zeros()) as usize;
   let cnt=&cnt_all[..w_d];
   vm.cap_begin();
   let mut step=0usize;
   if has_sq{step+=1;let cw=(usize::BITS-step.leading_zeros()) as usize;vm.cinc_clean(BP_T_LANES[d/2],&cnt[..cw],&anc[..cw.saturating_sub(1)])}
   if has_pairs{
    let sm=d-1;
    for i in i0..=i1{
     let j=sm-i;
     step+=1;let cw=(usize::BITS-step.leading_zeros()) as usize;
     vm.ccx(BP_T_LANES[i],BP_T_LANES[j],t);
     vm.cinc_clean(t,&cnt[..cw],&anc[..cw.saturating_sub(1)]);
     vm.ccx(BP_T_LANES[i],BP_T_LANES[j],t);
    }
   }
   let pop=vm.cap_end();vm.play(&pop,false);
   vm.cap_begin();
   for b in 0..w_d{add_krt_ctl_chunked(vm,v_clean,&c2_top[d+b],cnt[b],tmp,pad,z_inj)}
   let add=vm.cap_end();vm.play(&add,rev);vm.play(&pop,true);
  }
 };
 let neg_v=|vm:&mut Vm|{
  vm.fan(508,v_clean);
  vm.add(&pad[..64],v_clean,508,-1,-1);
  vm.sub(&pad[..64],v_clean,z_neg,-1,-1);
 };
 let sub2=|vm:&mut Vm,rev:bool|{
  let mut diags:Vec<usize>=(0..366).collect();
  if rev{diags.reverse()}
  for d in diags{
   let i0=d.saturating_sub(237);let i1=d.min(128);
   let np=i1-i0+1;
   let w_d=(usize::BITS-np.leading_zeros()) as usize;
   let cnt=&cnt_all[..w_d];
   vm.cap_begin();
   for (step,i) in (i0..=i1).enumerate(){
    let j=d-i;
    let cw=(usize::BITS-(step+1).leading_zeros()) as usize;
    vm.ccx(i as u16,(256+j) as u16,t);
    vm.cinc_clean(t,&cnt[..cw],&anc[..cw.saturating_sub(1)]);
    vm.ccx(i as u16,(256+j) as u16,t);
   }
   let pop=vm.cap_end();vm.play(&pop,false);
   vm.cap_begin();
   for b in 0..w_d{
    for &(pos,sign) in &nafs[d+b]{
     if pos==0{continue}
     let is_sub=sign<0;
     if pos>=127{
      let sh=pos-127;
      if sh<64{add_shifted_ctl(vm,v_clean,&BP_T_LANES[..64-sh],sh,cnt[b],pad,z_inj,is_sub)}
     }else{
      let drop=127-pos;
      add_shifted_ctl(vm,v_clean,&BP_T_LANES[drop..127],0,cnt[b],pad,z_inj,is_sub);
     }
    }
   }
   let add=vm.cap_end();vm.play(&add,rev);vm.play(&pop,true);
  }
 };
 if !rev{
  sub1(vm,false);
  neg_v(vm);
  sub2(vm,false);
  neg_v(vm);
 }else{
  neg_v(vm);
  sub2(vm,true);
  neg_v(vm);
  sub1(vm,true);
 }
}
fn cswap(vm:&mut Vm,ctl:u16,a:u16,b:u16){vm.cx(b,a);vm.ccx(ctl,a,b);vm.cx(b,a)}
/// Reversible in-place q0..128 <- (s * vv) mod 2^128 using gcd(s, |vv|) = 1, 2 clean lanes (ev, tmp_s127), clean z, sig=508.
fn bp_sv_inplace(vm:&mut Vm,ev:u16,tmp_s127:u16,pad128:&[u16],z:u16){
 let s:Vec<u16>=(0..128).collect();
 // ev = 1 iff |vv| is even (so s is guaranteed odd!).
 vm.x(ev);vm.cx(BP_T_LANES[0],ev);
 for j in 0..127{cswap(vm,ev,s[j],BP_T_LANES[j])}
 cswap(vm,ev,s[127],tmp_s127);
 // Now BP_T_LANES[0] == 1 (odd!): s <- s * BP_T_LANES mod 2^128 in-place!
 for i in (1..127).rev(){
  let len=127-i;
  vm.ttk_ctrl_add(s[i],&BP_T_LANES[1..1+len],&s[i+1..128],z,-1);
 }
 vm.ttk_ctrl_add(s[0],&BP_T_LANES[1..127],&s[1..127],z,s[127] as i32);
 // Apply sign (sig=508: 1 iff vv < 0): 2's complement negate s[0..128].
 vm.fan(508,&s);
 vm.add(pad128,&s,508,-1,-1);
 vm.sub(pad128,&s,z,-1,-1);
}
/// P9 (Scan B'), exact NAF-diagonal-V centered blocked in-place Z/2^72Z sweep (w=32, B_in=40, M=32, Y_clean=39, V_clean=64, ctr_lo=4 + top-14 Y[58..72]).
/// Inputs: q0..129 = s, q256..494 = l_0, BP_T_LANES = |vv|, q508 = nsig_t. Outputs: BP_OUT_LANES = l[238..256] + 18 Z repays.
pub const WS_MBU_BIT: u16 = 62_550;
/// Default Row B bounded MBU ancilla caps per walk scan (`BP=22` incl. `+233k` post_pass Ncomp bonus, `I=7`, `IP=0` -> `+7.835M` Hmr, keeping total circuit `Hmr ~19.23M <= 19.50M` with `+265k` margin!).
pub const WS_MBU_CAP_BP: usize = 22;
pub const WS_MBU_CAP_I: usize = 7;
pub const WS_MBU_CAP_IP: usize = 0;

pub fn emit_bp(out:&mut dyn FnMut(Row)){ emit_bp_cfg(out, WS_MBU_CAP_BP); }
pub fn emit_bp_cfg(out:&mut dyn FnMut(Row), mcx_mbu_cap: usize){
 let mut v=Vm::new(out,0);
 // Flip q508: nsig_t (1 iff vv>=0) -> sig (1 iff vv<0). Restored at end!
 v.x(508);
 let ctr_lo=&BP_OUT_LANES[0..4]; // 244..248
 // Zero exit swaps: y_clean[0..25] = 25 temp clean qubits, y_clean[25..39] = BP_OUT_LANES[4..18] (top 14 bits of Y!).
 let pool:Vec<u16>=(129u16..244).collect();
 let mut y_clean:Vec<u16>=Vec::with_capacity(39);
 y_clean.extend_from_slice(&pool[0..25]);
 y_clean.extend_from_slice(&BP_OUT_LANES[4..18]);
 let rest=&pool[25..115]; // 90 clean qubits disjoint from ctr_lo and y_clean!
 let v_clean=&rest[0..64];  // 64 clean bits!
 let sp_v=&rest[64..90];    // 26 clean qubits disjoint from ctr_lo, y_clean, v_clean!
 let sp_y=rest;             // 90 clean qubits disjoint from ctr_lo, y_clean!
 let z=sp_v[0];let hit=sp_v[1];let ev=sp_v[2];let tmp_s127=sp_v[3];
 let y_reg:Vec<u16>=(256..256+33).chain(y_clean.iter().copied()).collect();
 let v_reg:Vec<u16>=(256+33..256+41).chain(v_clean.iter().copied()).collect();
 let a72:Vec<u16>=(55..127).collect();
 let ka72:Vec<u16>=(56..128).collect();
 let pad:Vec<u16>=(256+50..256+178).collect(); // 128 dirty bits of l_0 disjoint from Y_lo, V_lo, s, v!

 // Classical setup in Cl[2] (25200..51700), strictly disjoint from protected Cl[0] (14400..20900).
 let mut cl=Cl::new(25200,51700);let cl_start=cl.next;
 let a_cl:Vec<u16>=(0..256).collect();let b_cl:Vec<u16>=(256..512).collect();
 let c1=cl.mul_small(&mut |g|v.rec(g),&a_cl,&Big::from_u64(3));
 let c1=cl.keep(&mut |g|v.rec(g),cl_start,&c1);
 let m1=cl.next;
 let c2=cl.mul_small(&mut |g|v.rec(g),&b_cl,&Big::from_u64(2));
 let c2=cl.keep(&mut |g|v.rec(g),m1,&c2);
 let m2=cl.next;
 let c3=cl.mulp(&mut |g|v.rec(g),&c1,&a_cl);
 let c3=cl.keep(&mut |g|v.rec(g),m2,&c3);
 let cl_mark=cl.next;

 // 1. Clean-only Y RNS (84 primes, kind=2, all lazy=true, br=39) into y_clean!
 bp_rns_y(&mut v,&mut cl,cl_mark,&c1,&c2,&c3,&y_clean,sp_y,false);

 // 2. Precompute c2_top[0..261] (64 bits each of 2^(m-110)*c2 mod p) in Cl[2], then exact V into v_clean!
 let mut c2_top:Vec<Vec<u32>>=Vec::with_capacity(261);
 let kv_c2=cl.mul_constp(&mut |g|v.rec(g),&c2,&pow2_neg_mod_p(110));
 let cur=cl.keep(&mut |g|v.rec(g),cl_mark,&kv_c2);
 for m in 0..261{
  let slot=cl.vec(64);
  for j in 0..64{cl.xor_pub(&mut |g|v.rec(g),slot[j],cur[192+j])}
  c2_top.push(slot.iter().map(|&x|x as u32+2).collect());
  if m+1<261{
   let nxt_mark=cl.next;
   let dbl=cl.addp(&mut |g|v.rec(g),&cur,&cur);
   for j in 0..256{v.rec([4,cur[j],NONE,NONE]);cl.xor_pub(&mut |g|v.rec(g),cur[j],dbl[j])}
   cl.release(&mut |g|v.rec(g),nxt_mark);
  }
 }
 let nafs=build_bp_naf(64);
 bp_v_eval(&mut v,v_clean,&c2_top,&nafs,sp_v,&pad,false);

 // 3. In-place q0..128 <- (s * vv) mod 2^128, then apply Y/V biases + ka72!
 v.cap_begin();
 bp_sv_inplace(&mut v,ev,tmp_s127,&pad,z);
 let sv_mul=v.cap_end();v.play(&sv_mul,false);
 // Y -= hw(2^39) + y_center(2^32) = (2^7 + 1)*2^32 (undone with add_shifted at step 6!)
 {
  let tmp=&sp_v[4..12];let zk=sp_v[12];
  v.x(tmp[0]);v.x(tmp[7]);sub_shifted(&mut v,&y_reg,&tmp[..8],32,&pad,zk);v.x(tmp[0]);v.x(tmp[7]);
 }
 v.cap_begin();
 {
  let tmp=&sp_v[4..12];let zk=sp_v[12];
  // V -= v_center(2^7)
  v.x(tmp[0]);sub_shifted(&mut v,&v_reg,&tmp[..1],7,&pad,zk);v.x(tmp[0]);
  // V += ka72
  v.add(&ka72,&v_reg,zk,-1,-1);
 }
 let v_tail=v.cap_end();v.play(&v_tail,false);

 // 4. Centered blocked quadratic sweep: 8192 blocks x M=32 inner steps (B_in=40, sh=32, ctr_lo=4 + top-14 Y[58..72]!).
 let y_hi=&y_reg[32..72];let v_hi=&v_reg[32..72];let a_hi=&a72[32..72];
 let v_lo=&v_reg[0..32];let a_lo=&a72[0..32];
 let top=&y_reg[40..72];
 let y_top14=&y_clean[25..39];
 let d14=&pad[..14];
 // Zero-drift block centering: V += 16*a_lo, Y -= 64*a_lo (exact inverse before unwind!).
 add_shifted(&mut v,&v_reg,a_lo,4,&pad,z);
 sub_shifted(&mut v,&y_reg,a_lo,6,&pad,z);
 let mbu_anc=&sp_v[4..4+mcx_mbu_cap.min(22)];
 for g in 0usize..8192{
  for j in 0usize..32{
   let k=g*32+j;
   v.mcx_clean_hmr(top,hit,z,mbu_anc,WS_MBU_BIT);
   let flip=(k^(k+1))&15;
   for b in 0..4{if (flip>>b)&1!=0{v.cx(hit,ctr_lo[b])}}
   if (k&15)==15{
    v.add(d14,y_top14,z,-1,-1);
    v.sub(d14,y_top14,hit,-1,-1);
   }
   v.add(v_hi,y_hi,z,-1,-1);
   v.add(a_hi,v_hi,z,-1,-1);
  }
  add_shifted(&mut v,&y_reg,v_lo,5,&pad,z);
  sub_shifted(&mut v,&y_reg,a_lo,4,&pad,z);
  add_shifted(&mut v,&v_reg,a_lo,5,&pad,z);
 }
 // Undo block centering before exact unwind:
 sub_shifted(&mut v,&v_reg,a_lo,4,&pad,z);
 add_shifted(&mut v,&y_reg,a_lo,6,&pad,z);

 // 5. Exact unwind from 2^18 back to 0: V restored bit-exact, Y differs only by +(kl>>4) * 2^58!
 v.x(hit);
 v.sub(&a72[..54],&v_reg[18..72],z,-1,-1);
 v.sub(&v_reg[..54],&y_reg[18..72],z,-1,-1);
 v.sub(&a72[..37],&y_reg[35..72],z,-1,-1);
 v.add(&a72[..55],&y_reg[17..72],z,-1,-1);

 // 6. Uncompute V tail, Y bias (+(2^7+1)*2^32), sv_mul, bp_v_eval, release c2_top, bp_rns_y, repay 18 Z!
 v.play(&v_tail,true);
 {
  let tmp=&sp_v[4..12];let zk=sp_v[12];
  v.x(tmp[0]);v.x(tmp[7]);add_shifted(&mut v,&y_reg,&tmp[..8],32,&pad,zk);v.x(tmp[0]);v.x(tmp[7]);
 }
 v.play(&sv_mul,true);
 bp_v_eval(&mut v,v_clean,&c2_top,&nafs,sp_v,&pad,true);
 cl.release(&mut |g|v.rec(g),cl_mark);
 bp_rns_y(&mut v,&mut cl,cl_mark,&c1,&c2,&c3,&y_clean,sp_y,true);
 cl.release(&mut |g|v.rec(g),cl_start);
 v.x(508);
 if !mbu_anc.is_empty(){v.rec([4,WS_MBU_BIT,NONE,NONE])}
 for (&q,b) in BP_OUT_LANES.iter().zip(BP_REPAY){v.rec([7,q,b,NONE])}
}
fn ip_rns(vm:&mut Vm,acc:&[u16],sp:&[u16],rev:bool){
 let mut cl=Cl::new(25200,51700);let start=cl.next;
 let mut tables=weights(87,38);if rev {tables.reverse()}
 for (l,w) in tables{
 let k=10;let mut rtq=std::collections::VecDeque::new();
 for off in [256u16,0]{
 let r=cl.residue(&mut |g|vm.rec(g),&(off..off+256).collect::<Vec<_>>(),l as u64,k);
 rtq.push_back(vec![Rtk{ids:r.iter().map(|&x|x as u32+2).collect(),neg:false}]);
 }
 let h=&sp[23..33];
 let mut r=Rns{k,c0:sp[0],f:sp[1],ext:sp[2],sigma:-1,scr:sp[3..14].to_vec(),scrx:sp[14..20].to_vec(),lk:sp[20..23].to_vec(),m:4,l,free:sp[33..].to_vec(),gar:Default::default(),rtq};
 let form=|range:std::ops::Range<u16>,coef|Form{terms:vec![Term{r:range.collect(),coef,sig:false}],k0:Cst::Rt,lazy:true};
 vm.cap_begin();
 r.prog(vm,h,&Prog{kind:4,forms:vec![form(256..494,l-1),form(0..256,1)],c:vec![],raw:vec![],sig:false});
 let prog=vm.cap_end();vm.play(&prog,false);
 vm.cap_begin();
 for j in 0..k{inject(vm,acc,h[j],w[j],sp)}
 let add=vm.cap_end();vm.play(&add,rev);vm.play(&prog,true);
 cl.release(&mut |g|vm.rec(g),start);
 }
}
pub const I_REPAY:[u16;18]=[64008,64009,64010,64011,64012,11882,11874,11866,11858,11850,11338,11339,11340,11341,11342,11343,11344,11345];
fn i_rns_y(vm:&mut Vm,cl:&mut Cl,cl_mark:usize,c1:&[u16],c2:&[u16],c3:&[u16],acc:&[u16],sp:&[u16],rev:bool){
 let mut tables=weights_neg2(85,38,476);if rev{tables.reverse()}
 for (l,w) in tables{
  let k=10;let mut rtq=std::collections::VecDeque::new();
  let r1=cl.residue(&mut |g|vm.rec(g),c1,l as u64,k);
  rtq.push_back(vec![Rtk{ids:r1.iter().map(|&x|x as u32+2).collect(),neg:true}]);
  let r2=cl.residue(&mut |g|vm.rec(g),c2,l as u64,k);
  let mut ks=Vec::with_capacity(k);
  ks.push(Rtk{ids:r2.iter().map(|&x|x as u32+2).collect(),neg:false});
  for j in 1..k{
   let cp=cl.vec(k);for i in 0..k{cl.xor_pub(&mut |g|vm.rec(g),cp[i],r2[i])}
   let rj=cl.mul_const_small(&mut |g|vm.rec(g),&cp,1u64<<j,l as u64,k);
   ks.push(Rtk{ids:rj.iter().map(|&x|x as u32+2).collect(),neg:false});
  }
  rtq.push_back(ks);
  let r3=cl.residue(&mut |g|vm.rec(g),c3,l as u64,k);
  rtq.push_back(vec![Rtk{ids:r3.iter().map(|&x|x as u32+2).collect(),neg:true}]);
  let h=&sp[23..33];
  let mut r=Rns{k,c0:sp[0],f:sp[1],ext:sp[2],sigma:-1,scr:sp[3..14].to_vec(),scrx:sp[14..20].to_vec(),lk:sp[20..23].to_vec(),m:4,l,free:sp[33..].to_vec(),gar:Default::default(),rtq};
  let f_lam=Form{terms:vec![Term{r:(256..494).collect(),coef:1,sig:false}],k0:Cst::None,lazy:true};
  let f_mu=Form{terms:vec![Term{r:(0..256).collect(),coef:1,sig:false}],k0:Cst::None,lazy:true};
  vm.cap_begin();
  r.prog(vm,h,&Prog{kind:3,forms:vec![f_lam,f_mu],c:vec![Cst::Rt,Cst::Rt,Cst::Rt],raw:vec![],sig:false});
  let prog=vm.cap_end();vm.play(&prog,false);
  vm.cap_begin();
  for j in 0..k{inject(vm,acc,h[j],w[j],sp)}
  let add=vm.cap_end();vm.play(&add,rev);vm.play(&prog,true);
  cl.release(&mut |g|vm.rec(g),cl_mark);
 }
}
fn i_diag_v(vm:&mut Vm,v_clean:&[u16],sp:&[u16],pad:&[u16],rev:bool){
 // Exact diagonal popcount of u * l_0 weighted by W(s,b) = round(((2^(s+b-237) mod p)*2^58)/p).
 // Uses 19 clean scratch qubits (strictly disjoint from ctr[18], y_clean[38], v_clean[58]).
 assert_eq!(v_clean.len(),58);assert!(sp.len()>=19);
 let p=p256();
 let mut cur=pow2_neg_mod_p(237);
 let mut w_pow=Vec::with_capacity(502);
 for _ in 0..502{
  w_pow.push(round_div_p(&cur,58));
  cur=cur.shl(1);if !cur.lt(&p){cur=cur.sub(&p)}
  cur.0.truncate(4);
 }
 let cnt_all=&sp[0..8];let t=sp[8];let anc=&sp[9..16];
 let tmp=&sp[8..18];let z_inj=sp[18];
 let mut diags:Vec<usize>=(0..493).collect();
 if rev{diags.reverse()}
 for s in diags{
  let i0=s.saturating_sub(237);let i1=s.min(255);
  let n_pairs=i1-i0+1;
  let w_s=(usize::BITS-n_pairs.leading_zeros()) as usize;
  let cnt=&cnt_all[..w_s];
  vm.cap_begin();
  for (step,i) in (i0..=i1).enumerate(){
   let j=s-i;
   let cw=(usize::BITS-(step+1).leading_zeros()) as usize;
   vm.ccx(i as u16,(256+j) as u16,t);
   vm.cinc_clean(t,&cnt[..cw],&anc[..cw.saturating_sub(1)]);
   vm.ccx(i as u16,(256+j) as u16,t);
  }
  let pop=vm.cap_end();
  vm.play(&pop,false);
  vm.cap_begin();
  for b in 0..w_s{inject_chunked(vm,v_clean,cnt[b],w_pow[s+b],tmp,pad,z_inj)}
  let add=vm.cap_end();
  vm.play(&add,rev);
  vm.play(&pop,true);
 }
}
/// P7 (Scan I), U3 exact-diagonal-V blocked in-place Z/2^72Z sweep (w=32, B_in=45, M=64, Y_clean=38, V_clean=58, 0 V-RNS!).
/// Inputs: q0..256 = u, q256..494 = l_0, q532 retained. Outputs: q494..512 = l[238..256] + 18 Z repays.
pub fn emit_i(out:&mut dyn FnMut(Row)){ emit_i_cfg(out, WS_MBU_CAP_I); }
pub fn emit_i_cfg(out:&mut dyn FnMut(Row), mcx_mbu_cap: usize){
 let mut v=Vm::new(out,0);
 let ctr:Vec<u16>=(494..512).collect();
 let pool:Vec<u16>=(512..628).filter(|&q|q!=532).collect();
 assert_eq!(pool.len(),115);
 let y_clean=&pool[0..38];
 let v_clean=&pool[38..96];
 let sp_v=&pool[96..115]; // 19 clean qubits strictly disjoint from ctr[18], y_clean[38], v_clean[58]!
 let sp_y=&pool[38..115]; // 77 clean qubits strictly disjoint from ctr[18], y_clean[38]!
 let z=sp_v[0];let hit=sp_v[1];
 let y_reg:Vec<u16>=(256..256+34).chain(y_clean.iter().copied()).collect();
 let v_reg:Vec<u16>=(256+34..256+48).chain(v_clean.iter().copied()).collect();
 let a72:Vec<u16>=(183..255).collect();
 let ka72:Vec<u16>=(184..256).collect();
 let pad:Vec<u16>=(0..60).collect();

 // Classical setup in Cl[2] (25200..51700), strictly disjoint from protected Cl[0] (14400..20900).
 let mut cl=Cl::new(25200,51700);let cl_start=cl.next;
 let a_cl:Vec<u16>=(0..256).collect();let b_cl:Vec<u16>=(256..512).collect();
 let c1=cl.mul_small(&mut |g|v.rec(g),&a_cl,&Big::from_u64(3));
 let c1=cl.keep(&mut |g|v.rec(g),cl_start,&c1);
 let m1=cl.next;
 let c2=cl.mul_small(&mut |g|v.rec(g),&b_cl,&Big::from_u64(2));
 let c2=cl.keep(&mut |g|v.rec(g),m1,&c2);
 let m2=cl.next;
 let c3=cl.mulp(&mut |g|v.rec(g),&c1,&a_cl);
 let c3=cl.keep(&mut |g|v.rec(g),m2,&c3);
 let m3=cl.next;
 let kb=cl.mul_constp(&mut |g|v.rec(g),&b_cl,&pow2_neg_mod_p(237));
 let kb=cl.keep(&mut |g|v.rec(g),m3,&kb);
 let cl_mark=cl.next;
 let kb72_ids:Vec<u32>=kb[184..256].iter().map(|&x|x as u32+2).collect();

 // 1. Clean-only Y RNS (85 primes, br=38) into y_clean (0 touch on u or l_0!).
 i_rns_y(&mut v,&mut cl,cl_mark,&c1,&c2,&c3,y_clean,sp_y,false);

 // 2. Clean-only exact diagonal V (493 diags, br=58) into v_clean (0 touch on u or l_0!).
 i_diag_v(&mut v,v_clean,sp_v,&pad,false);

 // 3. Attach dirty low bits (l_0[0..34] in Y, l_0[34..48] in V), apply biases + kb72 + ka72.
 v.cap_begin();
 {
  let tmp=&sp_v[0..18];let zk=sp_v[18];
  // Y -= hw(2^39) + y_center(2^33) = (2^6 + 1)*2^33
  v.x(tmp[0]);v.x(tmp[6]);sub_shifted(&mut v,&y_reg,&tmp[..7],33,&pad,zk);v.x(tmp[0]);v.x(tmp[6]);
  // V -= v_center(2^13)
  v.x(tmp[0]);sub_shifted(&mut v,&v_reg,&tmp[..1],13,&pad,zk);v.x(tmp[0]);
  // V += kb72 + ka72
  add_krt_chunked(&mut v,&v_reg,&kb72_ids,tmp,&pad,zk);
  v.add(&ka72,&v_reg,zk,-1,-1);
 }
 let bias_tail=v.cap_end();v.play(&bias_tail,false);

 // 4. Centered blocked quadratic sweep: 8192 blocks x M=32 inner steps (B_in=40, sh=32).
 let y_hi=&y_reg[32..72];let v_hi=&v_reg[32..72];let a_hi=&a72[32..72];
 let v_lo=&v_reg[0..32];let a_lo=&a72[0..32];
 let top=&y_reg[40..72];
 // Zero-drift block centering: V += 16*a_lo, Y -= 64*a_lo (exact inverse before unwind!).
 add_shifted(&mut v,&v_reg,a_lo,4,&pad,z);
 sub_shifted(&mut v,&y_reg,a_lo,6,&pad,z);
 let mbu_anc=&sp_v[2..2+mcx_mbu_cap.min(17)];
 for g in 0usize..8192{
  for j in 0usize..32{
   let k=g*32+j;
   v.mcx_clean_hmr(top,hit,z,mbu_anc,WS_MBU_BIT);
   for &b in ctr.iter().take((k.trailing_ones()+1) as usize){v.cx(hit,b)}
   v.add(v_hi,y_hi,z,-1,-1);
   v.add(a_hi,v_hi,z,-1,-1);
  }
  add_shifted(&mut v,&y_reg,v_lo,5,&pad,z);
  sub_shifted(&mut v,&y_reg,a_lo,4,&pad,z);
  add_shifted(&mut v,&v_reg,a_lo,5,&pad,z);
 }
 // Undo block centering before exact unwind:
 sub_shifted(&mut v,&v_reg,a_lo,4,&pad,z);
 add_shifted(&mut v,&y_reg,a_lo,6,&pad,z);

 // 5. Exact unwind from 2^18 back to 0: restores all 72 bits of Y and V bit-for-bit!
 v.x(hit);
 v.sub(&a72[..54],&v_reg[18..72],z,-1,-1);
 v.sub(&v_reg[..54],&y_reg[18..72],z,-1,-1);
 v.sub(&a72[..37],&y_reg[35..72],z,-1,-1);
 v.add(&a72[..55],&y_reg[17..72],z,-1,-1);

 // 6. Exact reverse uncompute: bias_tail -> i_diag_v -> i_rns_y -> Cl release -> 18 Z repays!
 v.play(&bias_tail,true);
 i_diag_v(&mut v,v_clean,sp_v,&pad,true);
 i_rns_y(&mut v,&mut cl,cl_mark,&c1,&c2,&c3,y_clean,sp_y,true);
 cl.release(&mut |g|v.rec(g),cl_start);
 if !mbu_anc.is_empty(){v.rec([4,WS_MBU_BIT,NONE,NONE])}
 for (&q,b) in ctr.iter().zip(I_REPAY){v.rec([7,q,b,NONE])}
}
pub const IP_REPAY:[u16;18]=[64024,64025,64026,64027,64028,11886,11878,11870,11862,11854,11839,11840,11841,11842,11843,11844,11845,11846];
/// P14, low m=Yout+b. Inputs q0..255 z, q256..493 m_low, q512 and q532 retained.
/// Blocked centered linear sweep: 4096 blocks x M=64 inner steps (B_in=40, sh=15, top 32 bits tested).
/// Paired 65,536-add check vs unblocked B55/M1: 0 FN / 4 FA, empty symmetric diff, max|e|/hw=0.7379, -21.55M RAW ops.
/// No access to the protected classical bank.
pub fn emit_ip(out:&mut dyn FnMut(Row)){ emit_ip_cfg(out, WS_MBU_CAP_IP); }
pub fn emit_ip_cfg(out:&mut dyn FnMut(Row), mcx_mbu_cap: usize){
 let mut v=Vm::new(out,0);
 let ctr:Vec<_>=(494..512).collect();
 let mut free:Vec<_>=(513..628).filter(|&q|q!=532&&q!=597).collect();
 free.insert(0,597);
 let (sp,hi)=free.split_at(76);let z=sp[0];let hit=sp[1];
 let vel=&sp[2..57];let acc:Vec<_>=sp[57..74].iter().chain(hi).copied().collect();
 let pad:Vec<u16>=(0..60).collect(); // read-only z[0..60], strictly disjoint from vel, acc, ctr, z, hit!
 v.xs(&acc[22..]);ip_rns(&mut v,hi,sp,false);
 // V=(m_low-b)2^17/p + 2^254/p. Take the difference of truncated coordinates.
 v.cap_begin();
 v.krt(vel,&(256+184..256+239).map(|j|j+2).collect::<Vec<u32>>(),-1);
 v.xs(vel);v.cx(vel[53],vel[54]);v.x(vel[53]);
 let mut a:Vec<_>=(256+184..494).collect();a.push(sp[74]);
 v.x(z);v.add(&a,vel,z,-1,-1);v.x(z);
 let prep=v.cap_end();v.play(&prep,false);
 let vel_lo=&vel[0..15];
 let vel_hi=&vel[15..55];
 let acc_hi=&acc[15..55];
 add_shifted(&mut v,&acc,vel_lo,5,&pad,z); // zero-drift centering: acc += 32 * vel_lo
 v.cap_begin();
 add_shifted(&mut v,&acc,vel_lo,6,&pad,z); // block reload: acc += 64 * vel_lo
 let blk_reload=v.cap_end();
 let mbu_anc=&sp[74..74+mcx_mbu_cap.min(2)];
 for g in 0usize..4096{
  for s in 0usize..64{
   let j=g*64+s;
   v.mcx_clean_hmr(&acc[23..],hit,z,mbu_anc,WS_MBU_BIT);
   for &b in ctr.iter().take((j.trailing_ones()+1) as usize){v.cx(hit,b)}
   v.add(vel_hi,acc_hi,z,-1,-1);v.x(vel[54]);
  }
  v.play(&blk_reload,false);
 }
 sub_shifted(&mut v,&acc,vel_lo,5,&pad,z); // undo centering: acc -= 32 * vel_lo
 // On one hit, hit=1. Net acceleration over 2^18 steps is integral.
 v.x(hit);v.sub(&vel[..37],&acc[18..],z,-1,-1);
 v.play(&prep,true);ip_rns(&mut v,hi,sp,true);v.xs(&acc[22..]);
 if !mbu_anc.is_empty(){v.rec([4,WS_MBU_BIT,NONE,NONE])}
 for (&q,b) in ctr.iter().zip(IP_REPAY){v.rec([7,q,b,NONE])}
}
pub const B_V_LANES:[u16;127]=[505,504,506,516,517,518,519,520,521,522,523,524,525,526,527,528,529,530,507,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,508,509,510,511,513,514,515,531,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,494,495,496,497];
pub const B_OUT_LANES:[u16;18]=[243,244,245,246,247,499,500,501,502,248,253,252,251,135,498,512,255,254];
pub const B_REPAY:[u16;5]=[64000,64001,64002,64003,64004];
fn inject_split4(vm:&mut Vm,acc:&[u16],q:u16,value:u64,t:&[u16]){
 assert_eq!(acc.len(),56);assert!(t.len()>=18);
 let (a0,rest)=acc.split_at(14);
 let (a1,rest)=rest.split_at(14);
 let (a2,a3)=rest.split_at(14);
 let tmp=&t[..14];let z=t[14];let f0=t[15];let f1=t[16];let f2=t[17];
 let load=|v:&mut Vm,off:usize|{for(j,&y)in tmp.iter().enumerate(){if (value>>(j+off))&1!=0{v.cx(q,y)}}};
 load(vm,0); vm.carry(tmp,a0,z,f0,-1); load(vm,0);
 load(vm,14);vm.carry(tmp,a1,f0,f1,-1);load(vm,14);
 load(vm,28);vm.carry(tmp,a2,f1,f2,-1);load(vm,28);
 load(vm,42);vm.add(tmp,a3,f2,-1,-1);  load(vm,42);
 load(vm,28);vm.carry(tmp,a2,f1,f2,-1);vm.add(tmp,a2,f1,-1,-1);load(vm,28);
 load(vm,14);vm.carry(tmp,a1,f0,f1,-1);vm.add(tmp,a1,f0,-1,-1);load(vm,14);
 load(vm,0); vm.carry(tmp,a0,z,f0,-1); vm.add(tmp,a0,z,-1,-1); load(vm,0);
}
/// Exact mod 2^|dst|: dst +=/-= sign_extend(src) << sh using dirty `pad` (sign bit is src[src.len()-1]).
fn add_signed_shifted(vm:&mut Vm,dst:&[u16],src:&[u16],sh:usize,pad:&[u16],z:u16,sub:bool){
 if sh>=dst.len(){return}
 let w=dst.len()-sh;
 if src.len()>=w{
  if sub{vm.sub(&src[..w],&dst[sh..],z,-1,-1)}else{vm.add(&src[..w],&dst[sh..],z,-1,-1)}
  return;
 }
 let p=w-src.len();let sgn=src[src.len()-1];
 let mut a=Vec::with_capacity(w);a.extend_from_slice(src);a.extend_from_slice(&pad[..p]);
 if sub{
  vm.add(&pad[..p],&dst[sh+src.len()..],sgn,-1,-1);
  vm.sub(&a,&dst[sh..],z,-1,-1);
 }else{
  vm.add(&a,&dst[sh..],z,-1,-1);
  vm.sub(&pad[..p],&dst[sh+src.len()..],sgn,-1,-1);
 }
}
fn b_rns_y(vm:&mut Vm,cl:&mut Cl,cl_mark:usize,cl0_res:&[(u32,Vec<u16>,Vec<u16>)],acc:&[u16],sp:&[u16],rev:bool){
 // 131 primes, kind=0 (v^3*((w0+2^255+b)^2 - 7) - (r + a*v)^3), br=40 (or 7-bit Hmr recompute when acc.len()==7).
 // Reuses cached (b mod l, a mod l) in Cl[0][14400..17060] read-only; sp[0..23] kept clean for inject on all k<=10!
 let tables=weights_neg2(131,40,476);
 let mut order:Vec<usize>=(0..131).collect();if rev{order.reverse()}
 let low_only=acc.len()==7;
 assert!(acc.len()==40||low_only);assert!(sp.len()>=93);
 for idx in order{
  let (l,w)=tables[idx];
  let (l0,ref rb0,ref ra0)=cl0_res[idx];assert_eq!(l,l0);
  let k=(u32::BITS-l.leading_zeros()) as usize;
  let mut rtq=std::collections::VecDeque::new();
  // (b + 2^255) mod l from cached b mod l in Cl[0] without mutating Cl[0]:
  let rbp=cl.vec(k+1);for i in 0..k{cl.xor_pub(&mut |g|vm.rec(g),rbp[i],rb0[i])}
  cl.add_const(&mut |g|vm.rec(g),&rbp,&Big::from_u64(pow2_mod(255,l) as u64),NONE);
  let rb=cl.reduce_small(&mut |g|vm.rec(g),&rbp,l as u64,k,2*l as u64);
  rtq.push_back(vec![Rtk{ids:rb.iter().map(|&x|x as u32+2).collect(),neg:false}]);
  let mut ks=Vec::with_capacity(k);
  ks.push(Rtk{ids:ra0[..k].iter().map(|&x|x as u32+2).collect(),neg:false});
  for j in 1..k{
   let cp=cl.vec(k);for i in 0..k{cl.xor_pub(&mut |g|vm.rec(g),cp[i],ra0[i])}
   let rj=cl.mul_const_small(&mut |g|vm.rec(g),&cp,1u64<<j,l as u64,k);
   ks.push(Rtk{ids:rj.iter().map(|&x|x as u32+2).collect(),neg:false});
  }
  rtq.push_back(ks);
  // Keep sp[0..23] strictly below h so inject(40) (needs sp[0..22]) NEVER overlaps h[0] for k=8,9,10!
  let h=&sp[23..23+k];
  let mut r=Rns{k,c0:sp[0],f:sp[1],ext:sp[2],sigma:503,scr:sp[3..4+k].to_vec(),scrx:sp[14..20].to_vec(),lk:sp[20..23].to_vec(),m:4,l,free:sp[23+k..].to_vec(),gar:Default::default(),rtq};
  let f_v=Form{terms:vec![Term{r:B_V_LANES.to_vec(),coef:1,sig:true}],k0:Cst::None,lazy:true};
  let f_w=Form{terms:vec![Term{r:(256..494).collect(),coef:1,sig:false}],k0:Cst::Rt,lazy:true};
  let f_r=Form{terms:vec![Term{r:(0..129).collect(),coef:1,sig:false}],k0:Cst::None,lazy:true};
  vm.cap_begin();
  r.prog(vm,h,&Prog{kind:0,forms:vec![f_v,f_w,f_r],c:vec![Cst::Rt],raw:vec![],sig:false});
  let prog=vm.cap_end();vm.play(&prog,false);
  vm.cap_begin();
  for j in 0..k{
   if low_only{inject_direct(vm,acc,h[j],w[j]&0x7f,sp)}
   else{inject(vm,acc,h[j],w[j],sp)}
  }
  let add=vm.cap_end();vm.play(&add,rev);vm.play(&prog,true);
  cl.release(&mut |g|vm.rec(g),cl_mark);
 }
}
fn b_rns_v(vm:&mut Vm,cl:&mut Cl,cl_mark:usize,cl0_res:&[(u32,Vec<u16>,Vec<u16>)],acc56:&[u16],sp:&[u16],rev:bool){
 // 76 primes, kind=5 (v^3 * (w0+2^255+b)), br=56 into [r[0..8], v_clean[0..48]], lazy=false, sp.len()==52.
 let tables=weights_neg2(76,56,237);
 let mut order:Vec<usize>=(0..76).collect();if rev{order.reverse()}
 assert_eq!(acc56.len(),56);assert!(sp.len()>=52);
 for idx in order{
  let (l,w)=tables[idx];
  let (l0,ref rb0,_)=cl0_res[idx];assert_eq!(l,l0);
  let k=(u32::BITS-l.leading_zeros()) as usize;
  let mut rtq=std::collections::VecDeque::new();
  let rbp=cl.vec(k+1);for i in 0..k{cl.xor_pub(&mut |g|vm.rec(g),rbp[i],rb0[i])}
  cl.add_const(&mut |g|vm.rec(g),&rbp,&Big::from_u64(pow2_mod(255,l) as u64),NONE);
  let rb=cl.reduce_small(&mut |g|vm.rec(g),&rbp,l as u64,k,2*l as u64);
  rtq.push_back(vec![Rtk{ids:rb.iter().map(|&x|x as u32+2).collect(),neg:false}]);
  let scr_end=3+k+1;let lk_end=scr_end+3;let h_end=lk_end+k;
  let h=&sp[lk_end..h_end];
  let mut r=Rns{k,c0:sp[0],f:sp[1],ext:sp[2],sigma:503,scr:sp[3..scr_end].to_vec(),scrx:vec![],lk:sp[scr_end..lk_end].to_vec(),m:3,l,free:sp[h_end..].to_vec(),gar:Default::default(),rtq};
  let f_v=Form{terms:vec![Term{r:B_V_LANES.to_vec(),coef:1,sig:true}],k0:Cst::None,lazy:false};
  let f_w=Form{terms:vec![Term{r:(256..494).collect(),coef:1,sig:false}],k0:Cst::Rt,lazy:false};
  vm.cap_begin();
  r.prog(vm,h,&Prog{kind:5,forms:vec![f_v,f_w],c:vec![],raw:vec![],sig:false});
  let prog=vm.cap_end();vm.play(&prog,false);
  let mut inj_t:Vec<u16>=sp[..lk_end].to_vec();
  inj_t.extend_from_slice(&sp[h_end+2*k..]);
  vm.cap_begin();
  for j in 0..k{inject_split4(vm,acc56,h[j],w[j],&inj_t)}
  let add=vm.cap_end();vm.play(&add,rev);vm.play(&prog,true);
  cl.release(&mut |g|vm.rec(g),cl_mark);
 }
}
fn b_q_offdiag(vm:&mut Vm,s:&[u16],pad_s:&[u16],z:u16,rev:bool){
 let s_w=s.len();
 for i in 0..126usize{
  let p2=2*i+2;
  if p2>=50{
   let sh=p2-50;
   if sh<s_w{add_shifted_ctl(vm,s,&B_V_LANES[i+1..127],sh,B_V_LANES[i],pad_s,z,rev)}
  }else{
   let drop=50-p2;
   if i+1+drop<127{add_shifted_ctl(vm,s,&B_V_LANES[i+1+drop..127],0,B_V_LANES[i],pad_s,z,rev)}
  }
 }
}
fn b_mul_vs(vm:&mut Vm,dst:&[u16],s:&[u16],z:u16,bit_lo:usize,rev:bool){
 let out_w=dst.len();let rsh_base=bit_lo-50;
 for i in 0..127usize{
  let rsh=rsh_base-i;
  if rev{vm.ttk_ctrl_sub(B_V_LANES[i],&s[rsh..rsh+out_w],dst)}
  else{vm.ttk_ctrl_add(B_V_LANES[i],&s[rsh..rsh+out_w],dst,z,-1)}
 }
}
fn b_neg_dst(vm:&mut Vm,dst:&[u16],pad_d:&[u16],z:u16){
 let out_w=dst.len();
 vm.fan(503,dst);
 vm.add(&pad_d[..out_w],dst,503,-1,-1);
 vm.sub(&pad_d[..out_w],dst,z,-1,-1);
}
fn b_v3_diag(vm:&mut Vm,dst:&[u16],pad_d:&[u16],z:u16,bit_lo:usize,sub:bool){
 let out_w=dst.len();
 for i in 0..127usize{
  if 2*i>=bit_lo+out_w||2*i+127<=bit_lo{continue}
  let j_lo=bit_lo.saturating_sub(2*i);
  let j_hi=(bit_lo+out_w).saturating_sub(2*i).min(127);
  let d_off=2*i+j_lo-bit_lo;
  if i<j_lo||i>=j_hi{
   add_shifted_ctl(vm,dst,&B_V_LANES[j_lo..j_hi],d_off,B_V_LANES[i],pad_d,z,sub);
  }else{
   if i>j_lo{add_shifted_ctl(vm,dst,&B_V_LANES[j_lo..i],d_off,B_V_LANES[i],pad_d,z,sub)}
   let pos_i=3*i-bit_lo;
   let rem=out_w-pos_i;
   if sub{
    vm.sub(&pad_d[..rem],&dst[pos_i..],B_V_LANES[i],-1,-1);
    vm.add(&pad_d[..rem],&dst[pos_i..],z,-1,-1);
   }else{
    vm.add(&pad_d[..rem],&dst[pos_i..],B_V_LANES[i],-1,-1);
    vm.sub(&pad_d[..rem],&dst[pos_i..],z,-1,-1);
   }
   if i+1<j_hi{add_shifted_ctl(vm,dst,&B_V_LANES[i+1..j_hi],pos_i+1,B_V_LANES[i],pad_d,z,sub)}
  }
 }
}
/// Exact borrowed-dirty signed v^3[bit_lo .. bit_lo + dst.len()) adder/subtractor (0 clean ancillas beyond `z`!).
fn b_v3_add(vm:&mut Vm,dst:&[u16],s206:&[u16],pad_s:&[u16],pad_d:&[u16],z:u16,bit_lo:usize,sub:bool){
 let out_w=dst.len();assert!(out_w>0&&out_w<=72);assert_eq!(s206.len(),206);
 let s_w=bit_lo-50+out_w;assert!(bit_lo>=177&&s_w<=206);
 let s=&s206[..s_w];
 b_neg_dst(vm,dst,pad_d,z);
 b_q_offdiag(vm,s,pad_s,z,false);
 b_mul_vs(vm,dst,s,z,bit_lo,sub);
 b_q_offdiag(vm,s,pad_s,z,true);
 b_mul_vs(vm,dst,s,z,bit_lo,!sub);
 b_v3_diag(vm,dst,pad_d,z,bit_lo,sub);
 b_neg_dst(vm,dst,pad_d,z);
}
/// P1 (Scan B, replacing E0): 133Q Zero-Qubit-Counter + 7-Hmr Y-RNS + 2-level blocked Z/2^72Z sweep
/// (G=128 L=2048 M=32 w=30 Y_clean=33 V_clean=48 A_clean=50 B_in=42; exact borrowed-dirty v^3 outer reload).
/// Inputs (1-cut): q0..129 = r, q256..494 = w_0, B_V_LANES = |v|, q503 = sig_v.
/// Outputs: B_OUT_LANES = w[238..256] + 5 Route-C Z repays 64000..64004 (leaves Patch(2)[0..12] untouched!).
pub fn emit_b(out:&mut dyn FnMut(Row)){
 let mut v=Vm::new(out,62500);
 // Partition all 133 free qubits on 1-cut (129..256 + 498..503 + 512):
 let pool_rest:Vec<u16>=(129..256u16).chain([498u16,499,500,501,502,512]).filter(|q|!B_OUT_LANES.contains(q)).collect();
 assert_eq!(pool_rest.len(),115);
 // Zero exit swaps: y_clean[15..30] = B_OUT_LANES[3..18] (k_hit >> 3), y_clean[30..33] = B_OUT_LANES[0..3] (k_hit & 7)!
 let mut y_clean:Vec<u16>=Vec::with_capacity(33);
 y_clean.extend_from_slice(&pool_rest[0..15]);
 y_clean.extend_from_slice(&B_OUT_LANES[3..18]);
 y_clean.extend_from_slice(&B_OUT_LANES[0..3]);
 let v_clean=&pool_rest[15..63];  // 48 clean qubits
 let a_clean=&pool_rest[63..113]; // 50 clean qubits
 let z=pool_rest[113];
 let hit=pool_rest[114];
 let y_lo_7=&pool_rest[15..22];   // 7 temp clean qubits from v_clean[0..7] during Stage 1 & Stage 6!
 let sp_y=&pool_rest[22..115];    // 93 clean qubits for Y RNS (kind=0, all lazy=true)!
 let sp_v=&pool_rest[63..115];    // 52 clean qubits for V RNS (kind=5, lazy=false)!
 // Four pairwise-disjoint dirty pools:
 //   Y_lo  = w_0[0..39]             (q256..295)
 //   V_lo  = w_0[39..55] || r[0..8] (q295..311 || q0..8)
 //   S206  = r[8..129] || w_0[55..140] (q8..129 || q311..396)
 //   P9    = w_0[140..149]          (q396..405)
 //   pad_d = w_0[149..238]          (q405..494, 89 bits > 72!)
 let y_reg:Vec<u16>=(256..295u16).chain(y_clean.iter().copied()).collect();
 let v_reg:Vec<u16>=(295..311u16).chain(0..8u16).chain(v_clean.iter().copied()).collect();
 let v_acc56:Vec<u16>=(0..8u16).chain(v_clean.iter().copied()).collect();
 let s206:Vec<u16>=(8..129u16).chain(311..396u16).collect();
 let p9:Vec<u16>=(396..405u16).collect();
 let pad_d:Vec<u16>=(405..494u16).collect();
 let pad_s:Vec<u16>=(256..311u16).chain(0..8u16).chain(396..494u16).chain(y_clean.iter().copied()).chain(v_clean.iter().copied()).collect();
 assert_eq!(y_reg.len(),72);assert_eq!(v_reg.len(),72);assert_eq!(s206.len(),206);assert!(pad_s.len()>=206);

 // Populate Cl[0][14400..=17059] bit-identical to stock E0 (1-out) for downstream E1/E5/Fp17:
 // 133 descending primes 1021..=173: residue(b_cl, l, 10) then residue(a_cl, l, 10); 17060..23200 stays 0!
 let a_cl:Vec<u16>=(0..256).collect();let b_cl:Vec<u16>=(256..512).collect();
 let mut cl0=Cl::new(13000,23200);
 let ps133:Vec<u32>=(3..=1021u32).rev().filter(|&x|(2..x).all(|d|x%d!=0)).take(133).collect();
 let mut cl0_res:Vec<(u32,Vec<u16>,Vec<u16>)>=Vec::with_capacity(133);
 for l in ps133{
  let rb=cl0.residue(&mut |g|v.rec(g),&b_cl,l as u64,10);
  let ra=cl0.residue(&mut |g|v.rec(g),&a_cl,l as u64,10);
  cl0_res.push((l,rb,ra));
 }
 assert_eq!(cl0.next,17060);
 // Scratch classical bank Cl[2] (25200..51700), strictly disjoint from Cl[0] (14400..20900) and 9986..10224.
 let mut cl=Cl::new(25200,51700);let cl_start=cl.next;let cl_mark=cl_start;

 // Stage 1: Clean-only Y RNS (131 primes, br=40, kind=0, all lazy=true) into [y_lo_7, y_clean], then 7 Hmr -> 62500..62507!
 let y_acc40:Vec<u16>=y_lo_7.iter().copied().chain(y_clean.iter().copied()).collect();
 b_rns_y(&mut v,&mut cl,cl_mark,&cl0_res,&y_acc40,sp_y,false);
 for &q in y_lo_7{v.hmr(q)}

 // Stage 2: V RNS (76 primes, br=56, kind=5) into v_acc56 = [r[0..8], v_clean[0..48]] (0 overlap with v/w_0!).
 b_rns_v(&mut v,&mut cl,cl_mark,&cl0_res,&v_acc56,sp_v,false);

 // Stage 3a: Apply Y/V biases + ka72 while a_clean is still |0>!
 //   Y -= hw(2^41) + y_center(2^38) = (2^3 + 1)*2^38
 //   V -= v_center(2^23); V += ka72 (v^3[184..256])
 v.x(a_clean[0]);v.x(a_clean[3]);sub_shifted(&mut v,&y_reg,&a_clean[..4],38,&pad_d,z);v.x(a_clean[0]);v.x(a_clean[3]);
 v.x(a_clean[0]);sub_shifted(&mut v,&v_reg,&a_clean[..1],23,&pad_d,z);v.x(a_clean[0]);
 b_v3_add(&mut v,&v_reg,&s206,&pad_s,&pad_d,z,184,false);

 // Stage 3b: Compute A_full (50 clean bits in a_clean) via 10-guard [p9, hit=0, a_clean] (bit_lo=195), then restore [p9, hit]!
 let p9_hit:Vec<u16>=p9.iter().copied().chain([hit]).collect();
 let a_full60:Vec<u16>=p9_hit.iter().copied().chain(a_clean.iter().copied()).collect();
 b_v3_add(&mut v,&a_full60,&s206,&pad_s,&pad_d,z,195,false);
 b_v3_add(&mut v,&p9_hit,&s206,&pad_s,&pad_d,z,195,true);

 // Stage 3c: Shift Y and V from k=HALF back to k=0 (BEFORE modifying V, do Y -= HALF*V_init!).
 v.sub(&v_reg[..55],&y_reg[17..72],z,-1,-1);
 // Batch all 4 bit_lo=177 calls over one shared S195 compute/uncompute (saves 6 q_offdiag calls!).
 let s195=&s206[..195];
 b_q_offdiag(&mut v,s195,&pad_s,z,false);
 for (dst,sub) in [(&y_reg[27..72],false),(&y_reg[12..72],true),(&v_reg[11..72],true),(&v_reg[4..72],false)]{
  b_neg_dst(&mut v,dst,&pad_d,z);b_mul_vs(&mut v,dst,s195,z,177,sub);b_v3_diag(&mut v,dst,&pad_d,z,177,sub);b_neg_dst(&mut v,dst,&pad_d,z);
 }
 b_q_offdiag(&mut v,s195,&pad_s,z,true);
 for (dst,sub) in [(&y_reg[27..72],false),(&y_reg[12..72],true),(&v_reg[11..72],true),(&v_reg[4..72],false)]{
  b_neg_dst(&mut v,dst,&pad_d,z);b_mul_vs(&mut v,dst,s195,z,177,!sub);b_neg_dst(&mut v,dst,&pad_d,z);
 }
 v.add(&a_clean[..34],&y_reg[38..72],z,-1,-1);
 v.add(&a_clean[..32],&y_reg[40..72],z,-1,-1);
 v.sub(&a_clean[..40],&v_reg[32..72],z,-1,-1);

 // Split a_clean in-place into (A_mid = a_clean[0..8] signed, A_hi_in = a_clean[8..50]):
 v.add(&pad_d[..42],&a_clean[8..50],a_clean[7],-1,-1);
 v.sub(&pad_d[..42],&a_clean[8..50],z,-1,-1);
 let a_mid=&a_clean[0..8];let a_in=&a_clean[8..50];
 // Apply A_mid centering on V (+HM*A_mid - A_mid/2 = +a_mid<<26 - a_mid<<21) and Y (-(M^2/16)*A_mid = -a_mid<<28):
 add_signed_shifted(&mut v,&v_reg,a_mid,26,&pad_d,z,false);
 add_signed_shifted(&mut v,&v_reg,a_mid,21,&pad_d,z,true);
 add_signed_shifted(&mut v,&y_reg,a_mid,28,&pad_d,z,true);

 // Stage 4: 2-level blocked Z/2^72Z sweep (G=128 outer x 64 sub-blocks x M=32 inner, B_in=42, w=30, ZQC in Y[54..72])!
 let y_hi=&y_reg[30..72];let v_hi=&v_reg[30..72];let top=&y_reg[42..72];
 let y_c3=&y_reg[69..72];let y_c18=&y_reg[54..72];let d18=&pad_d[..18];
 // Capture S ping-pong outer delta_F jumps (cuts q_offdiag 2x: 128 calls instead of 256, bit-identical!).
 // Even g: enters with s194==s0, exits with s194==s0+Q; odd g: enters s0+Q, exits s0 (128 even -> restores s0!).
 let s194=&s206[..194];
 v.cap_begin();
 b_neg_dst(&mut v,&v_reg[5..72],&pad_d,z);
 b_mul_vs(&mut v,&v_reg[5..72],s194,z,177,true);
 b_q_offdiag(&mut v,s194,&pad_s,z,false);
 b_mul_vs(&mut v,&v_reg[5..72],s194,z,177,false);
 b_v3_diag(&mut v,&v_reg[5..72],&pad_d,z,177,false);
 b_neg_dst(&mut v,&v_reg[5..72],&pad_d,z);
 v.sub(&a_in[..31],&v_reg[41..72],z,-1,-1);
 add_signed_shifted(&mut v,&v_reg,a_mid,33,&pad_d,z,true);
 let outer_even=v.cap_end();
 v.cap_begin();
 b_neg_dst(&mut v,&v_reg[5..72],&pad_d,z);
 b_mul_vs(&mut v,&v_reg[5..72],s194,z,177,false);
 b_q_offdiag(&mut v,s194,&pad_s,z,true);
 b_mul_vs(&mut v,&v_reg[5..72],s194,z,177,true);
 b_v3_diag(&mut v,&v_reg[5..72],&pad_d,z,177,false);
 b_neg_dst(&mut v,&v_reg[5..72],&pad_d,z);
 v.sub(&a_in[..31],&v_reg[41..72],z,-1,-1);
 add_signed_shifted(&mut v,&v_reg,a_mid,33,&pad_d,z,true);
 let outer_odd=v.cap_end();
 // Capture one sub-block reload (replayed 8,192 times!): Y += 32*V_lo, V += 32*A_mid.
 v.cap_begin();
 add_shifted(&mut v,&y_reg,&v_reg[0..30],5,&pad_d,z);
 add_signed_shifted(&mut v,&v_reg,a_mid,27,&pad_d,z,false);
 let sub_jump=v.cap_end();
 // Capture inner step (normal & mod-8):
 v.cap_begin();
 v.mcx_kg(top,hit,z);
 v.cx(hit,y_c3[0]);v.ccx(hit,y_c3[0],y_c3[1]);v.ccx(y_c3[0],y_c3[1],z);v.ccx(hit,z,y_c3[2]);v.ccx(y_c3[0],y_c3[1],z);
 v.add(v_hi,y_hi,z,-1,-1);
 v.add(a_in,v_hi,z,-1,-1);
 let step_norm=v.cap_end();
 v.cap_begin();
 v.mcx_kg(top,hit,z);
 v.cx(hit,y_c3[0]);v.ccx(hit,y_c3[0],y_c3[1]);v.ccx(y_c3[0],y_c3[1],z);v.ccx(hit,z,y_c3[2]);v.ccx(y_c3[0],y_c3[1],z);
 v.add(d18,y_c18,z,-1,-1);v.sub(d18,y_c18,hit,-1,-1);
 v.add(v_hi,y_hi,z,-1,-1);
 v.add(a_in,v_hi,z,-1,-1);
 let step_mod8=v.cap_end();

 for g in 0usize..128{
  for _sb in 0usize..64{
   for j in 0usize..32{
    if (j&7)==7{v.play(&step_mod8,false)}else{v.play(&step_norm,false)}
   }
   v.play(&sub_jump,false);
  }
  if (g&1)==0{v.play(&outer_even,false)}else{v.play(&outer_odd,false)}
 }

 // Stage 5: Exact bit-for-bit unwind!
 v.x(hit);
 // Undo A_mid centering and un-split a_clean back to unsigned A_full:
 add_signed_shifted(&mut v,&y_reg,a_mid,28,&pad_d,z,false);
 add_signed_shifted(&mut v,&v_reg,a_mid,21,&pad_d,z,false);
 add_signed_shifted(&mut v,&v_reg,a_mid,26,&pad_d,z,true);
 v.sub(&pad_d[..42],&a_clean[8..50],a_clean[7],-1,-1);
 v.add(&pad_d[..42],&a_clean[8..50],z,-1,-1);
 // Restore V == V_init and Y == Y_init + k_hit_packed * 2^54 (note Y -= HALF*V runs AFTER V is restored!):
 b_q_offdiag(&mut v,s195,&pad_s,z,false);
 for (dst,sub) in [(&v_reg[11..72],true),(&v_reg[4..72],true),(&y_reg[27..72],true),(&y_reg[12..72],false)]{
  b_neg_dst(&mut v,dst,&pad_d,z);b_mul_vs(&mut v,dst,s195,z,177,sub);b_v3_diag(&mut v,dst,&pad_d,z,177,sub);b_neg_dst(&mut v,dst,&pad_d,z);
 }
 b_q_offdiag(&mut v,s195,&pad_s,z,true);
 for (dst,sub) in [(&v_reg[11..72],true),(&v_reg[4..72],true),(&y_reg[27..72],true),(&y_reg[12..72],false)]{
  b_neg_dst(&mut v,dst,&pad_d,z);b_mul_vs(&mut v,dst,s195,z,177,!sub);b_neg_dst(&mut v,dst,&pad_d,z);
 }
 v.add(&a_clean[..40],&v_reg[32..72],z,-1,-1);
 // Now V == V_init bit-for-bit! Finish Y unwind:
 v.sub(&v_reg[..55],&y_reg[17..72],z,-1,-1);
 v.sub(&a_clean[..32],&y_reg[40..72],z,-1,-1);
 v.add(&a_clean[..34],&y_reg[38..72],z,-1,-1);

 // Uncompute A_full (a_clean -> |0>):
 b_v3_add(&mut v,&p9_hit,&s206,&pad_s,&pad_d,z,195,false);
 b_v3_add(&mut v,&a_full60,&s206,&pad_s,&pad_d,z,195,true);
 // Uncompute ka72 + V bias + Y bias (a_clean is |0>!):
 b_v3_add(&mut v,&v_reg,&s206,&pad_s,&pad_d,z,184,true);
 v.x(a_clean[0]);add_shifted(&mut v,&v_reg,&a_clean[..1],23,&pad_d,z);v.x(a_clean[0]);
 v.x(a_clean[0]);v.x(a_clean[3]);add_shifted(&mut v,&y_reg,&a_clean[..4],38,&pad_d,z);v.x(a_clean[0]);v.x(a_clean[3]);

 // Stage 5b: Reverse V RNS (v_clean -> |0>, r[0..8] restored bit-exact!).
 b_rns_v(&mut v,&mut cl,cl_mark,&cl0_res,&v_acc56,sp_v,true);

 // Stage 6: Recompute 7-bit y_lo_7, repay 7 Hmr Zs (62500..62507), reverse 40-bit Y RNS!
 b_rns_y(&mut v,&mut cl,cl_mark,&cl0_res,y_lo_7,sp_y,false);
 for (j,&q) in y_lo_7.iter().enumerate(){v.zif(j,q)}
 b_rns_y(&mut v,&mut cl,cl_mark,&cl0_res,&y_acc40,sp_y,true);
 cl.release(&mut |g|v.rec(g),cl_start);

 // Finalize low 3 bits of k_hit (+1 mod 8 on y_clean[30..33] = B_OUT_LANES[0..3]) & repay 5 Route-C Zs!
 v.ccx(y_clean[30],y_clean[31],y_clean[32]);
 v.cx(y_clean[30],y_clean[31]);
 v.x(y_clean[30]);
 for (&q,b) in B_OUT_LANES[0..5].iter().zip(B_REPAY){v.rec([7,q,b,NONE])}
}
#[cfg(test)]
#[path="."]
#[allow(unused)]
mod fixed{
 use super::super::{nonce_row,op_to_row,row_to_op,Row,Slot,TAIL};
 pub mod cuts{pub const TARGET_WIDTH:usize=628;}
 pub mod patch{pub fn prepped_body()->Vec<super::pp::R8>{unreachable!()}}
 #[path="post_pass.rs"]pub mod pp;
}
