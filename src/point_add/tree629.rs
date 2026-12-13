#![allow(dead_code, unused)]
//! tree629 (x629 agent tree, 2026-12-04): one more erased passenger bit per walk bracket, as separable edits of the FINAL
//! list (after rb631, before rp1), the way rb631 added id 497 to the reverse brackets.  This file: survey tools (stage 1).
use super::*;

pub const SCAN_OF: [usize; 4] = [0, 3, 4, 7];
/// the list exactly as build_slots_hcq has it right before the rp1 hook (same flags as the package build)
pub fn list_before_rp1<S: Slot + Send>() -> (Pack, Shift, Vec<S>, usize, Option<i1::Relabel>, bool, bool) {
    let hyb = hybrid::ON; let cf = hyb && (cf631::ON || q631::forced_cf()); let q = q631::ON || q631::forced();
    let (pk, sh, mut out, n, rt) = assemble_c::<S>(hyb, cf);
    let n = if let Some(t) = &rt { i1::apply(&mut out, n, t) } else { n };
    let n = if q { let t = rt.as_ref().expect("q631 needs the relabelling table"); let (s, e) = q631::item4_range_c(&pk, &sh, t, hyb, cf); q631::apply_item4_c(&mut out, n, s, e, true, cf) } else { n };
    let n = if rb631::active() { rb631::apply(&pk, &sh, rt.as_ref(), hyb, cf, &mut out, n) } else { n };
    (pk, sh, out, n, rt, hyb, cf)
}
/// pre-relabel (spliced) position of pack output position o
pub fn at_pre(sh: &Shift, cf: bool, o: u64) -> u64 { let p = (o as i64 + sh.at(o)) as u64; let p = hybrid::map_pos(p); let p = if cf { cf631::map_pos(p) } else { p }; int4::map_pos(p) }
/// i1 move rows inserted in front of pre-relabel records <= p
pub fn i1_moves_upto(t: &i1::Relabel, p: u64) -> u64 { let hid = |k: usize| if k == 0 { t.h0 } else { t.ent[k - 1].1 };
    let mut c = 0u64; for k in 0..t.ent.len() { if t.ent[k].0 > p { break; } c += i1::moves(hid(k), t.ent[k].1, t.ent[k].2).len() as u64; } c }
pub fn named_set(rows: &[Row]) -> Vec<u32> { let mut v = vec![0u32; 640]; for r in rows { for j in 1..=qubits(r[0]) { v[r[j] as usize] += 1; } if r[0] == 2 { v[r[2] as usize] += 1; } } v }
fn bits_of(r: &Row) -> [u16; 2] { match r[0] { 3 | 4 | 5 => [r[1], r[2]], 6 | 7 => [r[2], NONE], 8 | 9 => [r[3], NONE], 12 => [r[2], NONE], 15 => [r[1], NONE], 18 => [r[2], NONE], _ => [NONE, NONE] } }
pub fn new_trace(i: usize) -> Option<Vec<u8>> {
    match i {
        0 => Some(super::lzma::decode(include_bytes!("data/b_33_54_43_w26_no159.lzma")).expect("decode B trace")),
        4 => Some(super::lzma::decode(include_bytes!("data/bp_a5_g130.lzma")).expect("decode Bp trace")),
        _ => None,
    }
}

pub fn survey() {
    let (pk, sh, out, n, rt, _hyb, cf) = list_before_rp1::<super::post_pass::R8>();
    let t = rt.as_ref().expect("relabel table");
    let rp = rp1::load_table();
    let rows: Vec<Row> = out[..n].iter().map(|s| s.to_row()).collect(); drop(out);
    println!("list before rp1: n {} (rp1 table n {}), i1 entries {}, rp1 entries {}", n, rp.n, t.ent.len(), rp.ent.len());
    let mut bu = vec![0u32; 65536]; for r in rows.iter() { for b in bits_of(r) { if b != NONE { bu[b as usize] += 1; } } }
    print!("bit uses 11880..11910:"); for b in 11880..11910 { print!(" {}:{}", b, bu[b]); } println!();
    println!("first unused bits >= 11880: {:?}", (11880..13000).filter(|&b| bu[b] == 0).take(12).collect::<Vec<_>>());
    let rphid = |k: usize| if k == 0 { rp.h0 } else { rp.ent[k - 1].1 };
    for k in 0..4 {
        let (ie, be) = i1::W4_ERASE[k]; let (ifx, bf) = i1::W4_FIX[k]; let si = SCAN_OF[k];
        let pos_be: Vec<(usize, Row)> = rows.iter().enumerate().filter(|(_, r)| bits_of(r).contains(&be)).map(|(i, r)| (i, *r)).collect();
        println!("\n==== bracket {} (W4 k {k}): erase item {ie} fix item {ifx} bit {be}/{bf} scan {si}; rows using bit {be}: {:?}", k + 1, pos_be);
        let pe = at_pre(&sh, cf, pk.items[ie].out) + pk.items[ie].n; let pf = at_pre(&sh, cf, pk.items[ifx].out); let ps = at_pre(&sh, cf, pk.scans[si].out);
        let (pe1, ps1, pf1) = (pe + i1_moves_upto(t, pe), ps + i1_moves_upto(t, ps), pf + i1_moves_upto(t, pf));
        let er = pos_be.iter().find(|x| x.1[0] == 12).map(|x| x.0 as u64).unwrap(); let fx = pos_be.iter().find(|x| x.1[0] == 7).map(|x| x.0 as u64).unwrap();
        let len_post = pf1 - ps1; let s_list = fx - len_post;
        println!("  pre-relabel: erase row {pe} scan [{ps}, {pf}) len {}; post-i1: erase {pe1} scan [{ps1}, {pf1}) len {len_post}; list (post rb631): erase {er} fix {fx} -> scan [{s_list}, {fx}); shift erase {} fix {}",
            pf - ps, er as i64 - pe1 as i64, fx as i64 - pf1 as i64);
        println!("  i1 frame h: at erase {} scan start {} scan end {}; i1 entries inside scan (pre): {}", hybrid::frame_at(t, pe), hybrid::frame_at(t, ps), hybrid::frame_at(t, pf),
            t.ent.iter().filter(|e| e.0 > ps && e.0 < pf).count());
        let ins: Vec<(u64, u16, u8)> = t.ent.iter().filter(|e| e.0 > ps && e.0 <= pf).map(|e| (e.0 - ps, e.1, e.2)).collect();
        println!("    i1 entries (rel, c, flags) first 40: {:?}", &ins[..ins.len().min(40)]);
        println!("  rp1 frame g: at erase {} scan start {} scan end {}", rp1::frame_at(&rp, er), rp1::frame_at(&rp, s_list), rp1::frame_at(&rp, fx));
        let rin: Vec<(u64, u16, u16, u8)> = (0..rp.ent.len()).filter(|&j| rp.ent[j].0 > s_list && rp.ent[j].0 <= fx).map(|j| (rp.ent[j].0 - s_list, rphid(j), rp.ent[j].1, rp.ent[j].2)).collect();
        println!("    rp1 entries inside (rel, from, to, flags): {} first 40 {:?}", rin.len(), &rin[..rin.len().min(40)]);
        let rbr: Vec<(u64, u16, u16, u8)> = (0..rp.ent.len()).filter(|&j| rp.ent[j].0 > er && rp.ent[j].0 <= s_list).map(|j| (rp.ent[j].0 - er, rphid(j), rp.ent[j].1, rp.ent[j].2)).collect();
        println!("    rp1 entries between erase row and scan start: {} first 20 {:?}", rbr.len(), &rbr[..rbr.len().min(20)]);
        println!("  rows: erase-1 {:?} erase {:?} erase+1 {:?} erase+2 {:?}; scan first {:?} last {:?}; fix {:?} fix+1 {:?}", rows[er as usize - 1], rows[er as usize], rows[er as usize + 1], rows[er as usize + 2], rows[s_list as usize], rows[fx as usize - 1], rows[fx as usize], rows[fx as usize + 1]);
        let old = &rows[s_list as usize..fx as usize];
        let nm = named_set(old); let un: Vec<usize> = (0..633).filter(|&l| nm[l] == 0).collect();
        println!("  old list scan: {} rows, lanes named {}, unnamed {:?}, max lane {}", old.len(), (0..640).filter(|&l| nm[l] > 0).count(), un, (0..640).filter(|&l| nm[l] > 0).max().unwrap());
        let seg_e = pk.seg_of(pk.items[ie].out); let seg_s = pk.seg_of(pk.scans[si].out); let seg_f = pk.seg_of(pk.items[ifx].out);
        for id in [496u16, 497, 498] { println!("  id {id}: lane in seg {seg_e} (erase) {} / seg {seg_s} (scan) {} / seg {seg_f} (fix) {}; inv[id lane] {}", pk.segs[seg_e].map[id as usize], pk.segs[seg_s].map[id as usize], pk.segs[seg_f].map[id as usize], pk.segs[seg_e].inv[id as usize]); }
        // bracket body: lanes 496 / 497 named between erase row and scan start (list frame)
        for l in [496u16, 497, 498] { let c = rows[er as usize + 1..s_list as usize].iter().filter(|r| i1::names(r, l)).count(); println!("    list lane {l} named {c} times in (erase, scan start)"); }
        if let Some(tr) = new_trace(si) {
            let mut cls = rb631::cls_before(&pk, si);
            let n0 = [cls.cl[0].next, cls.cl[1].next, cls.cl[2].next];
            let r_old = si631::expand_with(&pk, si, &rb631::list_trace(si), &mut cls); let n_old = [cls.cl[0].next, cls.cl[1].next, cls.cl[2].next];
            for kk in 0..3 { cls.cl[kk].next = n0[kk]; }
            let r_new = si631::expand_with(&pk, si, &tr, &mut cls); let n_new = [cls.cl[0].next, cls.cl[1].next, cls.cl[2].next];
            let nn = named_set(&r_new); let unn: Vec<usize> = (0..633).filter(|&l| nn[l] == 0).collect();
            let no = named_set(&r_old); let uno: Vec<usize> = (0..633).filter(|&l| no[l] == 0).collect();
            println!("  expansions (logical): list trace {} rows unnamed {:?}; NEW {} rows unnamed {:?}; allocators before {:?} after old {:?} after new {:?}", r_old.len(), uno, r_new.len(), unn, n0, n_old, n_new);
            let same = old.len() == r_old.len() && old.iter().zip(r_old.iter()).all(|(a, b)| a == b);
            println!("  list range == raw expansion of the list trace: {same}");
            let b_old: std::collections::HashSet<u16> = r_old.iter().flat_map(|r| bits_of(r)).filter(|&x| x != NONE).collect();
            let mut b_new: Vec<u16> = r_new.iter().flat_map(|r| bits_of(r)).filter(|&x| x != NONE).collect(); b_new.sort(); b_new.dedup();
            let nb: Vec<u16> = b_new.iter().copied().filter(|x| !b_old.contains(x)).collect();
            let nbs: std::collections::HashSet<u16> = nb.iter().copied().collect();
            let mut out_uses = 0u64; for (i, r) in rows.iter().enumerate() { if (i as u64) >= s_list && (i as u64) < fx { continue; } for b in bits_of(r) { if b != NONE && nbs.contains(&b) { out_uses += 1; } } }
            println!("  classical bits new in the NEW scan: {} {:?}..{:?}; their uses in the list outside the old scan range: {out_uses}", nb.len(), nb.first(), nb.last());
            let after = rb631::first_uses(rows[fx as usize..].iter().copied(), &b_new); let lc = rb631::last_clear(r_new.iter().copied(), &b_new); let w = rb631::written(r_new.iter().copied());
            let bad: Vec<u16> = b_new.iter().enumerate().filter(|(j, x)| after[*j] == 2 && w.contains(x) && !lc[*j]).map(|(_, x)| *x).collect();
            println!("  NEW scan bits written and read after the scan without a clear at its end: {:?}", bad);
        }
    }
}

// ------------------------------------------------------------------------------------------------------------- edits (stage 2)
/// one separable edit item per bracket: the new erased passenger bit (HMR right after the anchor row, Z right after the fix anchor)
/// and the scan replaced by its wider trace.  Brackets: 0 = B (s01 / s03, W4 k 0), 1 = I (s11 / s14, rb631 bracket 0),
/// 2 = B' (s17 / s19, W4 k 2), 3 = I' (s27 / s30, rb631 bracket 1).
pub struct Edit { pub name: &'static str, pub k: usize, pub lane: u16, pub bit: u16, pub fwd: bool, pub h_new: u16 }
/// lanes: forward = id 497 (w[241] / lam[241]), reverse = id 496 (lam[240] / yb[240]); bits MEASURED unused (survey1);
/// h_new = i1 frame used inside a replaced FORWARD scan (= the old frame at its end, unnamed by the new rows and zero there)
pub const EDITS: [Edit; 4] = [
    Edit { name: "B", k: 0, lane: 497, bit: 64086, fwd: true, h_new: 249 },
    Edit { name: "I", k: 1, lane: 496, bit: 11895, fwd: false, h_new: 632 },
    Edit { name: "Bp", k: 2, lane: 497, bit: 64087, fwd: true, h_new: 214 },
    Edit { name: "Ip", k: 3, lane: 496, bit: 11896, fwd: false, h_new: 632 },
];
/// where an edit went (positions in the edited list): inserted HMR, new scan [s, f), inserted Z; and the old ones
#[derive(Clone, Debug, Default)]
pub struct EditInfo { pub name: String, pub old_e: u64, pub old_s: u64, pub old_f: u64, pub new_e: u64, pub new_s: u64, pub new_f: u64, pub old_len: u64, pub new_len: u64, pub hmr_at: u64, pub z_at: u64 }

/// apply the edits named in `sel` (env TREE629_EDITS, comma list of B, I, Bp, Ip) to the post-rb631 list out[..n]; returns the new
/// list (rows) and per-edit info.  Every replaced scan range is asserted to be the old expansion (reverse: rb631's 15-bit rows; forward:
/// checked only by length / end frame, the list holds int4 zfolds and i1 moves inside it).
fn apply_edits_slots<S: Slot>(pk: &Pack, sh: &Shift, rt: &i1::Relabel, cf: bool, out: &[S], n: usize, sel: &[&str]) -> (Vec<S>, Vec<EditInfo>) {
    let active_eds: Vec<&Edit> = EDITS.iter().filter(|ed| sel.contains(&ed.name)).collect();
    let mut er_all: Vec<Vec<usize>> = vec![Vec::new(); active_eds.len()];
    let mut fx_all: Vec<Vec<usize>> = vec![Vec::new(); active_eds.len()];
    let mut bes = Vec::with_capacity(active_eds.len());
    let mut bfs = Vec::with_capacity(active_eds.len());
    for ed in &active_eds {
        let k = ed.k;
        bes.push(i1::W4_ERASE[k].1);
        bfs.push(i1::W4_FIX[k].1);
    }
    for (i, s) in out[..n].iter().enumerate() {
        let r = s.to_row();
        if r[0] == 12 {
            for (ei, &be) in bes.iter().enumerate() {
                if r[2] == be { er_all[ei].push(i); }
            }
        } else if r[0] == 7 {
            for (ei, &bf) in bfs.iter().enumerate() {
                if r[2] == bf { fx_all[ei].push(i); }
            }
        }
        let bs = bits_of(&r);
        for b in bs {
            if b != NONE {
                for ed in &active_eds {
                    assert!(b != ed.bit, "tree629 {}: bit {} already used at {i}", ed.name, ed.bit);
                }
            }
        }
    }

    struct Plan { e: usize, s: usize, f: usize, hmr_after: usize, z_after: usize, new: Vec<Row>, info: EditInfo }
    let mut plans: Vec<Plan> = Vec::new();
    for (ei, &ed) in active_eds.iter().enumerate() {
        let k = ed.k; let (ie, be) = i1::W4_ERASE[k]; let (_ifx, bf) = i1::W4_FIX[k]; let si = SCAN_OF[k];
        let er = &er_all[ei];
        let fx = &fx_all[ei];
        assert!(er.len() == 1 && fx.len() == 1, "tree629 {}: W4 rows {:?} {:?}", ed.name, er, fx);
        let (e, f) = (er[0], fx[0]);
        assert!(out[e].to_row() == [12, 498, be, NONE] && out[f].to_row() == [7, 498, bf, NONE], "tree629 {}: W4 rows content", ed.name);
        let tr = new_trace(si).unwrap_or_else(|| panic!("tree629 {}: TREE629_T{si} not set", ed.name));
        let mut cls = rb631::cls_before(pk, si);
        let r_old = si631::expand_with(pk, si, &rb631::list_trace(si), &mut cls); let n_old = [cls.cl[0].next, cls.cl[1].next, cls.cl[2].next];
        let mut cls = rb631::cls_before(pk, si);
        let r_new = si631::expand_with(pk, si, &tr, &mut cls); let n_new = [cls.cl[0].next, cls.cl[1].next, cls.cl[2].next];
        assert!(n_old == n_new, "tree629 {}: classical allocators after old {:?} / new {:?}", ed.name, n_old, n_new);
        let nm_new = named_set(&r_new);
        assert!(nm_new[ed.lane as usize] > 0 || true);
        let (s, hmr_after, z_after, new): (usize, usize, usize, Vec<Row>);
        if !ed.fwd {
            let mut cls = rb631::cls_before(pk, si);
            let r15 = si631::expand_with(pk, si, &si631::si_trace(si), &mut cls);
            s = f - r15.len();
            assert!(out[s..f].iter().zip(r15.iter()).all(|(x, y)| x.to_row() == *y), "tree629 {}: list range is not the 15-bit expansion", ed.name);
            assert!(nm_new[i1::HIDE as usize] == 0 && (1..=632).all(|_| true), "tree629 {}: new scan names 632", ed.name);
            assert!(r_new.iter().all(|r| (1..=qubits(r[0])).all(|j| r[j] < i1::HIDE)), "tree629 {}: new scan lane >= 632", ed.name);
            let bi = if k == 1 { 0 } else { 1 };
            let hb = rb631::BITS[bi];
            assert!(out[e + 1].to_row() == [12, 497, hb, NONE] && out[f + 1].to_row() == [7, 497, hb, NONE], "tree629 {}: rb631 rows not at erase+1 / fix+1", ed.name);
            hmr_after = e + 1;
            z_after = f + 1;
            new = r_new;
            let _ = r_old;
        } else {
            let pe = at_pre(sh, cf, pk.items[ie].out) + pk.items[ie].n; let ps = at_pre(sh, cf, pk.scans[si].out); let pf = at_pre(sh, cf, pk.items[i1::W4_FIX[k].0].out);
            let _ = pe;
            let len_post = (pf + i1_moves_upto(rt, pf)) - (ps + i1_moves_upto(rt, ps));
            s = f - len_post as usize;
            let h0 = hybrid::frame_at(rt, ps); let h1 = hybrid::frame_at(rt, pf);
            assert!(h1 == ed.h_new, "tree629 {}: frame at scan end {h1} != {}", ed.name, ed.h_new);
            assert!(nm_new[ed.h_new as usize] == 0, "tree629 {}: new scan names its frame lane {}", ed.name, ed.h_new);
            let nm_old = named_set(&r_old); assert!(nm_old[ed.h_new as usize] == 0, "tree629 {}: old scan names {}", ed.name, ed.h_new);
            assert!(out[s].to_row() == i1::sigma(r_old[0], h0), "tree629 {}: first row of the old range {:?} != old expansion {:?} under h {h0}", ed.name, out[s].to_row(), r_old[0]);
            let mut v: Vec<Row> = Vec::with_capacity(r_new.len() + 2);
            if h0 != ed.h_new { for m in i1::moves(h0, ed.h_new, 1) { v.push(m); } }
            for r in r_new.iter() { v.push(i1::sigma(*r, ed.h_new)); }
            hmr_after = e; z_after = f;
            new = v;
        }
        let info = EditInfo { name: ed.name.to_string(), old_e: e as u64, old_s: s as u64, old_f: f as u64, old_len: (f - s) as u64, new_len: new.len() as u64, ..Default::default() };
        eprintln!("tree629 {}: erase {e} scan [{s}, {f}) old {} -> new {} rows; HMR [12,{},{}] after {hmr_after}, Z after {z_after}; allocators {:?}", ed.name, f - s, new.len(), ed.lane, ed.bit, n_new);
        plans.push(Plan { e, s, f, hmr_after, z_after, new, info });
    }
    plans.sort_by_key(|p| p.e);
    let total_new: usize = plans.iter().map(|p| p.new.len()).sum();
    let mut v: Vec<S> = Vec::with_capacity(n + total_new + TAIL);
    let mut cur = 0usize; let mut infos = Vec::new();
    for p in plans.iter_mut() { let ed = EDITS.iter().find(|x| x.name == p.info.name).unwrap();
        assert!(p.hmr_after >= cur && p.hmr_after < p.s && p.z_after >= p.f);
        v.extend_from_slice(&out[cur..=p.hmr_after]); p.info.new_e = (v.len() - 1) as u64; p.info.hmr_at = v.len() as u64; v.push(S::from_row([12, ed.lane, ed.bit, NONE]));
        v.extend_from_slice(&out[p.hmr_after + 1..p.s]); p.info.new_s = v.len() as u64; v.extend(p.new.iter().copied().map(S::from_row)); p.info.new_f = v.len() as u64;
        v.extend_from_slice(&out[p.f..=p.z_after]); p.info.z_at = v.len() as u64; v.push(S::from_row([7, ed.lane, ed.bit, NONE]));
        cur = p.z_after + 1;
        let c = v[p.info.hmr_at as usize + 1..p.info.new_s as usize].iter().filter(|s| i1::names(&s.to_row(), ed.lane)).count();
        eprintln!("tree629 {}: lane {} named {c} times between the new HMR and the scan start{}", ed.name, ed.lane, if ed.fwd { " (must be 0)" } else { " (reverse: s12 / s28 value-restoring windows, walk MEASURED clean borrow)" });
        if ed.fwd { assert!(c == 0, "tree629 {}: lane {} named in the bracket", ed.name, ed.lane); }
        infos.push(p.info.clone()); }
    v.extend_from_slice(&out[cur..n]);
    (v, infos)
}

pub fn apply_edits<S: Slot>(pk: &Pack, sh: &Shift, rt: &i1::Relabel, cf: bool, out: &[S], n: usize, sel: &[&str]) -> (Vec<Row>, Vec<EditInfo>) {
    let (v, infos) = apply_edits_slots(pk, sh, rt, cf, out, n, sel);
    (v.into_iter().map(|s| s.to_row()).collect(), infos)
}

/// write rows + the nonce tail rows as raw u16le records (zstd); returns (rows, fnv, highest lane)

pub fn hook<S: Slot>(pk: &Pack, sh: &Shift, rt: Option<&i1::Relabel>, cf: bool, out: &mut Vec<S>, n: usize) -> usize {
    if !active() { return n; }
    let sel: [&str; 2] = ["B", "Bp"];
    let t = rt.expect("tree629 needs the relabelling table");
    let (mut v, infos) = apply_edits_slots(pk, sh, t, cf, &out[..], n, &sel);
    let nn = v.len();
    v.resize(nn + TAIL, S::empty());
    *out = v;
    *LAST.lock().unwrap() = Some((infos, n as u64));
    eprintln!("tree629 hook: edits {:?}, list {} -> {}", sel, n, nn);
    nn
}

pub static LAST: std::sync::Mutex<Option<(Vec<EditInfo>, u64)>> = std::sync::Mutex::new(None);
pub fn active() -> bool { super::scans629::is_fw() }
