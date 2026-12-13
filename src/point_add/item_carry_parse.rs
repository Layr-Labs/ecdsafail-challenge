pub fn parse_x(rows: &[Row], p: usize, c0: u16) -> Option<(Inst, Vec<Row>, Vec<Row>)> {
    let lim = (p + 8000).min(rows.len());
    let mut skip: Vec<usize> = Vec::new();   // ORIGINAL indices of foreign records (lanes disjoint from the instance) hoisted before it
    // one parse attempt with a skip set: Ok(instance) or Err((original index of the failure, partial instance lanes))
    let attempt = |skip: &Vec<usize>| -> Result<(Vec<usize>, Inst), (usize, Vec<usize>, Vec<u16>)> {
        let idx: Vec<usize> = (p..lim).filter(|&i| !(rows[i][0] == 6 && rows[i][2] == NONE) && !skip.contains(&i)).collect();
        let fil: Vec<Row> = idx.iter().map(|&i| rows[i]).collect();
        FAIL_AT.with(|f| f.set(usize::MAX));
        match parse(&fil, 0, c0) { Some(inst) => Ok((idx, inst)), None => { let at = FAIL_AT.with(|f| f.get()); let at = if at == usize::MAX { 0 } else { at };
            Err((idx.get(at).copied().unwrap_or(usize::MAX), idx, FAIL_LANES.with(|l| l.borrow().clone()))) } } };
    // greedy: skip the first foreign-looking record at the failure each time; if that fails, a small search (the candidate that
    // parses, else the one that gets furthest)
    let greedy = |mut skip: Vec<usize>| -> Option<(Vec<usize>, Vec<usize>, Inst)> { loop {
        match attempt(&skip) { Ok((idx, inst)) => return Some((skip, idx, inst)), Err((at, idx, lanes)) => {
            if at == usize::MAX || skip.len() >= 12 || FAIL_AT.with(|f| f.get()) == usize::MAX { return None; }
            let j0 = idx.iter().position(|&i| i == at)?;
            let cand = (j0..(j0 + 6).min(idx.len())).find(|&j| { let r = rows[idx[j]]; matches!(r[0], 8 | 13) && (r[0] != 8 || r[3] == NONE) && !(1..=qubits(r[0])).any(|k| lanes.contains(&r[k])) });
            match cand { Some(j) => skip.push(idx[j]), None => return None } } } } };
    let searched = |mut skip: Vec<usize>| -> Option<(Vec<usize>, Vec<usize>, Inst)> { loop {
        match attempt(&skip) { Ok((idx, inst)) => return Some((skip, idx, inst)), Err((at, idx, lanes)) => {
            if at == usize::MAX || skip.len() >= 12 || FAIL_AT.with(|f| f.get()) == usize::MAX { return None; }
            let j0 = idx.iter().position(|&i| i == at)?;
            let mut best: Option<(usize, usize)> = None; let mut done: Option<Vec<usize>> = None;
            let fc = FAIL_CTRL.with(|f| f.get());
            let foreign = |j: usize| { let r = rows[idx[j]]; matches!(r[0], 8 | 13) && (r[0] != 8 || r[3] == NONE) && !(1..=qubits(r[0])).any(|k| lanes.contains(&r[k]) && r[k] != fc) };
            // blocks of 1..3 consecutive foreign records (a 3-CX swap of two parked lanes inside a step)
            for j in j0..(j0 + 8).min(idx.len()) { for k in 1..=3usize { if j + k > idx.len() || !(j..j + k).all(|q| foreign(q)) { break; }
                let mut sk = skip.clone(); for q in j..j + k { sk.push(idx[q]); }
                match attempt(&sk) { Ok(_) => { done = Some(sk); break; } Err((at2, _, _)) => { if at2 != usize::MAX && best.map_or(true, |b| at2 > b.0) { best = Some((at2, j * 4 + k)); } } } }
                if done.is_some() { break; } }
            if let Some(sk) = done { skip = sk; continue; }
            match best { Some((at2, jk)) if at2 > at => { let (j, k) = (jk / 4, jk % 4); for q in j..j + k { skip.push(idx[q]); } } _ => return None } } } } };
    let (sk, idx, mut inst) = match greedy(Vec::new()) { Some(x) => x, None => searched(Vec::new())? };
    skip = sk;
    // the hoisted records must not name any lane of the instance (they commute with it); checked again by the random test
    let named_inst: Vec<u16> = idx[inst.start..inst.end].iter().flat_map(|&i| (1..=qubits(rows[i][0])).map(move |j| rows[i][j])).collect();
    let mut hoist: Vec<Row> = Vec::new();
    // (a hoisted record may name an instance lane that the instance does not touch before the record's position, e.g. the
    // move that clears a carry-out lane; the random check of the replacement decides)
    let _ = &named_inst;
    for &i in skip.iter() { let r = rows[i]; if i >= idx[inst.start] && i < idx[inst.end - 1] { if (1..=qubits(r[0])).any(|k| r[k] == c0) { FAIL.with(|f| f.set(98)); return None; } } }
    // place each skipped record by the instance lanes it names: none -> before the replacement; after the last instance use of
    // every such lane -> after it; before the first use -> before it; otherwise the instance is not converted
    let mut tail: Vec<Row> = Vec::new();
    { let mut sk = skip.clone(); sk.sort();
      for &i in sk.iter() { if !(i > idx[inst.start] && i < idx[inst.end - 1]) { continue; } let r = rows[i];
        let ls: Vec<u16> = (1..=qubits(r[0])).map(|k| r[k]).filter(|l| named_inst.contains(l)).collect();
        if ls.is_empty() { hoist.push(r); continue; }
        let uses: Vec<usize> = idx[inst.start..inst.end].iter().copied().filter(|&j| (1..=qubits(rows[j][0])).any(|k| ls.contains(&rows[j][k]))).collect();
        if i > *uses.last().unwrap() { tail.push(r); } else if i < uses[0] { hoist.push(r); } else { FAIL.with(|f| f.set(96)); return None; } } }
    let (s, e) = (idx[inst.start], idx[inst.end - 1] + 1);
    let named: Vec<(usize, u16)> = idx[inst.start..inst.end].iter().flat_map(|&i| (1..=qubits(rows[i][0])).map(move |j| (i, rows[i][j]))).collect();
    let (mut pre, mut post) = (hoist, Vec::new());
    for i in s..e { let r = rows[i]; if !(r[0] == 6 && r[2] == NONE) { continue; } let l = r[1];
        let uses: Vec<usize> = named.iter().filter(|x| x.1 == l).map(|x| x.0).collect();
        if uses.is_empty() || i < uses[0] { pre.push(r); } else if i > *uses.last().unwrap() { post.push(r); } else { FAIL.with(|f| f.set(99)); return None; } }
    inst.start = s; inst.end = e;
    let mut post2 = tail; post2.extend(post);
    Some((inst, pre, post2))
}
