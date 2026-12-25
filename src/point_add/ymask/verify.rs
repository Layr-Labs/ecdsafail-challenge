use super::super::{post_pass, row_to_op};
use super::*;
use crate::sim::Simulator;
use ruint::aliases::{U256 as U, U512 as L};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
fn p() -> U {
    U::MAX - U::from(0x1000003d0u64)
}
fn word(r: &mut impl XofReader) -> U {
    let mut a = [0u8; 32];
    r.read(&mut a);
    U::from_le_bytes(a)
}
fn wr(q: &mut [u64], a: &S, i: usize, x: U) {
    for (j, &v) in a.iter().enumerate() {
        q[v as usize] = (q[v as usize] & !(1 << i)) | ((x.bit(j) as u64) << i)
    }
}
fn rd(q: &[u64], a: &S, i: usize) -> U {
    let mut x = U::ZERO;
    for (j, &v) in a.iter().enumerate() {
        x.set_bit(j, (q[v as usize] >> i) & 1 == 1)
    }
    x
}
fn layout(n: usize) -> (V, V, V, V, V, usize) {
    let w = if n == 129 { 628 } else { 627 };
    let sig = if n == 129 { 508 } else { 503 };
    let mut q: V = (0..w as i32).filter(|&i| i != sig).collect();
    let r = q.drain(..n).collect();
    let y = q.drain(..256).collect();
    let a = q.split_off(q.len() - n - 4);
    q.push(sig);
    (r, y, a[..n].to_vec(), a[n..].to_vec(), q, w)
}
fn apply(s: &mut Simulator<impl XofReader>, g: &[Row]) {
    let mut state = crate::sim::SimExecState::new();
    for b in g.chunks(8192) {
        let v: Vec<_> = b.iter().copied().map(row_to_op).collect();
        s.apply_chunk(&mut state, v.iter())
    }
}
fn cc(g: &G) -> usize {
    g.iter().filter(|x| x[0] == 13).count()
}
fn rng(label: &str, n: usize) -> impl XofReader {
    let mut h = Shake256::default();
    h.update(format!("t121/20261213/ymask/{label}/{n}").as_bytes());
    h.finalize_xof()
}
#[test]
fn parts() {
    for n in [129, 127] {
        let (r, y, k, h, d, width) = layout(n);
        let mut stream = rng("parts", n);
        let mut random = rng("inputs", n);
        let mut s = Simulator::new(width, 65536, &mut stream);
        let mut expected = s.qubits.clone();
        let mut g = C { width, g: vec![], clean_spare: None };
        for stage in ["first", "pmod", "inv", "mask"] {
            g.g.clear();
            s.qubits.fill(0);
            let mut er = vec![];
            match stage {
                "first" => g.mul1(&r, &y, &k, &h, &d),
                "pmod" => g.pmod(&r, &k, h[0], h[1], &y),
                "inv" => g.inv(&r, &k, &h, &y),
                _ => g.mask(&r, &cat(&y, &h[..3]), &k, h[3], &d),
            }
            eprintln!("stage {stage} n={n} ops={} ccx={}", g.g.len(), cc(&g.g));
            for i in 0..64 {
                let a = match i {
                    0..=7 => U::from(i + 1),
                    8 => U::ONE << (n - 1),
                    9 => (U::ONE << n) - U::ONE,
                    10..=15 => U::ONE << [16, 32, 63, 95, 100, 117][i - 10],
                    _ => word(&mut random) >> (256 - n),
                };
                let b = match i % 8 {
                    0 => U::ZERO,
                    1 => p() - U::ONE,
                    _ => word(&mut random) % p(),
                };
                let u = if a == U::ONE {
                    U::ZERO
                } else {
                    (p() % a).inv_mod(a).unwrap()
                };
                wr(&mut s.qubits, &r, i, a);
                wr(&mut s.qubits, &y, i, b);
                wr(&mut s.qubits, &d, i, word(&mut random));
                if stage == "mask" {
                    wr(&mut s.qubits, &k, i, u)
                }
                for j in 0..width {
                    expected[j] = (expected[j] & !(1 << i)) | (s.qubits[j] & (1 << i));
                }
                match stage {
                    "first" => {
                        let m = a >> a.trailing_zeros();
                        let b2 = b.mul_mod(U::ONE << a.trailing_zeros(), p());
                        let prod = L::from(m) * L::from(b2);
                        wr(&mut expected, &y, i, b.mul_mod(a, p()));
                        wr(&mut expected, &k, i, U::from(prod / L::from(p())));
                    }
                    "pmod" => wr(&mut expected, &k, i, p() % a),
                    "inv" => wr(&mut expected, &k, i, u),
                    _ => {
                        let t = L::from(b) + ((L::from(u) * L::from(a)) << (n - a.bit_len()));
                        wr(&mut expected, &y, i, U::from(t & L::from(U::MAX)));
                        wr(&mut expected, &h[..3], i, U::from(t >> 256usize));
                    }
                }
                er.push((a, b));
            }
            apply(&mut s, &g.g);
            let bad = s
                .qubits
                .iter()
                .zip(&expected)
                .fold(s.phase, |t, (x, y)| t | (x ^ y));
            if bad != 0 {
                let i = bad.trailing_zeros() as usize;
                eprintln!("bad {stage} mask={bad:x} shot={i} input={:x?}", er[i]);
                for w in [&r, &y, &k, &h, &d] {
                    eprintln!(
                        "got {:x} expected {:x}",
                        rd(&s.qubits, w, i),
                        rd(&expected, w, i)
                    )
                }
            }
            assert_eq!(bad, 0);
            eprintln!("PASS {stage} 64/64 phase=0 spectators=clean");
        }
    }
}
#[test]
fn step() {
    for n in [129, 127] {
        let (r, y, k, h, d, width) = layout(n);
        let mut stream = rng("step", n);
        let mut random = rng("step-inputs", n);
        let mut s = Simulator::new(width, 65536, &mut stream);
        let mut g = C { width, g: vec![], clean_spare: None };
        let a = &y[..n];
        let c = y[n];
        let f = h[3];
        for name in ["norm", "pack", "double", "add", "divide"] {
            g.g.clear();
            let normal = |g: &mut C| g.norm(&r, &k, f);
            if name != "divide" {
                normal(&mut g)
            }
            let cut = g.g.len();
            match name {
                "add" => g.mac(
                    &r,
                    &k,
                    a,
                    c,
                    f,
                    &d.iter()
                        .copied()
                        .chain(y[n + 1..].iter().copied())
                        .collect::<V>(),
                ),
                "double" => g.double(&r, &k, f, &y),
                "pack" => g.pack(&r, a, h[0], h[1], f),
                "divide" => g.divide(&r, &y),
                _ => (),
            }
            eprintln!("{name} {n} {} T {}", g.g.len() - cut, cc(&g.g));
            if name != "divide" {
                g.rev(normal)
            }
            for block in 0..6 {
                s.qubits.fill(0);
                let mut exp = s.qubits.clone();
                let mut log = vec![];
                for i in 0..64 {
                    let j = block * 64 + i;
                    let sh = if j < 129 { j % n } else { (j % 13).min(n - 1) };
                    let t = if j < 129 { 0 } else { (j % 97).min(n - 1 - sh) };
                    let l = sh + t;
                    let m = (word(&mut random) >> (256 - n + l)) | U::ONE | (U::ONE << (n - l - 1));
                    let v = m << t;
                    let modulus = m << l;
                    let kv = word(&mut random) % m;
                    let av = word(&mut random) % modulus;
                    let b = word(&mut random);
                    let v = if name == "divide" { modulus } else { v };
                    wr(&mut s.qubits, &r, i, v);
                    wr(&mut s.qubits, &k, i, kv);
                    wr(&mut s.qubits, &d, i, word(&mut random));
                    wr(&mut s.qubits, &y, i, b);
                    if name != "divide" {
                        wr(&mut s.qubits, a, i, av);
                    }
                    for u in 0..width {
                        exp[u] = (exp[u] & !(1 << i)) | (s.qubits[u] & (1 << i));
                    }
                    match name {
                        "add" => wr(
                            &mut exp,
                            &k,
                            i,
                            if b.bit(n) { (kv + (av >> l)) % m } else { kv },
                        ),
                        "double" => wr(&mut exp, &k, i, (kv + kv) % m),
                        "pack" => wr(&mut exp, a, i, ((av % m) << l) | (av / m)),
                        "divide" => {
                            let val = b & (U::MAX >> 1usize);
                            wr(&mut s.qubits, &y, i, val);
                            wr(&mut exp, &y, i, (val % v) | ((val / v) << n))
                        }
                        _ => (),
                    }
                    log.push((sh, t, m, kv, av, b.bit(n)));
                }
                apply(&mut s, &g.g);
                let bad = s
                    .qubits
                    .iter()
                    .zip(&exp)
                    .fold(s.phase, |t, (x, y)| t | (x ^ y));
                if bad != 0 {
                    let i = bad.trailing_zeros() as usize;
                    eprintln!("bad {name} mask={bad:x} shot={i} input={:x?}", log[i]);
                    for w in [&r, &y, &k, &h, &d] {
                        eprintln!(
                            "got {:x} expected {:x}",
                            rd(&s.qubits, w, i),
                            rd(&exp, w, i)
                        )
                    }
                }
                assert_eq!(bad, 0)
            }
        }
    }
}
#[test]
fn smoke() {
    for n in [129, 127] {
        let (r, y, k, h, d, width) = layout(n);
        let mut stream = rng("smoke", n);
        let mut random = rng("smoke-inputs", n);
        let mut s = Simulator::new(width, 65536, &mut stream);
        let mut exp = s.qubits.clone();
        let g = emit(&r, &y, &cat(&k, &h), &d, 31000);
        eprintln!("full {n} ops {} ccx {}", g.len(), cc(&g));
        for i in 0..64 {
            let a = match i {
                0..=7 => U::from(i + 1),
                8 => U::ONE << (n - 1),
                9 => (U::ONE << n) - U::ONE,
                10..=15 => U::ONE << [16, 32, 63, 95, 100, 117][i - 10],
                _ => word(&mut random) >> (256 - n),
            };
            let b = match i % 8 {
                0 => U::ZERO,
                1 => p() - U::ONE,
                _ => word(&mut random) % p(),
            };
            wr(&mut s.qubits, &r, i, a);
            wr(&mut s.qubits, &y, i, b);
            wr(&mut s.qubits, &d, i, word(&mut random));
            for u in 0..width {
                exp[u] = (exp[u] & !(1 << i)) | (s.qubits[u] & (1 << i));
            }
            wr(&mut exp, &y, i, b.mul_mod(a, p()));
        }
        let mut a = 0;
        let mut basis = vec![];
        for (i, row) in g.iter().enumerate() {
            if [7, 12].contains(&row[0]) {
                if a < i {
                    apply(&mut s, &g[a..i]);
                }
                let bit = row[2] - 31000;
                let val = s.qubits[row[1] as usize];
                if row[0] == 12 {
                    assert_eq!(bit as usize, basis.len());
                    basis.push(val)
                } else if val != basis[bit as usize] {
                    eprintln!("disagree bit {bit} mask {:016x}", val ^ basis[bit as usize]);
                }
                apply(&mut s, &g[i..=i]);
                a = i + 1;
            }
        }
        apply(&mut s, &g[a..]);
        eprintln!(
            "end n={n} phase={:016x} wrong wires={}",
            s.phase,
            s.qubits.iter().zip(&exp).filter(|(a, b)| a != b).count()
        );
        assert_eq!(s.phase, 0);
        assert_eq!(exp, s.qubits);
    }
}
fn inspect(n: usize, label: &str, g: &[Row], width: usize) {
    let mut count = [0u64; 19];
    let mut max = 0;
    for &[op, a, b, c] in g {
        count[op as usize] += 1;
        let q = match op {
            6 | 7 | 12 => a,
            8 | 9 => {
                assert_ne!(a, b);
                a.max(b)
            }
            13 => {
                assert!(a != b && b != c && a != c);
                a.max(b).max(c)
            }
            4 => 0,
            _ => panic!("unexpected kind {op}"),
        };
        max = max.max(q);
    }
    eprintln!(
        "CENSUS n={n} {label} Q={} ops={} T={} kinds={count:?}",
        max + 1,
        g.len(),
        count[13]
    );
    assert_eq!(max as usize + 1, width);
}
#[test]
#[ignore]
fn post_counts() {
    for n in [129, 127] {
        let (r, y, k, h, d, width) = layout(n);
        let raw = emit(&r, &y, &cat(&k, &h), &d, 31000);
        inspect(n, "raw", &raw, width);
        let mut rows: Vec<_> = raw.into_iter().map(post_pass::R8).collect();
        let cuts = post_pass::cuts(&rows);
        eprintln!("cuts {cuts:?}");
        let mut work = vec![];
        for &i in cuts[..cuts.len() - 1].iter().rev() {
            let x = rows.split_off(i);
            rows.shrink_to_fit();
            work.push(x);
        }
        let mut out = vec![];
        while !work.is_empty() {
            let jobs: Vec<_> = (0..3)
                .filter_map(|_| work.pop())
                .map(|v| {
                    std::thread::Builder::new()
                        .stack_size(64 << 20)
                        .spawn(move || {
                            let t = std::time::Instant::now();
                            let o = post_pass::run_chunk(
                                v.into_iter().map(|x| x.0).collect(),
                                post_pass::RECIPE,
                            );
                            eprintln!("post n={n} rows={} {:?}", o.len(), t.elapsed());
                            o
                        })
                        .unwrap()
                })
                .collect();
            for j in jobs {
                out.extend(j.join().unwrap())
            }
        }
        inspect(n, "stock-post", &out, width);
        use std::io::Write;
        let mut f =
            std::io::BufWriter::new(std::fs::File::create(format!("target/ym{n}.rows")).unwrap());
        for r in &out {
            for v in r {
                f.write_all(&v.to_le_bytes()).unwrap()
            }
        }
        f.flush().unwrap();
    }
}
// Independent field oracle and deterministic test vectors. One data case
// per 16 slots, with independently sampled spectators and Hmr coins.
fn cases(n: usize) -> Vec<(U, U)> {
    let curve = quantum_ecc::eval_stream::secp256k1();
    assert_eq!(p(), curve.modulus);
    let mut out = vec![];
    let mut random = rng("qual-field-v1", n);
    for _ in 0..64 {
        let (x, y) = curve.mul(curve.gx, curve.gy, word(&mut random) % curve.order);
        assert!(curve.is_on_curve(x, y));
        let r = (x >> (256 - n)).max(U::ONE);
        out.push((r, y));
    }
    let mut edge = vec![];
    for s in [0usize, 1, 6, 16] {
        for t in [0usize, 1, 2, 3, 7, 16] {
            let r =
                ((word(&mut random) >> (256 - n + s + t)) | U::ONE | (U::ONE << (n - s - t - 1)))
                    << t;
            assert_eq!((n - r.bit_len(), r.trailing_zeros()), (s, t));
            edge.push((r, word(&mut random) % p()))
        }
    }
    for r in [
        U::ONE,
        U::from(2),
        U::ONE << 16usize,
        U::ONE << (n - 1),
        (U::ONE << n) - U::ONE,
    ] {
        edge.push((r, U::ZERO));
        edge.push((r, p() - U::ONE));
    }
    // Choose r with product in each reachable band, then straddle the
    // next exact multiple of 2^256. Test both sides and the boundary.
    let mut bands = vec![false; if n == 129 { 4 } else { 1 }];
    for _ in 0..4096 {
        let r = (word(&mut random) >> (256 - n)) | (U::ONE << (n - 1));
        let u = (p() % r).inv_mod(r).unwrap();
        let v = L::from(r) * L::from(u);
        let i = (v >> 256usize).to::<usize>();
        if bands[i] {
            continue;
        }
        let point = ((L::from(i + 1)) << 256usize) - v;
        if point <= L::ONE || point + L::ONE >= L::from(p()) {
            continue;
        }
        for z in [point - L::ONE, point, point + L::ONE] {
            edge.push((r, U::from(z)))
        }
        bands[i] = true;
        if bands.iter().all(|x| *x) {
            break;
        }
    }
    assert!(bands.iter().all(|x| *x));
    while edge.len() % 4 != 0 {
        edge.push((U::from(3 + edge.len()), p() - U::ONE));
    }
    for (j, (r, y)) in edge.into_iter().enumerate() {
        let w = y.mul_mod(r.inv_mod(p()).unwrap(), p());
        assert_eq!(w.mul_mod(r, p()), y);
        eprintln!(
            "EDGE n={n} id={j} clz={} ctz={} r={r:x} Y={y:x}",
            n - r.bit_len(),
            r.trailing_zeros()
        );
        out.extend(std::iter::repeat((r, w)).take(16));
    }
    out
}
fn stock(n: usize, label: &str, g: &G, cases: &[(U, U)]) {
    let (r, y, k, h, d, width) = layout(n);
    let mut coins = rng(&format!("qual-coins-v1-{label}"), n);
    let mut dirty = rng("qual-loans-v1", n);
    let mut trans = [0usize; 5];
    for (b, group) in cases.chunks_exact(64).enumerate() {
        let mut s = Simulator::new(width, 65536, &mut coins);
        let mut exp = vec![0; width];
        let mut witness = vec![0u64; width];
        for (i, &(a, w)) in group.iter().enumerate() {
            let want = a.mul_mod(w, p());
            let u = if a == U::ONE {
                U::ZERO
            } else {
                (p() % a).inv_mod(a).unwrap()
            };
            let scale = n - a.bit_len();
            let divisor = a << scale;
            let product = L::from(divisor) * L::from(u);
            let wrap = ((product + L::from(want)) >> 256usize).to::<usize>();
            assert!(wrap <= if n == 129 { 4 } else { 1 });
            trans[wrap] += 1;
            let m = a >> a.trailing_zeros();
            let q = want / divisor;
            let z = if m == U::ONE {
                U::ZERO
            } else {
                let t = want.mul_mod((q + u) % m, m);
                if t == U::ZERO {
                    t
                } else {
                    m - t
                }
            };
            wr(&mut witness, &k, i, z);
            wr(&mut witness, &r, i, u);
            wr(&mut witness, &h, i, U::from(wrap));
            wr(&mut s.qubits, &r, i, a);
            wr(&mut s.qubits, &y, i, w);
            wr(&mut s.qubits, &d, i, word(&mut dirty));
            for u in 0..width {
                exp[u] = (exp[u] & !(1 << i)) | (s.qubits[u] & (1 << i));
            }
            wr(&mut exp, &y, i, want);
        }
        let mut start = 0;
        let mut measured = vec![false; 2 * n + 3];
        let mut debt = vec![0u64; 65536];
        let mut pairs = 0;
        for (i, &[op, a, bit, c]) in g.iter().enumerate() {
            if matches!(op, 7 | 9 | 12 | 4) {
                apply(&mut s, &g[start..i]);
                match op {
                    12 => {
                        assert_eq!(debt[bit as usize], 0);
                        debt[bit as usize] = s.qubits[a as usize];
                        pairs += 1;
                        if (31000..31000 + (2 * n + 3) as u16).contains(&bit) {
                            let j = (bit - 31000) as usize;
                            let q = if j < n {
                                k[j]
                            } else if j < 2 * n {
                                r[j - n]
                            } else {
                                h[j - 2 * n]
                            };
                            assert_eq!(
                                s.qubits[a as usize], witness[q as usize],
                                "n={n} {label} batch={b} kind={op} bit={j}"
                            );
                            assert!(!measured[j]);
                            measured[j] = true;
                        }
                    }
                    7 => debt[bit as usize] ^= s.qubits[a as usize],
                    9 => debt[c as usize] ^= s.qubits[a as usize] & s.qubits[bit as usize],
                    4 => assert_eq!(debt[a as usize], 0),
                    _ => unreachable!(),
                }
                start = i;
            } else if op == 6 {
                assert_eq!(bit, u16::MAX)
            } else if op == 8 {
                assert_eq!(c, u16::MAX)
            }
        }
        apply(&mut s, &g[start..]);
        assert!(measured.iter().all(|x| *x));
        assert!(debt.iter().all(|&x| x == 0), "unpaid phase coefficient");
        let dif = |set: &S| {
            set.iter()
                .fold(0u64, |a, &i| a | (exp[i as usize] ^ s.qubits[i as usize]))
        };
        let (val, anc, spec) = (dif(&cat(&y, &r)), dif(&cat(&h, &k)), dif(&d));
        eprintln!("CHECK {label} n={n} batch={b} shots=64 value={val:x} scratch={anc:x} spectator={spec:x} phase={:x} matched={} T={}",s.phase,pairs,s.stats.toffoli_gates/64);
        assert_eq!(val | anc | spec | s.phase, 0);
    }
    assert!(trans[..if n == 129 { 5 } else { 2 }].iter().all(|&c| c > 0));
    eprintln!(
        "PASS {label} n={n} field=64 edge={} draws=16 wraps={trans:?}",
        (cases.len() - 64) / 16
    )
}
#[test]
#[ignore]
fn qualify() {
    for n in [129, 127] {
        let (r, y, k, h, d, width) = layout(n);
        let v = cases(n);
        for label in ["raw", "stock-post", "literal-post"] {
            let g = if label == "raw" {
                emit(&r, &y, &cat(&k, &h), &d, 31000)
            } else {
                let bytes = std::fs::read(format!("target/ym{n}.rows")).unwrap();
                assert_eq!(bytes.len() % 8, 0);
                bytes
                    .chunks_exact(8)
                    .map(|s| std::array::from_fn(|j| u16::from_le_bytes([s[2 * j], s[2 * j + 1]])))
                    .collect::<G>()
            };
            let g = if label == "literal-post" {
                literal_post(&g)
            } else {
                g
            };
            inspect(n, label, &g, width);
            if label != "stock-post" {
                assert!(g.iter().all(|x| matches!(x[0], 6 | 7 | 8 | 12 | 13)))
            }
            if label != "raw" {
                assert!(g.len() <= if n == 129 { 125_000_000 } else { 120_000_000 });
            }
            stock(n, label, &g, &v);
        }
    }
}

#[test]
fn test_ymask_625_full_cert() {
    // Exact Q = 625 Wall 1 Big-4 seam: r=0..128, y=256..512, clean=128..256 + [623, 624], pass=512..623 (incl sigma=622)
    let r: V = (0..128).collect();
    let y: V = (256..512).collect();
    let mut clean: V = (128..256).collect();
    clean.push(623);
    clean.push(624);
    let pass: V = (512..623).collect();
    let width = 625usize;
    let bit0 = 64000u16;

    let g = emit_impl_625(&r, &y, &clean, &pass, bit0);
    let mut max_q = 0u16;
    let mut hmr = 0usize;
    let mut max_bit = 0u16;
    for &[op, a, b, c] in &g {
        match op {
            6 => max_q = max_q.max(a),
            8 => { max_q = max_q.max(a).max(b); }
            13 => { max_q = max_q.max(a).max(b).max(c); }
            12 => { hmr += 1; max_q = max_q.max(a); max_bit = max_bit.max(b); }
            7 => { max_q = max_q.max(a); max_bit = max_bit.max(b); }
            _ => panic!("unexpected op {}", op),
        }
    }
    assert!(max_q <= 624, "I2_625 max_q={} > 624!", max_q);
    assert!(max_bit < 65533, "I2_625 max_bit={} >= 65533", max_bit);
    let ccx_cnt = cc(&g);

    // 64-lane real Simulator test (corners + random + adversarial dirty passengers)
    let mut stream = rng("ymask625-sim", 128);
    let mut random = rng("ymask625-in", 128);
    let mut s = Simulator::new(width, 65536, &mut stream);
    let mut exp = vec![0u64; width];
    let pp = p();
    for i in 0..64 {
        let a = match i {
            0..=7 => U::from((i + 1) as u64),
            8 => U::ONE << 127,
            9 => (U::ONE << 128) - U::ONE,
            10 => (U::ONE << 127) - U::ONE,
            11 => (U::ONE << 127) + U::ONE,
            12 => (U::ONE << 127) + U::from(2u64),
            13 => (U::ONE << 127) + U::from(4u64),
            14 => U::from(6u64),
            15 => U::from(12u64),
            _ => {
                let x = word(&mut random) >> 128;
                if x == U::ZERO { U::from(7u64) } else { x }
            }
        };
        let b = match i % 8 {
            0 => U::ZERO,
            1 => pp - U::ONE,
            2 => U::ONE,
            _ => word(&mut random) % pp,
        };
        let d_val = word(&mut random);
        wr(&mut s.qubits, &r, i, a);
        wr(&mut s.qubits, &y, i, b);
        wr(&mut s.qubits, &pass, i, d_val);
        for j in 0..width {
            exp[j] = (exp[j] & !(1u64 << i)) | (s.qubits[j] & (1u64 << i));
        }
        wr(&mut exp, &y, i, b.mul_mod(a, pp));
    }
    apply(&mut s, &g);
    let dif = |set: &S| set.iter().fold(0u64, |acc, &q| acc | (exp[q as usize] ^ s.qubits[q as usize]));
    let (v_err, c_err, p_err) = (dif(&cat(&r, &y)), dif(&clean), dif(&pass));
    assert_eq!(v_err | c_err | p_err | s.phase, 0,
        "I2_625 SIM FAIL: val={v_err:x} clean={c_err:x} pass={p_err:x} phase={:x}", s.phase);

    // Positive-control mutant: omitting bit_sg1 repayment MUST trigger nonzero phase!
    let gm = emit_impl_625_sg_mutant(&r, &y, &clean, &pass, bit0);
    let mut sm_xof = rng("ymask625-mut-sim", 128);
    let mut sm = Simulator::new(width, 65536, &mut sm_xof);
    let mut rm = rng("ymask625-in", 128);
    for i in 0..64 {
        let a = match i {
            0..=7 => U::from((i + 1) as u64),
            8 => U::ONE << 127,
            9 => (U::ONE << 128) - U::ONE,
            10 => (U::ONE << 127) - U::ONE,
            11 => (U::ONE << 127) + U::ONE,
            12 => (U::ONE << 127) + U::from(2u64),
            13 => (U::ONE << 127) + U::from(4u64),
            14 => U::from(6u64),
            15 => U::from(12u64),
            _ => {
                let x = word(&mut rm) >> 128;
                if x == U::ZERO { U::from(7u64) } else { x }
            }
        };
        let b = match i % 8 {
            0 => U::ZERO,
            1 => pp - U::ONE,
            2 => U::ONE,
            _ => word(&mut rm) % pp,
        };
        let d_val = word(&mut rm);
        wr(&mut sm.qubits, &r, i, a);
        wr(&mut sm.qubits, &y, i, b);
        wr(&mut sm.qubits, &pass, i, d_val);
    }
    apply(&mut sm, &gm);
    assert_ne!(sm.phase, 0, "I2_625 sg_mutant FAILED to detect missing phase repayment!");

    eprintln!(
        "I2_625_CERT: PASS 64/64 | max_q={} (Q=625) | raw_ops={} | ccx={} | hmr={} | max_bit={} | sg_mutant_phase={:#x}",
        max_q, g.len(), ccx_cnt, hmr, max_bit, sm.phase
    );
}

fn layout_624() -> (V, V, V, i32, V, usize) {
    let r: V = (0..128).collect();
    let y: V = (256..512).collect();
    let k: V = (128..256).collect();
    let h0 = 623i32;
    let pass: V = (512..623).collect();
    (r, y, k, h0, pass, 624usize)
}

fn build_q624_batch(batch_idx: usize, random: &mut impl XofReader) -> Vec<(U, U)> {
    let pp = p();
    let curve = quantum_ecc::eval_stream::secp256k1();
    let mut out = Vec::with_capacity(64);
    if batch_idx == 0 {
        // Explicit corners covering ALL branches of signrec_624, norm, pack, transfer_overflow, wrap=0/1!
        let corners_r: [U; 24] = [
            U::from(1u64),
            U::from(2u64),
            U::from(3u64),
            U::from(4u64),
            U::from(5u64),
            U::from(6u64),
            U::from(7u64),
            U::from(8u64),
            U::from(12u64),
            (U::ONE << 127) - U::ONE,
            U::ONE << 127,
            (U::ONE << 127) + U::ONE,
            (U::ONE << 127) + U::from(2u64),
            (U::ONE << 127) + U::from(3u64),
            (U::ONE << 127) + U::from(4u64),
            (U::ONE << 128) - U::from(2u64),
            (U::ONE << 128) - U::ONE,
            U::ONE << 16usize,
            U::ONE << 32usize,
            U::ONE << 63usize,
            U::ONE << 95usize,
            (U::ONE << 126) + U::ONE,
            (U::ONE << 125) + U::from(2u64),
            (U::ONE << 118) + U::from(3u64), // s = 9 boundary!
        ];
        for (i, &a) in corners_r.iter().enumerate() {
            let b = match i % 4 {
                0 => U::ZERO,
                1 => pp - U::ONE,
                2 => U::ONE,
                _ => word(random) % pp,
            };
            out.push((a, b));
        }
        // 4 explicit transfer_overflow triggers: Y = q_max * r_norm (a_arith == 0!) with q_masked[129] == 1!
        for &(base, step) in &[
            ((U::ONE << 127usize) + U::ONE, 2u64),
            ((U::ONE << 127usize) + U::from(2u64), 4u64),
            ((U::ONE << 126usize) + U::ONE, 2u64),
            ((U::ONE << 125usize) + U::from(2u64), 4u64),
        ] {
            let mut a = base;
            let w = loop {
                let s = 128 - a.bit_len();
                let r_norm = a << s;
                let q_max = (pp - U::ONE) / r_norm;
                let y_want = q_max * r_norm;
                let u = (pp % a).inv_mod(a).unwrap();
                if y_want < pp && (L::from(q_max) + L::from(u)) >> 129usize >= L::ONE {
                    let w = y_want.mul_mod(a.inv_mod(pp).unwrap(), pp);
                    assert_eq!(w.mul_mod(a, pp), y_want);
                    break w;
                }
                a += U::from(step);
            };
            out.push((a, w));
        }
        // 4 explicit wrap=0/1 straddles at 2^256 boundary
        for &a in &[
            (U::ONE << 127usize) + U::from(5u64),
            (U::ONE << 127usize) + U::from(6u64),
        ] {
            let u = (pp % a).inv_mod(a).unwrap();
            let v = L::from(a) * L::from(u);
            if v < (L::ONE << 256usize) {
                let pt = (L::ONE << 256usize) - v;
                if pt > L::ONE && pt + L::ONE < L::from(pp) {
                    for z in [pt - L::ONE, pt] {
                        let y_want = U::from(z);
                        let w = y_want.mul_mod(a.inv_mod(pp).unwrap(), pp);
                        out.push((a, w));
                    }
                }
            }
        }
        // Sweep s = 0..16, t = 0..16 and secp256k1 points to fill 64 shots
        let st_pairs = [
            (0usize, 0usize), (0, 1), (0, 8), (0, 16),
            (1, 0), (1, 1), (2, 0), (4, 3),
            (7, 0), (8, 0), (8, 1), (9, 0),
            (9, 1), (10, 5), (16, 16), (64, 32),
            (118, 0), (120, 4), (126, 0), (127, 0),
        ];
        for &(s, t) in &st_pairs {
            if out.len() >= 64 {
                break;
            }
            let r_val = if s + t == 127 {
                U::ONE << t
            } else {
                ((word(random) >> (128 + s + t)) | U::ONE | (U::ONE << (127 - s - t))) << t
            };
            out.push((r_val, word(random) % pp));
        }
        while out.len() < 64 {
            let (x, yv) = curve.mul(curve.gx, curve.gy, word(random) % curve.order);
            let a = (x >> 128usize).max(U::ONE);
            out.push((a, yv));
        }
    } else {
        // Batches 1..=3: secp256k1 curve points + full-spectrum random (r, w) across all branches
        for i in 0..64 {
            if i < 32 {
                let (x, yv) = curve.mul(curve.gx, curve.gy, word(random) % curve.order);
                let a = (x >> 128usize).max(U::ONE);
                out.push((a, yv));
            } else {
                let s = (batch_idx * 17 + i) % 128;
                let a = if s == 127 {
                    U::ONE
                } else {
                    (word(random) >> (128 + s)) | (U::ONE << (127 - s))
                };
                let b = word(random) % pp;
                out.push((a, b));
            }
        }
    }
    assert_eq!(out.len(), 64);
    out
}

#[test]
fn test_ymask_624_stages() {
    let (r, y, k, h0, pass, width) = layout_624();
    let r_lo = &r[..127];
    let r_top = r[127];
    let pp = p();
    let mut stream = rng("ymask624-stages-sim", 128);
    let mut random = rng("ymask624-stages-in", 128);
    let batch0 = build_q624_batch(0, &mut random);

    // 1. mul1_624
    {
        let mut g = C { width, g: vec![], clean_spare: None };
        g.mul1_624(&r, &y, &k, h0, &pass);
        let mut s = Simulator::new(width, 65536, &mut stream);
        let mut exp = vec![0u64; width];
        for (i, &(a, b)) in batch0.iter().enumerate() {
            wr(&mut s.qubits, &r, i, a);
            wr(&mut s.qubits, &y, i, b);
            wr(&mut s.qubits, &pass, i, word(&mut random));
            for q in 0..width { exp[q] = (exp[q] & !(1 << i)) | (s.qubits[q] & (1 << i)); }
            let m = a >> a.trailing_zeros();
            let b2 = b.mul_mod(U::ONE << a.trailing_zeros(), pp);
            let prod = L::from(m) * L::from(b2);
            wr(&mut exp, &y, i, b.mul_mod(a, pp));
            wr(&mut exp, &k, i, U::from(prod / L::from(pp)));
        }
        apply(&mut s, &g.g);
        let bad = s.qubits.iter().zip(&exp).fold(s.phase, |t, (x, y)| t | (x ^ y));
        assert_eq!(bad, 0, "Q624 stage mul1_624 FAIL bad={bad:x}");
        eprintln!("Q624_STAGE mul1_624 PASS 64/64 ops={} ccx={}", g.g.len(), cc(&g.g));
    }

    // 2. rev_norm_0clean (norm + rev_norm_0clean == I across all clz/ctz!)
    {
        let mut g = C { width, g: vec![], clean_spare: None };
        g.norm(&r, &k, h0);
        g.rev_norm_0clean(&r, &k, pass[0]);
        let mut s = Simulator::new(width, 65536, &mut stream);
        let mut exp = vec![0u64; width];
        for (i, &(a, _)) in batch0.iter().enumerate() {
            let m = a >> a.trailing_zeros();
            let kv = word(&mut random) % m;
            wr(&mut s.qubits, &r, i, a);
            wr(&mut s.qubits, &k, i, kv);
            wr(&mut s.qubits, &y, i, word(&mut random));
            wr(&mut s.qubits, &pass, i, word(&mut random));
            for q in 0..width { exp[q] = (exp[q] & !(1 << i)) | (s.qubits[q] & (1 << i)); }
        }
        apply(&mut s, &g.g);
        let bad = s.qubits.iter().zip(&exp).fold(s.phase, |t, (x, y)| t | (x ^ y));
        assert_eq!(bad, 0, "Q624 stage rev_norm_0clean FAIL bad={bad:x}");
        eprintln!("Q624_STAGE rev_norm_0clean PASS 64/64 ops={} ccx={}", g.g.len(), cc(&g.g));
    }

    // 3. pack_1clean_rtop1, pack_clean_ladder_rtop1, double_rtop1_alt, mac_rtop1 (both reuse_eq=true/false & overflow!)
    for name in ["pack1", "pack_ladder", "double_rtop1", "mac_rtop1_reuse", "mac_rtop1_full", "mac_rtop1_ov"] {
        let mut g = C { width, g: vec![], clean_spare: None };
        let a_reg = &y[..128];
        let c_bit = y[128];
        let qs_rest: V = y[129..].to_vec();
        g.norm(&r, &k, h0);
        match name {
            "pack1" => {
                g.x(r_top);
                g.pack_1clean_rtop1(r_lo, a_reg, r_top, y[128]);
                g.x(r_top);
            }
            "pack_ladder" => {
                g.x(r_top);
                g.pack_clean_ladder_rtop1(r_lo, a_reg, k[125], k[126], k[127], &k[9..125]);
                g.x(r_top);
            }
            "double_rtop1" => {
                g.x(r_top);
                g.xs(r_lo);
                let mut st = g.prefix_alt_enter(r_lo, &qs_rest);
                g.xs(r_lo);
                g.double_rtop1_alt(r_lo, &k, r_top, &qs_rest, &mut st);
                g.xs(r_lo);
                g.prefix_alt_exit(r_lo, &qs_rest, st);
                g.xs(r_lo);
                g.x(r_top);
            }
            "mac_rtop1_reuse" => {
                g.mac_rtop1(&r, &k, a_reg, c_bit, &qs_rest, true);
            }
            "mac_rtop1_full" | "mac_rtop1_ov" => {
                g.mac_rtop1(&r, &k, a_reg, c_bit, &qs_rest, false);
            }
            _ => unreachable!(),
        }
        g.rev(|g| g.norm(&r, &k, h0));

        let mut s = Simulator::new(width, 65536, &mut stream);
        let mut exp = vec![0u64; width];
        for (i, &(v_in, _)) in batch0.iter().enumerate() {
            let sh = 128 - v_in.bit_len();
            let t = v_in.trailing_zeros();
            let l = sh + t;
            let m = v_in >> t;
            let modulus = m << l; // r_norm
            let kv = if name == "pack_ladder" || name == "mac_rtop1_ov" {
                U::ZERO
            } else if i % 5 == 0 {
                U::ZERO // explicitly test k_old_arith == 0!
            } else {
                word(&mut random) % m
            };
            let av = if name == "mac_rtop1_ov" {
                // a_arith == r_norm (overflow case) + arbitrary a_lo < 2^l
                let a_lo = if l == 0 { U::ZERO } else { word(&mut random) & ((U::ONE << l) - U::ONE) };
                modulus | a_lo
            } else {
                word(&mut random) % modulus
            };
            let b_val = word(&mut random);
            wr(&mut s.qubits, &r, i, v_in);
            wr(&mut s.qubits, &k, i, kv);
            wr(&mut s.qubits, &y, i, b_val);
            wr(&mut s.qubits, a_reg, i, av);
            wr(&mut s.qubits, &pass, i, word(&mut random));
            for q in 0..width { exp[q] = (exp[q] & !(1 << i)) | (s.qubits[q] & (1 << i)); }
            match name {
                "pack1" | "pack_ladder" => {
                    wr(&mut exp, a_reg, i, ((av % m) << l) | (av / m));
                }
                "double_rtop1" => {
                    wr(&mut exp, &k, i, (kv + kv) % m);
                }
                "mac_rtop1_reuse" | "mac_rtop1_full" => {
                    let want = if b_val.bit(128) { (kv + (av >> l)) % m } else { kv };
                    wr(&mut exp, &k, i, want);
                }
                "mac_rtop1_ov" => {
                    // a_arith == r_norm === 0 mod r_norm, k_old == 0 -> k_new == 0!
                    wr(&mut exp, &k, i, U::ZERO);
                }
                _ => unreachable!(),
            }
        }
        apply(&mut s, &g.g);
        let bad = s.qubits.iter().zip(&exp).fold(s.phase, |t, (x, y)| t | (x ^ y));
        if bad != 0 {
            let lane = bad.trailing_zeros() as usize;
            eprintln!("BAD Q624 stage {name} lane={lane} r={:x} k_got={:x} k_exp={:x} a_got={:x} a_exp={:x} h0={}",
                batch0[lane].0, rd(&s.qubits, &k, lane), rd(&exp, &k, lane),
                rd(&s.qubits, a_reg, lane), rd(&exp, a_reg, lane), (s.qubits[h0 as usize] >> lane) & 1);
        }
        assert_eq!(bad, 0, "Q624 stage {name} FAIL bad={bad:x}");
        eprintln!("Q624_STAGE {name:16} PASS 64/64 ops={} ccx={}", g.g.len(), cc(&g.g));
    }

    // 4. residue_pre_624
    {
        let mut g = C { width, g: vec![], clean_spare: None };
        g.residue_pre_624(&r, &y, &k, h0);
        let mut s = Simulator::new(width, 65536, &mut stream);
        let mut exp = vec![0u64; width];
        for (i, &(a, b)) in batch0.iter().enumerate() {
            let yv = a.mul_mod(b, pp);
            let m = a >> a.trailing_zeros();
            let b2 = b.mul_mod(U::ONE << a.trailing_zeros(), pp);
            let k_in = U::from((L::from(m) * L::from(b2)) / L::from(pp));
            let r_norm = a << (128 - a.bit_len());
            let q = yv / r_norm;
            let u = if a == U::ONE { U::ZERO } else { (pp % a).inv_mod(a).unwrap() };
            let z = if m == U::ONE {
                U::ZERO
            } else {
                let t = yv.mul_mod((q + u) % m, m);
                if t == U::ZERO { U::ZERO } else { m - t }
            };
            wr(&mut s.qubits, &r, i, a);
            wr(&mut s.qubits, &y, i, yv);
            wr(&mut s.qubits, &k, i, k_in);
            wr(&mut s.qubits, &pass, i, word(&mut random));
            for q_idx in 0..width { exp[q_idx] = (exp[q_idx] & !(1 << i)) | (s.qubits[q_idx] & (1 << i)); }
            wr(&mut exp, &k, i, z);
        }
        apply(&mut s, &g.g);
        let bad = s.qubits.iter().zip(&exp).fold(s.phase, |t, (x, y)| t | (x ^ y));
        assert_eq!(bad, 0, "Q624 stage residue_pre_624 FAIL bad={bad:x}");
        eprintln!("Q624_STAGE residue_pre_624  PASS 64/64 ops={} ccx={}", g.g.len(), cc(&g.g));
    }

    // 5. signrec_624 + inv_body_624 + inv3_prelude_uncompute_624 (full round-trip!)
    {
        let mut g = C { width, g: vec![], clean_spare: None };
        g.inv_prelude_set_624(&r, &k, h0, &y);
        g.g.push([12, h0 as u16, 64357, N]);
        let body_st = g.g.len();
        g.inv_body_624(&r, &k, h0, &y);
        let body_end = g.g.len();
        // Verify u = p^-1 mod r at body_end AND full inv3_rev restores (k=0, h0=0, phase=0)!
        let mut s = Simulator::new(width, 65536, &mut stream);
        let mut exp_mid = vec![0u64; width];
        let mut exp_end = vec![0u64; width];
        for (i, &(a, _)) in batch0.iter().enumerate() {
            let u = if a == U::ONE { U::ZERO } else { (pp % a).inv_mod(a).unwrap() };
            wr(&mut s.qubits, &r, i, a);
            wr(&mut s.qubits, &y, i, word(&mut random));
            let mut d_val = word(&mut random);
            // Force pass[0] to cover BOTH D=0 and D=1 on every branch!
            d_val.set_bit(0, i % 2 == 1);
            wr(&mut s.qubits, &pass, i, d_val);
            for q_idx in 0..width {
                exp_mid[q_idx] = (exp_mid[q_idx] & !(1 << i)) | (s.qubits[q_idx] & (1 << i));
                exp_end[q_idx] = (exp_end[q_idx] & !(1 << i)) | (s.qubits[q_idx] & (1 << i));
            }
            wr(&mut exp_mid, &k, i, u);
        }
        apply(&mut s, &g.g[..body_end]);
        let bad_mid = s.qubits.iter().zip(&exp_mid).fold(0u64, |t, (x, y)| t | (x ^ y));
        if bad_mid != 0 {
            let lane = bad_mid.trailing_zeros() as usize;
            eprintln!("BAD inv_body_624 lane={lane} r={:x} u_got={:x} u_exp={:x} h0={}",
                batch0[lane].0, rd(&s.qubits, &k, lane), rd(&exp_mid, &k, lane), (s.qubits[h0 as usize] >> lane) & 1);
        }
        assert_eq!(bad_mid, 0, "Q624 stage inv_body_624 FAIL bad={bad_mid:x}");
        // Now run rev(inv_body_624) + inv3_prelude_uncompute_624 (repaying bit 64357!)
        let mut g2 = C { width, g: vec![], clean_spare: None };
        g2.g.extend_from_slice(&g.g[body_st..body_end]);
        g2.g.reverse();
        g2.inv3_prelude_uncompute_624(&r, &k, h0, &y, pass[0], 64357, false);
        apply(&mut s, &g2.g);
        let bad_end = s.qubits.iter().zip(&exp_end).fold(s.phase, |t, (x, y)| t | (x ^ y));
        assert_eq!(bad_end, 0, "Q624 stage inv3_uncompute FAIL bad={bad_end:x} phase={:x}", s.phase);
        eprintln!("Q624_STAGE inv_body+inv3    PASS 64/64 phase=0x{:x} body_ops={} body_ccx={}",
            s.phase, body_end - body_st, cc(&g.g[body_st..body_end].to_vec()));
    }
}

#[test]
fn test_ymask_624_full_cert() {
    let (r, y, k, h0, pass, width) = layout_624();
    let clean = cat1(&k, h0);
    let pp = p();

    let bit0_i2 = 64_100u16;
    let bit0_i10 = 64_600u16;

    let check_surface = |label: &str, bit0: u16, g: &G| -> (usize, usize) {
        let mut max_q = 0u16;
        let mut hmr = 0usize;
        let mut min_bit = u16::MAX;
        let mut max_bit = 0u16;
        for &[op, a, b, c] in g.iter() {
            match op {
                6 => max_q = max_q.max(a),
                8 => {
                    assert_ne!(a, b);
                    max_q = max_q.max(a).max(b);
                }
                13 => {
                    assert!(a != b && b != c && a != c);
                    max_q = max_q.max(a).max(b).max(c);
                }
                12 => {
                    hmr += 1;
                    max_q = max_q.max(a);
                    min_bit = min_bit.min(b);
                    max_bit = max_bit.max(b);
                }
                7 => {
                    max_q = max_q.max(a);
                    min_bit = min_bit.min(b);
                    max_bit = max_bit.max(b);
                }
                _ => panic!("{label}: unexpected op {op}"),
            }
        }
        assert!(max_q <= 623, "{label}: max_q={max_q} > 623!");
        assert_eq!(hmr, 259, "{label}: hmr={hmr} != 259 (0 extra Hmr vs Q=625)!");
        assert_eq!(min_bit, bit0, "{label}: min_bit={min_bit} != {bit0}");
        assert_eq!(max_bit, bit0 + 258, "{label}: max_bit={max_bit} != {}", bit0 + 258);
        assert!(max_bit < 65_032 && (max_bit < 14_400 || min_bit >= 20_900) && (max_bit < 62_550 || min_bit >= 64_000));
        let ccx_cnt = cc(g);
        eprintln!(
            "Q624_SURFACE {label}: max_q={max_q} (Q=624) | raw_ops={} | raw_ccx={ccx_cnt} | hmr={hmr} | bits={min_bit}..={max_bit}",
            g.len()
        );
        (g.len(), ccx_cnt)
    };

    // 256/256 (4 x 64-lane batches: batch 0-2 on I2_624 bit0=64_100, batch 3 on I10_624 bit0=64_600)
    // Emit one circuit at a time to keep peak RSS well under 2.5 GiB!
    let mut stream = rng("ymask624-full-sim", 128);
    let mut random = rng("ymask624-full-in", 128);
    let mut total_pass = 0usize;

    let (i2_ops, i2_ccx) = {
        let g_i2 = emit_impl_624(&r, &y, &clean, &pass, bit0_i2);
        let stats = check_surface("I2_624", bit0_i2, &g_i2);
        for batch_idx in 0..3usize {
            let batch = build_q624_batch(batch_idx, &mut random);
            let mut s = Simulator::new(width, 65_536, &mut stream);
            let mut exp = vec![0u64; width];
            for (i, &(a, b)) in batch.iter().enumerate() {
                let d_val = word(&mut random);
                wr(&mut s.qubits, &r, i, a);
                wr(&mut s.qubits, &y, i, b);
                wr(&mut s.qubits, &pass, i, d_val);
                for q in 0..width {
                    exp[q] = (exp[q] & !(1u64 << i)) | (s.qubits[q] & (1u64 << i));
                }
                wr(&mut exp, &y, i, b.mul_mod(a, pp));
            }
            if batch_idx == 0 {
                // Exact step-by-step debt balance verification across all 259 classical bits!
                let mut start = 0usize;
                let mut debt = vec![0u64; 65_536];
                let mut measured_cnt = 0usize;
                for (idx, &[op, a, bit, _c]) in g_i2.iter().enumerate() {
                    if matches!(op, 7 | 12) {
                        if start < idx {
                            apply(&mut s, &g_i2[start..idx]);
                        }
                        if op == 12 {
                            assert_eq!(debt[bit as usize], 0, "duplicate Hmr before repayment on bit {bit}");
                            assert!(bit >= bit0_i2 && bit < bit0_i2 + 259);
                            debt[bit as usize] = s.qubits[a as usize];
                            measured_cnt += 1;
                        } else {
                            debt[bit as usize] ^= s.qubits[a as usize];
                        }
                        apply(&mut s, &g_i2[idx..=idx]);
                        start = idx + 1;
                    }
                }
                if start < g_i2.len() {
                    apply(&mut s, &g_i2[start..]);
                }
                assert_eq!(measured_cnt, 259);
                assert!(debt.iter().all(|&x| x == 0), "unpaid classical phase debt in batch 0!");
            } else {
                apply(&mut s, &g_i2);
            }
            let dif = |set: &S| set.iter().fold(0u64, |acc, &q| acc | (exp[q as usize] ^ s.qubits[q as usize]));
            let (v_err, c_err, p_err) = (dif(&cat(&r, &y)), dif(&clean), dif(&pass));
            assert_eq!(
                v_err | c_err | p_err | s.phase, 0,
                "I2_624 SIM FAIL batch={batch_idx}: val={v_err:x} clean={c_err:x} pass={p_err:x} phase={:x}", s.phase
            );
            total_pass += 64;
            eprintln!("Q624_RAW_BATCH {batch_idx} (bit0={bit0_i2}): PASS 64/64 | phase=0x0 | anc=0 | pass=0");
        }
        stats
    };

    {
        let g_i10 = emit_impl_624(&r, &y, &clean, &pass, bit0_i10);
        check_surface("I10_624", bit0_i10, &g_i10);
        let batch = build_q624_batch(3, &mut random);
        let mut s = Simulator::new(width, 65_536, &mut stream);
        let mut exp = vec![0u64; width];
        for (i, &(a, b)) in batch.iter().enumerate() {
            let d_val = word(&mut random);
            wr(&mut s.qubits, &r, i, a);
            wr(&mut s.qubits, &y, i, b);
            wr(&mut s.qubits, &pass, i, d_val);
            for q in 0..width {
                exp[q] = (exp[q] & !(1u64 << i)) | (s.qubits[q] & (1u64 << i));
            }
            wr(&mut exp, &y, i, b.mul_mod(a, pp));
        }
        apply(&mut s, &g_i10);
        let dif = |set: &S| set.iter().fold(0u64, |acc, &q| acc | (exp[q as usize] ^ s.qubits[q as usize]));
        let (v_err, c_err, p_err) = (dif(&cat(&r, &y)), dif(&clean), dif(&pass));
        assert_eq!(
            v_err | c_err | p_err | s.phase, 0,
            "I10_624 SIM FAIL batch=3: val={v_err:x} clean={c_err:x} pass={p_err:x} phase={:x}", s.phase
        );
        total_pass += 64;
        eprintln!("Q624_RAW_BATCH 3 (bit0={bit0_i10}): PASS 64/64 | phase=0x0 | anc=0 | pass=0");
    }
    assert_eq!(total_pass, 256);

    // 3 Deliberate Positive-Control Mutants (one at a time for low RSS): ALL 3 MUST trigger nonzero phase!
    let mut mut_caught = 0usize;
    for mid in 0..3usize {
        let (mlabel, gm) = match mid {
            0 => ("sg1_mutant", emit_impl_624_sg1_mutant(&r, &y, &clean, &pass, bit0_i2)),
            1 => ("sg2_mutant", emit_impl_624_sg2_mutant(&r, &y, &clean, &pass, bit0_i2)),
            _ => ("bit2_mutant", emit_impl_624_bit2_mutant(&r, &y, &clean, &pass, bit0_i2)),
        };
        let mut sm_xof = rng(&format!("ymask624-{mlabel}-sim"), 128);
        let mut sm = Simulator::new(width, 65_536, &mut sm_xof);
        let mut rm = rng("ymask624-full-in", 128);
        let batch0 = build_q624_batch(0, &mut rm);
        for (i, &(a, b)) in batch0.iter().enumerate() {
            wr(&mut sm.qubits, &r, i, a);
            wr(&mut sm.qubits, &y, i, b);
            wr(&mut sm.qubits, &pass, i, word(&mut rm));
        }
        apply(&mut sm, &gm);
        assert_ne!(sm.phase, 0, "Q624 {mlabel} FAILED to trigger nonzero phase!");
        mut_caught += 1;
        eprintln!("Q624_MUTANT {mlabel}: CAUGHT (phase={:#x})", sm.phase);
    }

    eprintln!(
        "I2_624_RAW_CERT: PASS 64/64 + 256/256 | max_q<=623 | raw_ops={i2_ops} | raw_ccx={i2_ccx} | hmr=259 | mutants_caught={mut_caught}/3"
    );
}

#[test]
fn test_ymask_624_post624_cert() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(test_ymask_624_post624_cert_inner)
        .expect("spawn 64MiB thread")
        .join()
        .expect("test_ymask_624_post624_cert_inner panicked");
}

fn test_ymask_624_post624_cert_inner() {
    use crate::circuit::{Op, OperationType, NO_QUBIT};
    use crate::point_add::cuts_628_wire::AlgebraSink;
    use crate::point_add::post_pass::{set_pp_ops_clean, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
    use crate::point_add::row_a_post::{almond_post::OpFoldSink, RowAChainSink};
    use crate::sim::SimExecState;

    set_pp_ops_clean(true);
    let (r, y, k, h0, pass, width) = layout_624();
    let clean = cat1(&k, h0);
    let pp = p();
    let bit0 = 64_100u16;

    let raw_rows = emit_impl_624(&r, &y, &clean, &pass, bit0);
    let raw_ops_cnt = raw_rows.len();
    let raw_ccx_cnt = cc(&raw_rows);

    // Prepare 4 live 64-lane Simulators (= 256/256 shots) + 1 mutant Simulator (drops 1 gate mid-stream)!
    let mut random = rng("ymask624-post624-in", 128);
    let mut xof0 = rng("ymask624-post624-sim-0", 128);
    let mut xof1 = rng("ymask624-post624-sim-1", 128);
    let mut xof2 = rng("ymask624-post624-sim-2", 128);
    let mut xof3 = rng("ymask624-post624-sim-3", 128);
    let mut sm_xof = rng("ymask624-post624-mut-sim", 128);
    let mut sims = [
        Simulator::new(width, 65_535, &mut xof0),
        Simulator::new(width, 65_535, &mut xof1),
        Simulator::new(width, 65_535, &mut xof2),
        Simulator::new(width, 65_535, &mut xof3),
    ];
    let mut states = [
        SimExecState::new(),
        SimExecState::new(),
        SimExecState::new(),
        SimExecState::new(),
    ];
    let mut exps: Vec<Vec<u64>> = Vec::with_capacity(4);
    let mut sim_mut = Simulator::new(width, 65_535, &mut sm_xof);
    let mut state_mut = SimExecState::new();
    let mut exp_mut = vec![0u64; width];
    for b_idx in 0..4usize {
        let batch = build_q624_batch(b_idx, &mut random);
        let s = &mut sims[b_idx];
        let mut exp = vec![0u64; width];
        for (i, &(a, b)) in batch.iter().enumerate() {
            let d_val = word(&mut random);
            wr(&mut s.qubits, &r, i, a);
            wr(&mut s.qubits, &y, i, b);
            wr(&mut s.qubits, &pass, i, d_val);
            for q in 0..width {
                exp[q] = (exp[q] & !(1u64 << i)) | (s.qubits[q] & (1u64 << i));
            }
            wr(&mut exp, &y, i, b.mul_mod(a, pp));
        }
        if b_idx == 0 {
            sim_mut.qubits.copy_from_slice(&s.qubits);
            exp_mut.copy_from_slice(&exp);
        }
        exps.push(exp);
    }

    // Exact 512-input prefix for AlgebraSink: all 495 live inputs (r=0..128, y=256..512, pass=512..623)
    // plus 17 conservative padding qubits (clean[0..17]=128..145) = 512 exact!
    let mut prefix: Vec<Row> = Vec::with_capacity(512);
    let mut decl: Vec<u16> = Vec::with_capacity(512);
    decl.extend((0..128u16).chain(256..512u16).chain(512..623u16).chain(128..145u16));
    assert_eq!(decl.len(), 512);
    for (idx, &q) in decl.iter().enumerate() {
        prefix.push([2, (idx / 256) as u16, q, N]);
    }

    let mut post_ops_total = 0usize;
    let mut post_ccx = 0usize;
    let mut post_hmr_total = 0usize;
    let mut post_hmr_nonscratch = 0usize;
    let mut post_max_q = 0u16;
    let mut op_buf: Vec<Op> = Vec::with_capacity(65_536);
    let mut mut_dropped = false;
    let mut_drop_at = 50_000_000usize;

    {
        let mut fold = OpFoldSink::new(|op: &Op| {
            // Skip synthetic prefix/scope annotations from body op counts & simulation
            if matches!(
                op.kind,
                OperationType::Register | OperationType::AppendToRegister | OperationType::PushCondition | OperationType::PopCondition
            ) {
                return;
            }
            post_ops_total += 1;
            if matches!(op.kind, OperationType::CCX | OperationType::CCZ) {
                post_ccx += 1;
            }
            if op.kind == OperationType::Hmr {
                post_hmr_total += 1;
                if (op.c_target.0 as u16) < 65_500 {
                    post_hmr_nonscratch += 1;
                }
            }
            if matches!(
                op.kind,
                OperationType::X | OperationType::Z | OperationType::CX | OperationType::CZ
                    | OperationType::Hmr | OperationType::CCX | OperationType::CCZ | OperationType::Swap | OperationType::R
            ) {
                for &q in &[op.q_target, op.q_control1, op.q_control2] {
                    if q != NO_QUBIT && (q.0 as u16) > post_max_q {
                        post_max_q = q.0 as u16;
                    }
                }
            }
            if !mut_dropped && post_ops_total >= mut_drop_at && op.kind == OperationType::CCX {
                if !op_buf.is_empty() {
                    for b_idx in 0..4 {
                        sims[b_idx].apply_chunk(&mut states[b_idx], op_buf.iter());
                    }
                    sim_mut.apply_chunk(&mut state_mut, op_buf.iter());
                    op_buf.clear();
                }
                for b_idx in 0..4 {
                    sims[b_idx].apply_chunk(&mut states[b_idx], std::iter::once(op));
                }
                mut_dropped = true;
                return;
            }
            op_buf.push(*op);
            if op_buf.len() >= 65_536 {
                for b_idx in 0..4 {
                    sims[b_idx].apply_chunk(&mut states[b_idx], op_buf.iter());
                }
                sim_mut.apply_chunk(&mut state_mut, op_buf.iter());
                op_buf.clear();
            }
        });
        let mut tail = TailSchnSwpSink::new_default(|rows: &[Row]| {
            fold.push_rows(rows);
        });
        let mut rowa = RowAChainSink::new(624, |rows: &[Row]| {
            tail.push_slice(rows);
        });
        let mut alg = AlgebraSink::new(624, |rows: &[Row]| {
            rowa.push_slice(rows);
        });
        let mut sp_cfg = StreamPostConfig::default();
        sp_cfg.max_width = 624;
        sp_cfg.log = false;
        let mut pp_pass = StreamPostPass::new(sp_cfg, |rows: &[Row]| {
            alg.push_slice(rows);
        });
        pp_pass.push_slice(&prefix);
        pp_pass.push_row([15, 768, N, N]);
        pp_pass.enter_body_scope();
        pp_pass.push_slice(&raw_rows);
        pp_pass.enter_finish_scope();
        pp_pass.push_row([16, 768, N, N]);
        pp_pass.finish();
        alg.finish();
        rowa.finish();
        tail.finish();
        fold.finish();
    }
    if !op_buf.is_empty() {
        for b_idx in 0..4 {
            sims[b_idx].apply_chunk(&mut states[b_idx], op_buf.iter());
        }
        sim_mut.apply_chunk(&mut state_mut, op_buf.iter());
        op_buf.clear();
    }

    assert!(post_max_q <= 623, "I2_624 POST624 max_q={} > 623!", post_max_q);
    assert_eq!(post_hmr_nonscratch, 259, "I2_624 POST624 non-scratch Hmr={} != 259!", post_hmr_nonscratch);
    assert!(mut_dropped, "POST624 mutant drop point was never reached!");

    for b_idx in 0..4 {
        let s = &sims[b_idx];
        let exp = &exps[b_idx];
        let dif = |set: &S| set.iter().fold(0u64, |acc, &q| acc | (exp[q as usize] ^ s.qubits[q as usize]));
        let (v_err, c_err, p_err) = (dif(&cat(&r, &y)), dif(&clean), dif(&pass));
        assert_eq!(
            v_err | c_err | p_err | s.phase, 0,
            "I2_624 POST624 FAIL batch={b_idx}: val={v_err:x} clean={c_err:x} pass={p_err:x} phase={:x}", s.phase
        );
    }
    let mut_bad = sim_mut.qubits.iter().zip(&exp_mut).fold(sim_mut.phase, |t, (x, y)| t | (x ^ y));
    assert_ne!(mut_bad, 0, "I2_624 POST624 dropped-CCX mutant was NOT caught!");

    eprintln!(
        "I2_624_POST624_CERT: PASS 64/64 + 256/256 | max_q={post_max_q} (Q=624) | raw_ops={raw_ops_cnt} raw_ccx={raw_ccx_cnt} | POST624_ops={post_ops_total} POST624_ccx={post_ccx} | hmr_nonscratch={post_hmr_nonscratch} (hmr_total={post_hmr_total}) | phase=0x0 | post_mutant_caught=1/1 (diff={mut_bad:#x})"
    );
    set_pp_ops_clean(false);
}
