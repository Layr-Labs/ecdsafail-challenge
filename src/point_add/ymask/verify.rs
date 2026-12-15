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
