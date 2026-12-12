//! Embedded Lumbda Scheme synthesis for a fixed uniform-cap schedule.
mod builtins;
mod compiler;
mod reader;
mod value;
mod vm;

use std::rc::Rc;
use std::time::Instant;

use crate::circuit::Op;
use builtins::vec_to_list;
use value::Value;
use vm::Vm;

const TAIL_NONCE: u64 = 1174258578;
const DEFAULT_BASE_ARGS: &str = "--lf-q-cap 1358 --ksq-q-cap 1358 --fold-window 58 --chunk-compare 21 --lf-chunk-floor 18 --flag-compare 18 --lf-flag-floor 18 --ksq-fold-guard 20 --ksq-slide-g 22 --ksq-sqc-t 22 --ksq-erase-compare 22 --coord-fold-guard 22 --coord-erase-compare 22 --lf-tick-pads 15-26:-1,38:1,48:-1,57-59:-1,76-78:1,88-90:-1,102-104:1,112:1 --lf-chunk-deltas 119:-2,120:-3,121-125:-3 --lf-flag-deltas 119-125:-3 --t122-first-raw 120";

struct EngRowTable {
    pay: [[u64; 125]; 2],
    rail: [[u64; 125]; 2],
    fold_delta: [[i64; 125]; 2],
}
fn eng_table() -> &'static EngRowTable {
    static TBL: std::sync::OnceLock<EngRowTable> = std::sync::OnceLock::new();
    TBL.get_or_init(|| {
        let mut t = EngRowTable {
            pay: [[0; 125]; 2],
            rail: [[0; 125]; 2],
            fold_delta: [[0; 125]; 2],
        };
        let rows = include_str!("dec3/row-caps.tsv");
        for line in rows.lines().skip(1) {
            let f: Vec<_> = line.split_whitespace().collect();
            if f.len() < 3 { continue; }
            let side = match f[0] { "divide" => 0, "multiply" => 1, _ => panic!("bad side") };
            let i = f[1].parse::<usize>().unwrap();
            let cap = f[2].parse::<u64>().unwrap();
            let rcap = if f.len() >= 4 { f[3].parse::<u64>().unwrap() } else { cap };
            let fd = if f.len() >= 5 { f[4].parse::<i64>().unwrap() } else { 0 };
            assert!((1200..=1600).contains(&cap) && (1200..=1600).contains(&rcap));
            t.pay[side][i] = cap;
            t.rail[side][i] = rcap;
            t.fold_delta[side][i] = fd;
        }
        assert!(t.pay.iter().flatten().all(|&cap| cap > 0));
        t
    })
}
fn engineer_cap(side: &str, t: usize) -> u64 {
    let tbl = eng_table();
    if t >= 125 || (side != "div" && side != "mul") { return tbl.pay[0][0]; }
    tbl.pay[(side == "mul") as usize][t]
}
pub fn build() -> Vec<Op> {
    let t0 = Instant::now();
    let mut vm = Vm::new();

    // Load champion-nov2026.lsp (and its transitive embedded deps) in library mode.
    vm.define_global("*nov2026-library-only*", Value::Bool(true));
    vm.load_embedded("champion-nov2026.lsp")
        .expect("failed to load champion-nov2026.lsp");

    let tbl = eng_table();
    for (si, (pv, rv, fv)) in [
        ("*eng-div-caps*", "*eng-div-rail-caps*", "*eng-div-fold-deltas*"),
        ("*eng-mul-caps*", "*eng-mul-rail-caps*", "*eng-mul-fold-deltas*"),
    ].into_iter().enumerate() {
        let pc = (0..125).map(|t| Value::Int(tbl.pay[si][t] as i64)).collect();
        let rc = (0..125).map(|t| Value::Int(tbl.rail[si][t] as i64)).collect();
        let fc = (0..125).map(|t| Value::Int(tbl.fold_delta[si][t])).collect();
        vm.define_global(pv, Value::Vec(Rc::new(std::cell::RefCell::new(pc))));
        vm.define_global(rv, Value::Vec(Rc::new(std::cell::RefCell::new(rc))));
        vm.define_global(fv, Value::Vec(Rc::new(std::cell::RefCell::new(fc))));
    }
    vm.define_global("*engineer-mode*", Value::Int(0));
    vm.install_fast_stream_sink();

    let mut arg_strings: Vec<String> = DEFAULT_BASE_ARGS
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    arg_strings.push("--tail-nonce".to_string());
    arg_strings.push(TAIL_NONCE.to_string());

    let argv_vals: Vec<Value> = arg_strings
        .iter()
        .map(|s| Value::Str(Rc::new(s.clone())))
        .collect();
    vm.define_global("*argv*", vec_to_list(&argv_vals));

    let driver = r#"
        (let* ((parsed (nov2026-parse-argv *argv*))
               (mode   (car (cdr (cdr parsed))))
               (rep    (emit-nov2026-point-add-stream! 256 secp256k1-p "ops.mem" #f mode)))
          (nov2026-print-summary rep)
          rep)
    "#;
    let t_run = Instant::now();
    vm.eval_str(driver, "<driver>")
        .expect("champion-nov2026.lsp execution failed");
    eprintln!(
        "[lumbda-vm] emitted {} ops in {:.3}s (total {:.3}s)",
        vm.ops.len(),
        t_run.elapsed().as_secs_f64(),
        t0.elapsed().as_secs_f64()
    );

    // This schedule uses the raw emitted stream without packing or post-processing.
    vm.ops
}
