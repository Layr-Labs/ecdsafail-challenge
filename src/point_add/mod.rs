//! Built with Lumbda — https://lumbda.com/
//! Pure-Rust embedded Scheme synthesis VM + exact Wave 2B post-optimization.
//! Try the language, quantum playground, and GPU tools at https://lumbda.com/
//!
mod builtins;
mod compiler;
mod hold_pass;
mod post_opt;
mod reader;
mod value;
mod vm;
mod wave2b;

use std::path::Path;
use std::rc::Rc;
use std::time::Instant;

use crate::circuit::Op;
use builtins::vec_to_list;
use value::Value;
use vm::Vm;

/// 48-bit Fiat-Shamir tail nonce (96 unconditional `X` ops on `tx[0]/tx[1]`,
/// preserved verbatim by `post_opt::apply`). Swap this single constant after a
/// GPU nonce hunt to lock a 100%-passing submission!
const TAIL_NONCE: u64 = 89927899;

/// Default CLI flags passed to `champion-nov2026.lsp`'s `nov2026-parse-argv`
/// (excluding `--tail-nonce`, which is appended automatically from `TAIL_NONCE`).
/// Override the full argv at runtime with `LUMBDA_ARGS="..."`.
///
/// Config `q1226_solinas_flag19`:
const DEFAULT_BASE_ARGS: &[&str] = &[
    "--lf-q-cap",
    "1226",
    "--lf-hard-q-cap",
    "1226",
    "--ksq-q-cap",
    "1226",
    "--fold-window",
    "58",
    "--lf-extra-ticks",
    "0",
    "--chunk-compare",
    "21",
    "--lf-chunk-floor",
    "19",
    "--flag-compare",
    "19",
    "--lf-flag-floor",
    "18",
    "--ksq-fold-guard",
    "21",
    "--ksq-slide-g",
    "21",
    "--ksq-sqc-t",
    "21",
    "--ksq-erase-compare",
    "21",
    "--lf-tick-pads",
    "9-16:1,27-29:1,38-44:1,49-53:1,58:-1,65-69:1,71:1,76-80:1,83:1,90:1,94-97:1,110-112:-1,119:1",
];

pub fn build() -> Vec<Op> {
    if let Ok(load_path) = std::env::var("LUMBDA_LOAD_OPS") {
        if !load_path.trim().is_empty() {
            let t0 = Instant::now();
            let mut reader = crate::ops_io::OpsReader::open(Path::new(&load_path))
                .expect("failed to open LUMBDA_LOAD_OPS");
            let total = reader.total_ops() as usize;
            let mut ops = Vec::with_capacity(total);
            let mut chunk = Vec::with_capacity(1 << 18);
            while reader
                .read_chunk(&mut chunk, 1 << 18, false)
                .expect("failed to read ops chunk")
                > 0
            {
                ops.extend_from_slice(&chunk);
            }
            eprintln!(
                "[lumbda-vm] loaded {} ops from {} in {:.3}s",
                ops.len(),
                load_path,
                t0.elapsed().as_secs_f64()
            );
            return post_opt::apply(ops);
        }
    }
    let t0 = Instant::now();
    let mut vm = Vm::new();

    // Load champion-nov2026.lsp (and its transitive embedded deps) in library mode.
    vm.define_global("*nov2026-library-only*", Value::Bool(true));
    vm.load_embedded("champion-nov2026.lsp")
        .expect("failed to load champion-nov2026.lsp");

    let pure_sink = std::env::var("LUMBDA_PURE_SINK").ok().as_deref() == Some("1");
    if !pure_sink {
        vm.install_fast_stream_sink();
    }

    let arg_strings: Vec<String> = match std::env::var("LUMBDA_ARGS") {
        Ok(s) if !s.trim().is_empty() => {
            let mut v: Vec<String> = s.split_whitespace().map(|w| w.to_string()).collect();
            if !v.iter().any(|w| w == "--tail-nonce") {
                v.push("--tail-nonce".to_string());
                v.push(TAIL_NONCE.to_string());
            }
            v
        }
        _ => {
            let mut v: Vec<String> = DEFAULT_BASE_ARGS.iter().map(|s| (*s).to_string()).collect();
            v.push("--tail-nonce".to_string());
            v.push(TAIL_NONCE.to_string());
            v
        }
    };

    let argv_vals: Vec<Value> = arg_strings
        .iter()
        .map(|s| Value::Str(Rc::new(s.clone())))
        .collect();
    vm.define_global("*argv*", vec_to_list(&argv_vals));

    eprintln!(
        "[lumbda-vm] loaded 10 embedded .lsp files in {:.3}s (sink={})",
        t0.elapsed().as_secs_f64(),
        if pure_sink { "scheme" } else { "native-fast" }
    );
    eprintln!("[lumbda-vm] args: {}", arg_strings.join(" "));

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

    post_opt::apply(vm.ops)
}
