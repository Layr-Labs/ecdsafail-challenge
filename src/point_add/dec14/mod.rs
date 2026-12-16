//! Dec-14 Lumbda low-qubit Karatsuba squarer (`SQC_STRK P_tri` with `8x-REDC_inv(32)`)
//! and Dec-14 `post_opt` + fossil cleanup pipeline, packaged as a self-contained submodule.
#![allow(dead_code, unused_imports, unused_variables)]

mod affine_simplify;
mod builtins;
mod classical_factors_xor;
mod classical_wide;
mod compiler;
mod cond_pass;
mod gate_fold;
mod hold_pass;
mod interned_witness;
mod named_controls;
mod post_opt;
mod quadratic_simplify;
mod reader;
mod truth_simplify;
mod value;
mod vm;
mod wave2b;

pub(super) fn probe(name: &str) -> bool {
    matches!(
        name,
        "deep" | "retry" | "basis" | "budget" | "pure_affine" | "cond"
    )
}

pub(super) mod dec3_pack {
    #[derive(Clone, Copy, Debug)]
    pub struct ExtraVfree { pub lo: u32, pub hi: u32, pub q: u32 }
    #[derive(Clone, Copy, Debug)]
    pub struct ExtraRpad { pub lo: u32, pub hi: u32, pub dq: u32, pub aq: u32, pub viol: u32 }
    pub const RPAD_MAX_VIOL: u32 = 0;
    pub fn rpad_viol_for_tick(_tick: u16) -> Option<(u16, u16, [u32; 4], [u32; 4])> { None }
}

use crate::circuit::{Op, OperationType};
use vm::Vm;

/// Constant `K_CONST = (C - 1 + KSQ_OFFSET) mod p` for `karatsuba-sub-square-strk-ptri!`
/// using `8x-REDC_inv(32)` (active whenever `cap < 1075`):
/// - `cap >= 817`: 3-chain `do-raw!` mode
/// - `cap < 817`: 2-chain + 1-fold low-Q `do-raw!` mode (fits down to `<= 791 Q`!)
pub const KSQ_8X32_K_CONST_LIMBS: [u64; 4] = [
    0x7fffc6c57ff8b997,
    0x8000099380001308,
    0x000018da7ffffe1e,
    0xfffff86b7ffffe26,
];

pub const KSQ_8X32_LOWQ_K_CONST_LIMBS: [u64; 4] = [
    0x7fffc6c37ff8b1f5,
    0xfffffa4e80000f37,
    0x00001ca800000002,
    0x7ffff86b7ffffe25,
];

pub const KSQ_8X32_ULTRALOWQ_K_CONST_LIMBS: [u64; 4] = [
    0x7fffe361fff8b5c6,
    0x000001f300001127,
    0x8000150400000003,
    0x000000017ffffe21,
];

pub fn ksq_k_const_limbs(cap: usize) -> [u64; 4] {
    if cap >= 817 {
        KSQ_8X32_K_CONST_LIMBS
    } else if cap >= 792 {
        KSQ_8X32_LOWQ_K_CONST_LIMBS
    } else {
        KSQ_8X32_ULTRALOWQ_K_CONST_LIMBS
    }
}

/// Emit a closed `out <- (out - y^2 - KSQ_OFFSET) mod p` subcircuit on qubits
/// `0..256` (`out`), `256..512` (`y`), and clean ancillas `512..nq` (`nq <= cap`).
pub fn emit_ksq_ops(cap: usize, guard: usize) -> Vec<Op> {
    assert!(cap < 1075, "emit_ksq_ops assumes 8x-REDC_inv(32) mode (cap < 1075)");
    let mut vm = Vm::new();
    vm.load_embedded("gates.lsp").expect("load gates.lsp");
    vm.load_embedded("secp256k1.lsp").expect("load secp256k1.lsp");
    vm.load_embedded("emit-stream.lsp").expect("load emit-stream.lsp");
    vm.load_embedded("karatsuba-square.lsp").expect("load karatsuba-square.lsp");
    vm.install_fast_stream_sink();
    let chunk: usize = std::env::var("WL_KSQ_CHUNK").ok().and_then(|v| v.parse().ok()).unwrap_or(128);
    let driver = format!(
        r#"
        (begin
          (set! *ksq-q-cap* {cap})
          (set! *ksq-g1m-ripple-chunk* {chunk})
          (set! *ksq-exact-mod* #f)
          (set! *sq-row0-copy* #t)
          (set! *ksq-strk* #t)
          (set! *ksq-strk-ptri* #t)
          (set! *ksq-strk-fold-guard* {guard})
          (set! *ksq-strk-erase-compare* {guard})
          (set! *ksq-g1m-slide-g* {guard})
          (set! *ksq-sqc-t* {guard})
          (set! *stream-use-pool* #t)
          (set! *stream-wire-pool* #t)
          (set! *allocator-aggressive-fold* #t)
          (set! *stream-count-only* #f)
          (set! *stream-use-c-sink* #t)
          (set! *static-circuit-mode* #t)
          (set! *use-native-c-condition* #t)
          (ksq-reset-bits! 0)
          (let* ((c-stream-id (circuit-stream-open! "ksq.mem" 1))
                 (port-box (list (cons 'c-stream c-stream-id)))
                 (suite (make-stream-sink port-box))
                 (sink (stream-sink-emit suite))
                 (flush (stream-sink-flush suite))
                 (emit-reg (stream-sink-emit-register suite))
                 (c (make-circuit)))
            (declare-register! c 'tx 256)
            (declare-register! c 'ty 256)
            (set-circ-emit-fn! c sink)
            (pre-emit-declared-registers! c emit-reg)
            (karatsuba-sub-square! c 'tx 'ty 256 secp256k1-p)
            (flush)
            (circuit-stream-close! c-stream-id)))
        "#
    );
    vm.eval_str(&driver, "<emit_ksq_ops>").expect("ksq emit failed");
    let mut ops = vm.ops;
    ops.retain(|o| o.kind != OperationType::Register && o.r_target == crate::circuit::NO_REG);
    ops
}

/// Apply the Dec-14 `post_opt` + fossil simplification + `final_cap` cleanup pass.
pub fn apply_dec14_post_opt(mut ops: Vec<Op>) -> Vec<Op> {
    ops = post_opt::apply(ops);
    ops = truth_simplify::simplify_products(ops);
    ops = classical_wide::simplify_products(ops);
    ops = truth_simplify::simplify_post_e1(ops);
    ops = classical_factors_xor::simplify_classical(ops);
    ops = cond_pass::final_cap_cleanup(ops);
    ops = cond_pass::final_conditional_ands(ops);
    ops
}
