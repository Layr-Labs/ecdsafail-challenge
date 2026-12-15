//! Precision-guarded wide-Q Lehmer macro-block schedule presets for Super-v7 (`0a8142f`).
//!
//! All presets enforce `t12x`'s 2x100k-screened precision guards:
//!   - `INV`: `w >= max(B+23, 2*B+12)` for `B >= 2`, `B >= 8` ending by `t <= 17`, `q0 = 24` on `72 <= t < 108` (`cap >= 730`)
//!   - `PL`: `t = 20` checkpoint preserved, `w >= B+23` (`t < 15 || B >= 6`) and `B+22` elsewhere (`B+21` only late narrow `< 735`)
//!   - `tprev == 0`: `B >= 2` strictly enforced (`B=1` fast path requires `tprev >= 1`)
//!   - `max19`: `lzt_max = 19` (`cap >= 730`), `w0 >= 26` (`cap >= 735`)
//!
//! Select at runtime via `LEHMER_PRESET=q720|q725|q730|q740|q750|q756|q757|q758|q760|q762|q764|q770`
//! (default `"stock"` preserves unchanged `pl_sched_q715` / `inv_sched_q715`).

#![allow(dead_code)]

use super::lehmer_inv::ColSpec;
use super::lehmer_pl::{inv_sched_q715, lehmer_q_cap, pl_sched_q715, set_lehmer_q_cap};

pub const DEFAULT_LEHMER_PRESET: &str = "stock";

pub fn preset_scheds(name: &str) -> (usize, Vec<ColSpec>, Vec<ColSpec>) {
    match name {
        "stock" | "q715" => (lehmer_q_cap(), pl_sched_q715(), inv_sched_q715()),
        "q720" => (720, pl_sched_q720(), inv_sched_q720()),
        "q725" => (725, pl_sched_q725(), inv_sched_q725()),
        "q730" => (730, pl_sched_q730(), inv_sched_q730()),
        "q740" => (740, pl_sched_q740(), inv_sched_q740()),
        "q750" => (750, pl_sched_q750(), inv_sched_q750()),
        "q756" => (756, pl_sched_q756(), inv_sched_q756()),
        "q757" => (757, pl_sched_q757(), inv_sched_q757()),
        "q758" => (758, pl_sched_q758(), inv_sched_q758()),
        "q760" => (760, pl_sched_q760(), inv_sched_q760()),
        "q762" => (762, pl_sched_q762(), inv_sched_q762()),
        "q764" => (764, pl_sched_q764(), inv_sched_q764()),
        "q770" => (770, pl_sched_q770(), inv_sched_q770()),
        other => panic!("Unknown LEHMER_PRESET '{other}' (expected stock|q720|q725|q730|q740|q750|q756|q757|q758|q760|q762|q764|q770)"),
    }
}

pub fn active_preset_scheds() -> (String, usize, Vec<ColSpec>, Vec<ColSpec>) {
    let name = std::env::var("LEHMER_PRESET").unwrap_or_else(|_| DEFAULT_LEHMER_PRESET.to_string());
    let name = name.trim().to_string();
    let (cap, pl, inv) = preset_scheds(&name);
    if name != "stock" && name != "q715" {
        set_lehmer_q_cap(cap);
    }
    (name, cap, pl, inv)
}

// Preset Q=720: DP total_pre=32467773 (pkPL=720, pkIN=720, cPL=56, cIN=40)
pub fn pl_sched_q720() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 3, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 3, ti: 6, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 6, ti: 10, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 34, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 34, ti: 37, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 37, ti: 40, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 40, ti: 44, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 44, ti: 48, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 48, ti: 52, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 52, ti: 55, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 55, ti: 58, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 58, ti: 61, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 61, ti: 64, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 64, ti: 67, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 67, ti: 70, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 70, ti: 73, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 73, ti: 76, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 76, ti: 79, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 79, ti: 82, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 82, ti: 85, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 85, ti: 88, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 88, ti: 91, b_step: 3, w: 24, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 91, ti: 93, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 95, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 95, ti: 97, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 97, ti: 99, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 99, ti: 101, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 101, ti: 103, b_step: 2, w: 23, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 103, ti: 105, b_step: 2, w: 23, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 105, ti: 106, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 106, ti: 107, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 108, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 109, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 109, ti: 110, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 110, ti: 111, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 111, ti: 112, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 112, ti: 113, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 114, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 115, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 115, ti: 116, b_step: 1, w: 16, q0_bits: 22, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 117, b_step: 1, w: 16, q0_bits: 21, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 117, ti: 118, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 119, b_step: 1, w: 16, q0_bits: 21, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 120, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 121, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 121, ti: 122, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 123, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 124, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 125, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 126, b_step: 1, w: 16, q0_bits: 18, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 127, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 18, m_lim: 1, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q720() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 4, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 4, ti: 9, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 9, ti: 14, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 14, ti: 19, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 19, ti: 24, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 24, ti: 29, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 29, ti: 34, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 34, ti: 39, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 39, ti: 44, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 44, ti: 51, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 51, ti: 56, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 56, ti: 62, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 62, ti: 67, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 67, ti: 73, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 73, ti: 78, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 78, ti: 83, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 83, ti: 88, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 88, ti: 93, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 97, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 97, ti: 101, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 101, ti: 104, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 104, ti: 107, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 109, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 109, ti: 111, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 111, ti: 113, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 114, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 115, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 115, ti: 116, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 117, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 117, ti: 118, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 119, b_step: 1, w: 16, q0_bits: 22, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 120, b_step: 1, w: 16, q0_bits: 21, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 121, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 121, ti: 122, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 123, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 124, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 125, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 126, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 127, b_step: 1, w: 16, q0_bits: 20, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 19, m_lim: 1, emax: 22, tail: 31 },
    ]
}

// Preset Q=725: DP total_pre=29649988 (pkPL=725, pkIN=725, cPL=52, cIN=36)
pub fn pl_sched_q725() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 3, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 3, ti: 6, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 6, ti: 10, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 35, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 35, ti: 39, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 39, ti: 42, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 42, ti: 45, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 45, ti: 49, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 49, ti: 53, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 53, ti: 57, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 57, ti: 60, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 60, ti: 63, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 63, ti: 66, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 66, ti: 69, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 69, ti: 72, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 72, ti: 75, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 75, ti: 78, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 78, ti: 81, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 81, ti: 84, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 87, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 87, ti: 90, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 90, ti: 93, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 96, b_step: 3, w: 24, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 96, ti: 98, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 100, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 100, ti: 102, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 102, ti: 104, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 104, ti: 106, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 106, ti: 108, b_step: 2, w: 23, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 110, b_step: 2, w: 23, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 110, ti: 111, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 111, ti: 112, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 112, ti: 113, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 114, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 115, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 115, ti: 116, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 117, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 117, ti: 118, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 119, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 120, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 121, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 121, ti: 122, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 123, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 124, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 125, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 126, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 127, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q725() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 4, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 4, ti: 9, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 9, ti: 14, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 14, ti: 19, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 19, ti: 24, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 24, ti: 29, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 29, ti: 34, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 34, ti: 39, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 39, ti: 44, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 44, ti: 49, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 49, ti: 56, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 56, ti: 61, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 61, ti: 66, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 66, ti: 72, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 72, ti: 78, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 78, ti: 83, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 83, ti: 88, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 88, ti: 93, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 98, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 102, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 102, ti: 106, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 106, ti: 109, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 109, ti: 112, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 112, ti: 114, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 116, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 118, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 119, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 120, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 121, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 121, ti: 122, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 123, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 124, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 125, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 126, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 127, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
    ]
}

// Preset Q=730: DP total_pre=26782336 (pkPL=730, pkIN=730, cPL=48, cIN=32)
pub fn pl_sched_q730() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 3, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 3, ti: 7, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 7, ti: 11, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 11, ti: 15, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 23, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 23, ti: 27, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 27, ti: 32, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 32, ti: 37, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 37, ti: 42, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 42, ti: 46, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 46, ti: 50, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 50, ti: 54, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 54, ti: 58, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 58, ti: 62, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 62, ti: 65, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 65, ti: 68, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 68, ti: 71, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 71, ti: 74, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 74, ti: 77, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 77, ti: 80, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 80, ti: 83, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 83, ti: 86, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 86, ti: 89, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 89, ti: 92, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 92, ti: 95, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 95, ti: 98, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 101, b_step: 3, w: 24, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 101, ti: 103, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 103, ti: 105, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 105, ti: 107, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 109, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 109, ti: 111, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 111, ti: 113, b_step: 2, w: 23, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 115, b_step: 2, w: 23, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 115, ti: 116, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 117, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 117, ti: 118, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 119, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 120, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 121, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 121, ti: 122, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 123, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 124, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 125, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 126, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 127, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q730() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 4, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 4, ti: 9, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 9, ti: 14, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 14, ti: 19, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 19, ti: 24, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 24, ti: 29, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 29, ti: 34, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 34, ti: 39, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 39, ti: 44, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 44, ti: 49, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 49, ti: 54, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 54, ti: 61, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 61, ti: 66, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 66, ti: 71, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 71, ti: 77, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 77, ti: 83, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 83, ti: 88, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 88, ti: 93, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 98, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 103, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 103, ti: 107, b_step: 4, w: 27, q0_bits: 24, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 111, b_step: 4, w: 27, q0_bits: 24, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 111, ti: 114, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 117, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 117, ti: 119, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 121, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 121, ti: 123, b_step: 2, w: 25, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 124, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 125, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 126, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 127, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
    ]
}

// Preset Q=740: DP total_pre=23318863 (pkPL=740, pkIN=740, cPL=42, cIN=26)
pub fn pl_sched_q740() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 3, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 3, ti: 7, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 7, ti: 11, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 11, ti: 16, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 16, ti: 20, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 35, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 35, ti: 40, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 40, ti: 45, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 45, ti: 50, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 50, ti: 54, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 54, ti: 58, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 58, ti: 62, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 62, ti: 65, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 65, ti: 68, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 68, ti: 72, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 72, ti: 75, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 75, ti: 78, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 78, ti: 81, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 81, ti: 84, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 87, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 87, ti: 90, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 90, ti: 93, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 96, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 96, ti: 99, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 99, ti: 102, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 102, ti: 105, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 105, ti: 108, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 110, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 110, ti: 112, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 112, ti: 114, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 116, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 118, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 120, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 122, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 123, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 124, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 125, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 126, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 127, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
        ColSpec { tprev: 127, ti: 128, b_step: 1, w: 16, q0_bits: 23, m_lim: 1, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q740() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 35, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 35, ti: 40, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 40, ti: 47, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 47, ti: 52, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 52, ti: 57, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 57, ti: 62, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 62, ti: 67, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 67, ti: 74, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 74, ti: 79, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 79, ti: 84, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 89, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 89, ti: 94, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 94, ti: 99, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 99, ti: 104, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 104, ti: 109, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 109, ti: 114, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 118, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 122, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 125, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 128, b_step: 3, w: 26, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
    ]
}

// Preset Q=750: DP total_pre=20681521 (pkPL=750, pkIN=750, cPL=35, cIN=25)
pub fn pl_sched_q750() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 24, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 24, ti: 29, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 29, ti: 34, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 34, ti: 39, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 39, ti: 44, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 44, ti: 49, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 49, ti: 54, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 54, ti: 59, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 59, ti: 63, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 63, ti: 67, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 67, ti: 70, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 70, ti: 74, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 74, ti: 78, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 78, ti: 82, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 82, ti: 85, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 85, ti: 88, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 88, ti: 91, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 91, ti: 94, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 94, ti: 97, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 97, ti: 100, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 100, ti: 103, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 103, ti: 106, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 106, ti: 109, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 109, ti: 112, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 112, ti: 115, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 115, ti: 118, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 120, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 122, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 124, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 126, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 128, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q750() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 21, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 21, ti: 26, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 26, ti: 31, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 31, ti: 37, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 37, ti: 42, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 42, ti: 47, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 47, ti: 52, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 52, ti: 57, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 57, ti: 62, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 62, ti: 67, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 67, ti: 72, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 72, ti: 77, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 77, ti: 84, b_step: 7, w: 30, q0_bits: 24, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 89, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 89, ti: 94, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 94, ti: 99, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 99, ti: 104, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 104, ti: 109, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 109, ti: 114, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 119, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 124, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 128, b_step: 4, w: 27, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
    ]
}

// Preset Q=756: DP total_pre=19724935 (pkPL=756, pkIN=756, cPL=33, cIN=23)
pub fn pl_sched_q756() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 35, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 35, ti: 40, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 40, ti: 45, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 45, ti: 50, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 50, ti: 55, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 55, ti: 60, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 60, ti: 65, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 65, ti: 69, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 69, ti: 73, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 73, ti: 76, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 76, ti: 80, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 80, ti: 84, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 88, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 88, ti: 91, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 91, ti: 94, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 94, ti: 97, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 97, ti: 100, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 100, ti: 103, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 103, ti: 106, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 106, ti: 109, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 109, ti: 112, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 112, ti: 115, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 115, ti: 118, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 121, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 121, ti: 124, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 124, ti: 126, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 128, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q756() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 21, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 21, ti: 27, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 27, ti: 32, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 32, ti: 37, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 37, ti: 43, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 43, ti: 49, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 49, ti: 56, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 56, ti: 63, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 63, ti: 68, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 68, ti: 73, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 73, ti: 78, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 78, ti: 84, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 91, b_step: 7, w: 30, q0_bits: 24, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 91, ti: 96, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 96, ti: 102, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 102, ti: 108, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 113, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 118, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 123, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 128, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
    ]
}

// Preset Q=757: DP total_pre=19527418 (pkPL=757, pkIN=757, cPL=32, cIN=23)
pub fn pl_sched_q757() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 31, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 31, ti: 36, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 36, ti: 41, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 41, ti: 46, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 46, ti: 51, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 51, ti: 56, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 56, ti: 61, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 61, ti: 66, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 66, ti: 70, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 70, ti: 74, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 74, ti: 78, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 78, ti: 82, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 82, ti: 86, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 86, ti: 90, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 90, ti: 93, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 96, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 96, ti: 99, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 99, ti: 102, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 102, ti: 105, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 105, ti: 108, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 111, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 111, ti: 114, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 117, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 117, ti: 120, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 123, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 126, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 128, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q757() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 17, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 17, ti: 23, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 23, ti: 29, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 29, ti: 34, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 34, ti: 39, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 39, ti: 45, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 45, ti: 51, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 51, ti: 56, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 56, ti: 63, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 63, ti: 69, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 69, ti: 74, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 74, ti: 79, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 79, ti: 84, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 91, b_step: 7, w: 30, q0_bits: 24, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 91, ti: 96, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 96, ti: 102, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 102, ti: 108, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 113, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 118, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 123, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 128, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
    ]
}

// Preset Q=758: DP total_pre=19424834 (pkPL=758, pkIN=758, cPL=32, cIN=23)
pub fn pl_sched_q758() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 35, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 35, ti: 40, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 40, ti: 45, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 45, ti: 50, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 50, ti: 55, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 55, ti: 60, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 60, ti: 65, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 65, ti: 70, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 70, ti: 74, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 74, ti: 78, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 78, ti: 82, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 82, ti: 86, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 86, ti: 90, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 90, ti: 93, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 96, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 96, ti: 99, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 99, ti: 102, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 102, ti: 105, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 105, ti: 108, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 111, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 111, ti: 114, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 114, ti: 117, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 117, ti: 120, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 120, ti: 123, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 126, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 126, ti: 128, b_step: 2, w: 24, q0_bits: 23, m_lim: 3, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q758() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 17, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 17, ti: 23, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 23, ti: 29, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 29, ti: 34, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 34, ti: 39, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 39, ti: 45, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 45, ti: 51, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 51, ti: 56, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 56, ti: 63, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 63, ti: 69, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 69, ti: 74, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 74, ti: 79, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 79, ti: 85, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 85, ti: 92, b_step: 7, w: 30, q0_bits: 24, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 92, ti: 97, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 97, ti: 103, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 103, ti: 108, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 113, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 118, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 123, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 128, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
    ]
}

// Preset Q=760: DP total_pre=19152934 (pkPL=760, pkIN=760, cPL=31, cIN=23)
pub fn pl_sched_q760() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 31, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 31, ti: 37, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 37, ti: 42, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 42, ti: 47, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 47, ti: 52, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 52, ti: 57, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 57, ti: 62, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 62, ti: 67, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 67, ti: 72, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 72, ti: 76, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 76, ti: 80, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 80, ti: 84, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 88, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 88, ti: 92, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 92, ti: 95, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 95, ti: 98, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 101, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 101, ti: 104, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 104, ti: 107, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 110, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 110, ti: 113, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 116, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 119, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 122, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 125, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 128, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q760() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 17, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 17, ti: 23, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 23, ti: 29, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 29, ti: 36, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 36, ti: 41, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 41, ti: 47, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 47, ti: 53, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 53, ti: 58, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 58, ti: 65, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 65, ti: 70, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 70, ti: 75, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 75, ti: 80, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 80, ti: 85, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 85, ti: 90, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 90, ti: 97, b_step: 7, w: 30, q0_bits: 24, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 97, ti: 102, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 102, ti: 108, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 113, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 118, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 123, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 128, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
    ]
}

// Preset Q=762: DP total_pre=18950642 (pkPL=762, pkIN=762, cPL=31, cIN=22)
pub fn pl_sched_q762() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 36, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 36, ti: 41, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 41, ti: 46, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 46, ti: 51, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 51, ti: 56, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 56, ti: 61, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 61, ti: 66, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 66, ti: 71, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 71, ti: 75, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 75, ti: 79, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 79, ti: 83, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 83, ti: 87, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 87, ti: 91, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 91, ti: 95, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 95, ti: 98, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 101, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 101, ti: 104, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 104, ti: 107, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 110, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 110, ti: 113, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 116, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 119, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 122, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 125, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 128, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q762() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 17, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 17, ti: 23, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 23, ti: 29, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 29, ti: 36, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 36, ti: 43, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 43, ti: 49, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 49, ti: 55, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 55, ti: 62, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 62, ti: 69, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 69, ti: 74, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 74, ti: 79, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 79, ti: 84, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 84, ti: 89, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 89, ti: 96, b_step: 7, w: 30, q0_bits: 24, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 96, ti: 101, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 101, ti: 107, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 113, b_step: 6, w: 29, q0_bits: 24, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 118, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 123, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 128, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
    ]
}

// Preset Q=764: DP total_pre=18755680 (pkPL=764, pkIN=764, cPL=31, cIN=22)
pub fn pl_sched_q764() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 35, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 35, ti: 40, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 40, ti: 45, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 45, ti: 50, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 50, ti: 55, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 55, ti: 60, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 60, ti: 65, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 65, ti: 70, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 70, ti: 75, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 75, ti: 79, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 79, ti: 83, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 83, ti: 87, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 87, ti: 91, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 91, ti: 95, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 95, ti: 98, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 101, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 101, ti: 104, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 104, ti: 107, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 110, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 110, ti: 113, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 116, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 119, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 122, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 125, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 128, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q764() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 17, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 17, ti: 24, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 24, ti: 31, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 31, ti: 38, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 38, ti: 45, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 45, ti: 51, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 51, ti: 57, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 57, ti: 64, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 64, ti: 71, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 71, ti: 76, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 76, ti: 81, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 81, ti: 86, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 86, ti: 91, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 91, ti: 98, b_step: 7, w: 30, q0_bits: 24, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 103, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 103, ti: 108, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 113, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 118, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 123, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 128, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
    ]
}

// Preset Q=770: DP total_pre=18248536 (pkPL=770, pkIN=770, cPL=30, cIN=22)
pub fn pl_sched_q770() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 15, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 15, ti: 20, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 20, ti: 25, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 25, ti: 30, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 35, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 35, ti: 40, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 40, ti: 46, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 46, ti: 51, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 51, ti: 56, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 56, ti: 61, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 61, ti: 66, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 66, ti: 71, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 71, ti: 76, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 76, ti: 81, b_step: 5, w: 27, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 81, ti: 85, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 85, ti: 89, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 89, ti: 93, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 97, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 97, ti: 101, b_step: 4, w: 26, q0_bits: 23, m_lim: 6, emax: 22, tail: 31 },
        ColSpec { tprev: 101, ti: 104, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 104, ti: 107, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 107, ti: 110, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 110, ti: 113, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 116, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 116, ti: 119, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 119, ti: 122, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 122, ti: 125, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
        ColSpec { tprev: 125, ti: 128, b_step: 3, w: 25, q0_bits: 23, m_lim: 4, emax: 22, tail: 31 },
    ]
}
pub fn inv_sched_q770() -> Vec<ColSpec> {
    vec![
        ColSpec { tprev: 0, ti: 5, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 5, ti: 10, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 10, ti: 17, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 17, ti: 24, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 24, ti: 30, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 30, ti: 37, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 37, ti: 44, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 44, ti: 51, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 51, ti: 57, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 57, ti: 64, b_step: 7, w: 30, q0_bits: 23, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 64, ti: 70, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 70, ti: 76, b_step: 6, w: 29, q0_bits: 23, m_lim: 9, emax: 22, tail: 31 },
        ColSpec { tprev: 76, ti: 81, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 81, ti: 88, b_step: 7, w: 30, q0_bits: 24, m_lim: 10, emax: 22, tail: 31 },
        ColSpec { tprev: 88, ti: 93, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 93, ti: 98, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 98, ti: 103, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 103, ti: 108, b_step: 5, w: 28, q0_bits: 24, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 108, ti: 113, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 113, ti: 118, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 118, ti: 123, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
        ColSpec { tprev: 123, ti: 128, b_step: 5, w: 28, q0_bits: 23, m_lim: 7, emax: 22, tail: 31 },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::builder::B;
    use super::super::frogdrop_sched::N;
    use super::super::lehmer_pl::point_add_lehmer_pair;
    use super::super::tests_frogdrop::Rng;
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use ruint::aliases::U256;
    use sha3::digest::{ExtendableOutput, Update};
    use std::collections::HashSet;

    /// Paired 64-shot exact E2E gate across key wide-Q presets (same 64 random secp256k1 point pairs!).
    #[test]
    #[ignore]
    fn lehmer_presets_paired_e2e_test() {
        let to_u = |v: &N| -> U256 { U256::from_limbs(v.as_limbs()[0..4].try_into().unwrap()) };
        let hx = |h: &str| U256::from_str_radix(h, 16).unwrap();
        let curve = WeierstrassEllipticCurve {
            modulus: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"),
            a: U256::ZERO,
            b: U256::from(7u64),
            gx: hx("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"),
            gy: hx("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"),
            order: hx("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141"),
        };
        let mut rng = Rng::new(2026);
        let mut cases = Vec::with_capacity(64);
        for _ in 0..64 {
            let k1 = to_u(&(rng.below(250) + N::from(1u64)));
            let k2 = to_u(&(rng.below(250) + N::from(1u64)));
            let t = curve.mul(curve.gx, curve.gy, k1);
            let o = curve.mul(curve.gx, curve.gy, k2);
            let e = curve.add(t.0, t.1, o.0, o.1);
            cases.push((t, o, e));
        }

        let list = std::env::var("LEHMER_PRESET_LIST")
            .unwrap_or_else(|_| "q725,q730,q740,q750,q756,q757,q760,q764".to_string());
        for raw in list.split(',') {
            let name = raw.trim();
            if name.is_empty() { continue; }
            let (cap, pl, inv) = preset_scheds(name);
            set_lehmer_q_cap(cap);
            let mut b = B::new();
            let (xq, yq) = point_add_lehmer_pair(&mut b, &pl, &inv);
            b.flush_dependency();
            let nq = b.width() as usize;
            assert!(b.peak as usize <= cap, "{name}: peak {} > cap {cap}", b.peak);
            assert!(nq <= cap, "{name}: width {nq} > cap {cap}");

            let a = crate::circuit::analyze_ops(b.ops.iter());
            let regs = a.3;
            let mut h = sha3::Shake256::default();
            h.update(b"lehmer-ec-e2e");
            let mut xof = h.finalize_xof();
            let mut sim = crate::sim::Simulator::new(
                nq,
                (b.bits_end().max(a.1) as usize).max(4004),
                &mut xof,
            );
            for (k, (t, o, _)) in cases.iter().enumerate() {
                sim.set_register(&regs[0], t.0, k);
                sim.set_register(&regs[1], t.1, k);
                sim.set_register(&regs[2], o.0, k);
                sim.set_register(&regs[3], o.1, k);
            }
            sim.apply_iter(b.ops.iter());
            let mut bad = 0usize;
            for (k, (_, _, e)) in cases.iter().enumerate() {
                if sim.get_register(&regs[0], k) != e.0 || sim.get_register(&regs[1], k) != e.1 {
                    bad += 1;
                }
            }
            let regq: HashSet<u64> = xq.iter().chain(yq.iter()).map(|q| q.0).collect();
            let anc: usize = (0..nq).filter(|&q| !regq.contains(&(q as u64)) && sim.qubits[q] != 0).count();
            eprintln!(
                "PRESET {name:>5}: Q={nq} (pk={}) | pre_T={:9} | ops={:9} | paired64: bad={bad}/64 phase={:#x} anc={anc}",
                b.peak, b.tof, b.ops.len(), sim.phase
            );
            assert_eq!(bad, 0, "{name}: {bad}/64 mismatches");
            assert_eq!(sim.phase, 0, "{name}: phase error {:#x}", sim.phase);
            assert_eq!(anc, 0, "{name}: {anc} dirty ancillas");
        }
    }
}
