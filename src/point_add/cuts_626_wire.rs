//! Kept `Q = 626` seam constants & `prepare_patch15_626` shared by `Q = 624`.
#![allow(dead_code)]

use super::cuts_628_wire::prepare_patch15_628;
use super::{Row, NONE};

/// Clean entry row index into `Patch(15)` (skips `p15[0..1053]`, the sliced legacy `Patch(14)`
/// `q512`-controlled carry-lookahead uncompute + `X(512)` at row `1052`; at row `1053`, the exact
/// entry state is clean `q0..256 = z_diff`, `q256..512 = m_val`, `ALL q512..626 = |0>`).
pub const PATCH15_CLEAN_ENTRY_ROW_626: usize = 1053;

/// Prepares `Patch(15)` for `Q = 626` clean-ancilla entry (`ALL q512..626 = |0>`):
/// runs `prepare_patch15_628`, verifies the sliced legacy `Patch(14)` prefix `rows[..1053]`
/// is pure NCT ending at `X(512)` (`rows[1052] == [6, 512, NONE, NONE]`), and drains `..1053`
/// (`-1,053` ops, leaving `PopCondition` at `104_465 - 1053 = 103_412`).
pub fn prepare_patch15_626(rows: &mut Vec<Row>) {
    prepare_patch15_628(rows);
    assert_eq!(rows[0], [13, 49, 516, 517], "Patch(15)[0] sliced chunk-3 marker mismatch");
    assert_eq!(rows[1], [13, 48, 534, 516], "Patch(15)[1] sliced chunk-3 marker mismatch");
    assert_eq!(rows[1052], [6, 512, NONE, NONE], "Patch(15)[1052] X(512) marker mismatch");
    assert_eq!(rows[1053], [6, 0, NONE, NONE], "Patch(15)[1053] clean entry marker mismatch");
    for (idx, &r) in rows[..PATCH15_CLEAN_ENTRY_ROW_626].iter().enumerate() {
        assert!(
            r[0] == 6 || r[0] == 8 || r[0] == 13,
            "Patch(15)[{idx}] unexpected non-NCT row in drained prefix: {:?}",
            r
        );
    }
    rows.drain(..PATCH15_CLEAN_ENTRY_ROW_626);
    assert_eq!(
        rows[104_465 - PATCH15_CLEAN_ENTRY_ROW_626],
        [16, NONE, NONE, NONE],
        "Patch(15)[1053..] PopCondition offset mismatch"
    );
}

/// Disjoint 18-bit Big-Scan erasure/repay classical bit slices (all Census-verified FREE in `Q = 626`):
pub const E1_ERASE_BITS_626: [u16; 18] = [
    10870, 10871, 10872, 10873, 10874, 10875, 10876, 10877, 10878,
    10879, 10880, 10881, 10882, 10883, 10884, 10885, 10886, 10887,
];
pub const F18_ERASE_BITS_626: [u16; 18] = [
    11138, 11139, 11140, 11141, 11142, 11143, 11144, 11145, 11146,
    11147, 11148, 11149, 11150, 11151, 11152, 11153, 11154, 11155,
];
pub const E5_ERASE_BITS_626: [u16; 18] = [
    11354, 11355, 11356, 11357, 11358, 11359, 11360, 11361, 11362,
    11363, 11364, 11365, 11366, 11367, 11368, 11369, 11370, 11371,
];
pub const FP17_ERASE_BITS_626: [u16; 18] = [
    11688, 11689, 11690, 11691, 11692, 11693, 11694, 11695, 11696,
    11697, 11698, 11699, 11700, 11701, 11702, 11703, 11704, 11705,
];

