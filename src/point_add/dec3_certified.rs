use crate::circuit::{BitId, OperationType, QubitId};

struct Replacement {
    site: usize,
    control2: u64,
    control1: u64,
    condition: u64,
    action: i32,
    width: usize,
}

const REPLACEMENTS: &[Replacement] = &[
    Replacement { site: 3468304, control2: 142, control1: 181, condition: 18446744073709551615, action: -1, width: 1024, }, // 05c91715d399f4a54978fc6f073fe0a1171100f040e65959a8afca6a62e57d48
    Replacement { site: 3468310, control2: 199, control1: 184, condition: 18446744073709551615, action: -1, width: 1024, }, // 5624b256764a5418a7327ec3b48506fd31170fed71d545e0a894e5bbdc98ae3e
    Replacement { site: 3468316, control2: 204, control1: 524, condition: 18446744073709551615, action: 10, width: 1024, }, // 98e0c41c2e34923abff20226df067b38f1be1d09e906ed0dd16fa2b841e58b2a
    Replacement { site: 3473292, control2: 187, control1: 196, condition: 18446744073709551615, action: 2, width: 384, }, // bd5278867ca323e0ccf49ca3f82f3bb6eef40d3494549fb39d0de1f2639dc9e2
    Replacement { site: 3486499, control2: 711, control1: 308, condition: 18446744073709551615, action: 2, width: 3072, }, // 98514884070087684ba015b1ddd61dd8b4d21e49bcdd94ff7351cce561584939
    Replacement { site: 3609659, control2: 496, control1: 658, condition: 18446744073709551615, action: 2, width: 8192, }, // cae8e3f58db7629ba06fdc88326a65959bc4bd3b353a5222ec98c14de1cba710
    Replacement { site: 3759262, control2: 301, control1: 422, condition: 18446744073709551615, action: 2, width: 8192, }, // 574ff186d5a69698bf4b41d19bb75a693bf5e64103411186eaa53745e8659e2f
    Replacement { site: 4047975, control2: 384, control1: 377, condition: 18446744073709551615, action: 2, width: 32768, }, // ba18e8504eed3bf559cbe30e07436222ab3c73ba6709b027dd1bdea85c44d858
    Replacement { site: 6172119, control2: 1206, control1: 517, condition: 18446744073709551615, action: 10, width: 3072, }, // 4b796d96aaf1acb943a2d08ab03b1400666a8144c4562a5bfb809162a3697d1f
    Replacement { site: 6267632, control2: 196, control1: 532, condition: 18446744073709551615, action: 1, width: 1024, }, // 2f51b382553510deb46b2e7c22309aaa6813187a49b2af1fab7a4295c2caf0be
    Replacement { site: 6267964, control2: 720, control1: 531, condition: 18446744073709551615, action: -1, width: 1024, }, // 2daf8f4d48d529ab40c4b51bfb03f778b208962dd6e9f9935c10cdfe24780a9e
    Replacement { site: 6268589, control2: 1211, control1: 532, condition: 18446744073709551615, action: 2, width: 384, }, // 45ee99e4bdb1eeefc41b7272403ff35aa64813a6ece2032fbcca617abae8aae1
    Replacement { site: 6426671, control2: 1222, control1: 217, condition: 18446744073709551615, action: 2, width: 3072, }, // 367b70f4472d8f302c57760c519ab1b5c1e1eef4fadcf2dd664355065723aaf4
    Replacement { site: 8562225, control2: 1245, control1: 513, condition: 18446744073709551615, action: 2, width: 32768, }, // 9436d84a85240e29011ae08e1ba8ec059987fd2054835ef52d63f8aabb0b50f2
];

pub fn apply(mut ops: Vec<crate::circuit::Op>) -> Vec<crate::circuit::Op> {
    let tail_start = ops.len() - 96;
    for row in REPLACEMENTS.iter().rev() {
        assert!(row.site < tail_start, "certified site entered nonce tail");
        assert!(row.site + 1 >= row.width, "certified window underflow");
        let op = ops[row.site];
        assert_eq!(op.kind, OperationType::CCX);
        assert_eq!(op.q_control2, QubitId(row.control2));
        assert_eq!(op.q_control1, QubitId(row.control1));
        assert_eq!(op.c_condition, BitId(row.condition));
        match row.action {
            -1 => { ops.remove(row.site); }
            1 => {
                ops[row.site].kind = OperationType::CX;
                ops[row.site].q_control2 = QubitId(u64::MAX);
            }
            2 => {
                ops[row.site].kind = OperationType::CX;
                ops[row.site].q_control1 = QubitId(row.control2);
                ops[row.site].q_control2 = QubitId(u64::MAX);
            }
            10 => {
                let target = ops[row.site].q_target;
                let condition = ops[row.site].c_condition;
                let first = crate::circuit::Op {
                    kind: OperationType::CX,
                    q_control2: QubitId(u64::MAX),
                    q_control1: QubitId(row.control1),
                    q_target: target,
                    c_target: BitId(u64::MAX),
                    c_condition: condition,
                    r_target: crate::circuit::RegisterId(u64::MAX),
                };
                let second = crate::circuit::Op {
                    kind: OperationType::CX,
                    q_control2: QubitId(u64::MAX),
                    q_control1: QubitId(row.control2),
                    q_target: target,
                    c_target: BitId(u64::MAX),
                    c_condition: condition,
                    r_target: crate::circuit::RegisterId(u64::MAX),
                };
                let third = crate::circuit::Op {
                    kind: OperationType::X,
                    q_control2: QubitId(u64::MAX),
                    q_control1: QubitId(u64::MAX),
                    q_target: target,
                    c_target: BitId(u64::MAX),
                    c_condition: condition,
                    r_target: crate::circuit::RegisterId(u64::MAX),
                };
                ops.splice(row.site..=row.site, [first, second, third]);
            }
            _ => unreachable!(),
        }
    }
    ops
}
