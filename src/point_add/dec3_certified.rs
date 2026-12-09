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
    Replacement { site: 3414347, control2: 142, control1: 209, condition: 18446744073709551615, action: -1, width: 1024, }, // 15cf90ff5ef32071fef7d5a004c44c379f3f7b21e95c184600ec3575db76848f
    Replacement { site: 3414353, control2: 199, control1: 204, condition: 18446744073709551615, action: -1, width: 1024, }, // ab21abbbc30e024b70971995ece8f4ffd733a24e70bad423b7afb41d7ade35e8
    Replacement { site: 3414359, control2: 184, control1: 528, condition: 18446744073709551615, action: 10, width: 1024, }, // 7818ff1a59efddc59e92c6c1ef835205e86025923cba6900b91f44447cccc012
    Replacement { site: 3419339, control2: 211, control1: 196, condition: 18446744073709551615, action: 2, width: 384, }, // 5f81b75cd1a8b62c02e2c4c36e3068157acecf2ca7be405fbbbd38cd5c5e0ba0
    Replacement { site: 3432546, control2: 70, control1: 538, condition: 18446744073709551615, action: 2, width: 3072, }, // ea46f6af78f04e87fe89e97bc50f71baac0c0f2a048124575bf6dde5b4acc000
    Replacement { site: 3555061, control2: 496, control1: 694, condition: 18446744073709551615, action: 2, width: 8192, }, // 996ab5e73cf2f1384be11fe029aa102fe6cfcf4518ab041e72d4d8b60ae024a8
    Replacement { site: 3704645, control2: 297, control1: 728, condition: 18446744073709551615, action: 2, width: 8192, }, // d586ec5e15d54bf47619cd305447bbcc8356568e6a3f9e7e936bdd329f21a31f
    Replacement { site: 3993297, control2: 384, control1: 76, condition: 18446744073709551615, action: 2, width: 32768, }, // fbae20bdf710697240e85c583ac3e56f397bf2a9b36f584189f2d1040fe709df
    Replacement { site: 6205512, control2: 1210, control1: 737, condition: 18446744073709551615, action: 2, width: 384, }, // 87dd596513887160b3e492a9f26872aab06fd25cec79d94a42b9841e46496873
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
