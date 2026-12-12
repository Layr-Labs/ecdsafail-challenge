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
