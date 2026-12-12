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
    Replacement { site: 3373627, control2: 199, control1: 181, condition: 18446744073709551615, action: -1, width: 1024, }, // d08d67d4ae5d32e62ec301d8d8857234da93b97651ae86bff07747227c275fcd
    Replacement { site: 3373633, control2: 531, control1: 202, condition: 18446744073709551615, action: -1, width: 1024, }, // e8ac843d711c27505d60227c7a368de0ca5d3061fb49b97b4308ccc1601a9e24
    Replacement { site: 3373639, control2: 543, control1: 514, condition: 18446744073709551615, action: 10, width: 1024, }, // d5dfc922718d5e06c55f8ff03ff0d3e9ba79337c93128e1d16db0c4b66246add
    Replacement { site: 3378618, control2: 187, control1: 204, condition: 18446744073709551615, action: 2, width: 384, }, // c9186e5a9db84859e20dd5e2ffd8f50f238cfb5dd861e31e5bd22e017aba9b2c
    Replacement { site: 3383405, control2: 189, control1: 526, condition: 18446744073709551615, action: 2, width: 1024, }, // d009ce936065443aaee0f4816381170119fef173495c6cdb33699dfced488e65
    Replacement { site: 3391823, control2: 70, control1: 537, condition: 18446744073709551615, action: 2, width: 3072, }, // ea4f8781cdc4a35dc6fca72decbc21a81ed2b82b7634d91cd9fd0b03523d9831
    Replacement { site: 3514338, control2: 290, control1: 692, condition: 18446744073709551615, action: 2, width: 8192, }, // 86695e93ae3270140c1fc974f688a53d770fce869708f201cddef176b04be72c
    Replacement { site: 3663922, control2: 301, control1: 728, condition: 18446744073709551615, action: 2, width: 8192, }, // 4300ea8656b58e3e8a53bfed60ed059954215278f8a5b2e65fb6696ee7f7905c
    Replacement { site: 3952574, control2: 384, control1: 76, condition: 18446744073709551615, action: 2, width: 32768, }, // c71941d150961894037a97c13ea4f82764ea29eda81fc3140dc435b9c211c28c
    Replacement { site: 6097929, control2: 1212, control1: 531, condition: 18446744073709551615, action: 10, width: 3072, }, // fcc95f3f4325b1734d6460c23cec51e1b8662dcc8c3d787ad48e435f8cbff52e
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
