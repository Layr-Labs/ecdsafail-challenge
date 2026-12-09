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
    Replacement { site: 3563204, control2: 199, control1: 184, condition: 18446744073709551615, action: -1, width: 1024, }, // 01c7ad6ff7e5ed121b9205e89b4430d8e2d401c54e27ec9e93ee7d6cf859cd5a
    Replacement { site: 3563210, control2: 543, control1: 516, condition: 18446744073709551615, action: 10, width: 1024, }, // 0693dbeedd456e45a993505e1d68a30c81c44b56c79d20901c2b342efd190f69
    Replacement { site: 3568426, control2: 568, control1: 196, condition: 18446744073709551615, action: 2, width: 384, }, // c6322549e48b93ae5eb8694177f81921146d7ebb22c5c96aeeaf6ec2a44b39c7
    Replacement { site: 3573216, control2: 133, control1: 568, condition: 18446744073709551615, action: 2, width: 1024, }, // ff45d737e62c688f80e0090cc8e39a543efd6f5ac125b5c0869af2e4e2bdf67a
    Replacement { site: 3581639, control2: 472, control1: 461, condition: 18446744073709551615, action: 2, width: 3072, }, // 02dca4a497015f6858f3f1f23c9f84e9c7afb95aa3267d5c97702de5458351dc
    Replacement { site: 3704869, control2: 259, control1: 646, condition: 18446744073709551615, action: 2, width: 8192, }, // b7e1e388248131f5e757db8b649a2a40bbcc78dd27a85b9eb6d0f49b87ca2ec7
    Replacement { site: 4143242, control2: 384, control1: 76, condition: 18446744073709551615, action: 2, width: 32768, }, // 692fc06ecba4c3819442e872c388e8b3939d38091407f4ff90a1cbab04d0d33d
    Replacement { site: 6269606, control2: 1205, control1: 532, condition: 18446744073709551615, action: 10, width: 3072, }, // 6fa16922f1bc0156c96d00af50a59173b4e151c67f30315a6f3abb66027eb82d
    Replacement { site: 6381180, control2: 717, control1: 703, condition: 18446744073709551615, action: -1, width: 1024, }, // c63e5c5936b466ac6a367d0c3262538e6cb5f824caa1a4bcfd5c19c4c9a16c06
    Replacement { site: 6381217, control2: 537, control1: 741, condition: 18446744073709551615, action: 1, width: 1024, }, // 2e746a1d9434e2fdb9eb5b3c762c6378c27e2fb229d861a397174bfb04769472
    Replacement { site: 6381549, control2: 142, control1: 199, condition: 18446744073709551615, action: -1, width: 1024, }, // e7d101f8a5ccff5740d5bd1aa23ca45d2df2c6d76bea95ebcf875a31bfb0ba59
    Replacement { site: 6382174, control2: 1211, control1: 741, condition: 18446744073709551615, action: 2, width: 384, }, // f4a2ad98a50e55fb68bed73fa5a9ce81ece37fb393f5fcbdddd6546566d91e09
    Replacement { site: 6436350, control2: 1214, control1: 145, condition: 18446744073709551615, action: 2, width: 3072, }, // 29f9122100c233869060a14bcb273840290ea8d627260208845adfe5c2564fbf
    Replacement { site: 6565026, control2: 1222, control1: 1217, condition: 18446744073709551615, action: 2, width: 3072, }, // 2777f092b80d8d959863ea1f52f74b9a9f02fef1d0338cf4fe18d1599acaa89b
    Replacement { site: 7356693, control2: 127, control1: 844, condition: 18446744073709551615, action: 2, width: 8192, }, // 2514f00673426e4951626e35f90599b3e98d9b312cbdbe98ec8551c95970ffd1
    Replacement { site: 7931430, control2: 127, control1: 344, condition: 18446744073709551615, action: 2, width: 32768, }, // 8bc613a446a88903dcf9a7ff23c6daf68955fe6ac34a0cca8c2b6f3927e26173
    Replacement { site: 8846760, control2: 127, control1: 512, condition: 18446744073709551615, action: 2, width: 32768, }, // 09a0998d2424a6de02bd72a230fb836ca977c6033106bf9e059d3e07a026427f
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
