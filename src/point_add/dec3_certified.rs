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
    Replacement { site: 3472682, control2: 142, control1: 218, condition: 18446744073709551615, action: -1, width: 1024, }, // 9489d12cb532bb753f56d61c6ce0fb593c6db766467f0a2551ae46b4ef3b7e04
    Replacement { site: 3472688, control2: 199, control1: 184, condition: 18446744073709551615, action: -1, width: 1024, }, // 1d1dc42f14d4c5ef1aa594af7616623822cdb197f60a53e1dcb31559d376f518
    Replacement { site: 3472694, control2: 204, control1: 526, condition: 18446744073709551615, action: 10, width: 1024, }, // d70b4a42179595858689fa2fce5045e480012ad4ed84e724f66b1118ee24a0fc
    Replacement { site: 3477670, control2: 187, control1: 196, condition: 18446744073709551615, action: 2, width: 384, }, // d01840ef28df485e77d83af900e5cdcc5698ce502d094d0066a1bbac6484b10d
    Replacement { site: 3482459, control2: 133, control1: 555, condition: 18446744073709551615, action: 2, width: 1024, }, // 7f041c7ab5cd719832232cc7fe63f0de9db3a4758734b13a5329f07abbb1446e
    Replacement { site: 3763644, control2: 301, control1: 732, condition: 18446744073709551615, action: 2, width: 8192, }, // e6737b0ae09cf74a279e29cd9d40248e3acebcbc1a98539bb4a6d7d03b27de51
    Replacement { site: 4052364, control2: 384, control1: 377, condition: 18446744073709551615, action: 2, width: 32768, }, // d88a0bc3e287355e7cbfa3654affb96edf302940725ff30e361284c0db857d91
    Replacement { site: 6176512, control2: 1207, control1: 517, condition: 18446744073709551615, action: 10, width: 3072, }, // 59da7abf09d954e635c3fad92b276fa09e6acf21d76d0ee2b1aa51d2fa81fe78
    Replacement { site: 6272549, control2: 196, control1: 531, condition: 18446744073709551615, action: 1, width: 1024, }, // 456b0d42facf5a9905eb4da0b2ba73df10b874bd14877b255e0b094b8caa466a
    Replacement { site: 6272881, control2: 536, control1: 154, condition: 18446744073709551615, action: -1, width: 1024, }, // 8e9e682265c2a189f9c643e7292b7ad063ac0f7e6da9fbd4b19397a5cb962fcf
    Replacement { site: 6273506, control2: 1212, control1: 531, condition: 18446744073709551615, action: 2, width: 384, }, // 2f85685c3726a6a0d171dd76b3ee3633ef97f8dfaadcb82831d421ffea4f874d
    Replacement { site: 6320566, control2: 1214, control1: 1266, condition: 18446744073709551615, action: 2, width: 3072, }, // f3793aebe527b074f5a8a43b721a352d5b82e3629a5a2913390bfa95aae488c6
    Replacement { site: 6434000, control2: 1221, control1: 1226, condition: 18446744073709551615, action: 2, width: 3072, }, // da73ac0d70ab42a4d99056e7968a33369ce3cbc78b959e7a7b2e01c22af6b045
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
