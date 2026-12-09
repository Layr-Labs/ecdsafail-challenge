use crate::circuit::{BitId, Op, QubitId, RegisterId};
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

fn write_raw(path: &Path, ops: &[Op]) {
    let mut out = BufWriter::new(File::create(path).expect("create dec3 mixed stream"));
    out.write_all(b"QECCOPS1").unwrap();
    out.write_all(&(ops.len() as u64).to_le_bytes()).unwrap();
    for op in ops {
        let mut rec = [0u8; 56];
        rec[0..4].copy_from_slice(&(op.kind as u32).to_le_bytes());
        rec[8..16].copy_from_slice(&op.q_control2.0.to_le_bytes());
        rec[16..24].copy_from_slice(&op.q_control1.0.to_le_bytes());
        rec[24..32].copy_from_slice(&op.q_target.0.to_le_bytes());
        rec[32..40].copy_from_slice(&op.c_target.0.to_le_bytes());
        rec[40..48].copy_from_slice(&op.c_condition.0.to_le_bytes());
        rec[48..56].copy_from_slice(&op.r_target.0.to_le_bytes());
        out.write_all(&rec).unwrap();
    }
    out.flush().unwrap();
}

fn read_u64(input: &[u8]) -> u64 {
    u64::from_le_bytes(input.try_into().unwrap())
}

fn read_raw(path: &Path) -> Vec<Op> {
    let mut input = BufReader::new(File::open(path).expect("open dec3 packed stream"));
    let mut header = [0u8; 16];
    input.read_exact(&mut header).unwrap();
    assert_eq!(&header[..8], b"QECCOPS1");
    let count = read_u64(&header[8..16]) as usize;
    let mut ops = Vec::with_capacity(count);
    for _ in 0..count {
        let mut rec = [0u8; 56];
        input.read_exact(&mut rec).unwrap();
        let kind = crate::ops_io::op_kind_from_u32(u32::from_le_bytes(rec[0..4].try_into().unwrap()))
            .expect("dec3 operation kind");
        ops.push(Op {
            kind,
            q_control2: QubitId(read_u64(&rec[8..16])),
            q_control1: QubitId(read_u64(&rec[16..24])),
            q_target: QubitId(read_u64(&rec[24..32])),
            c_target: BitId(read_u64(&rec[32..40])),
            c_condition: BitId(read_u64(&rec[40..48])),
            r_target: RegisterId(read_u64(&rec[48..56])),
        });
    }
    let mut trailing = [0u8; 1];
    assert_eq!(input.read(&mut trailing).unwrap(), 0, "dec3 trailing bytes");
    ops
}

fn run(command: &mut Command) {
    let output = command.output().expect("run dec3 helper");
    if !output.status.success() {
        panic!("dec3 helper failed: {}\n{}", output.status, String::from_utf8_lossy(&output.stderr));
    }
    print!("{}", String::from_utf8_lossy(&output.stdout));
}

pub fn apply(ops: Vec<Op>) -> Vec<Op> {
    let work = PathBuf::from(".dec3-build");
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/point_add/dec3");
    fs::create_dir_all(&work).expect("create dec3 work directory");
    let mixed = work.join("mixed.raw");
    let packed = work.join("packed.raw");
    let helper = work.join("cert-pack");
    write_raw(&mixed, &ops);
    drop(ops);
    run(Command::new("c++")
        .arg("-std=c++17").arg("-O3")
        .arg(format!("-I{}", source.join("pack").display()))
        .arg(source.join("pack/cert-pack.cpp"))
        .arg("-o").arg(&helper));
    run(Command::new(&helper)
        .arg(&mixed)
        .arg(source.join("full.edits"))
        .arg("1225")
        .arg(&packed));
    let result = read_raw(&packed);
    fs::remove_dir_all(&work).expect("remove dec3 work directory");
    result
}
