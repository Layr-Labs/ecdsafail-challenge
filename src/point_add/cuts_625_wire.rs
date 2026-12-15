//! Whole-circuit `Q = 625` (`max_q <= 624`, `Sym-(128, 128)`, `e_walk = 19`, `e_big = 18/18/18/18`,
//! `C = n + 2 = 130` on all 4 Big-4 cores) integration, seam glue, canonical `< 625` wire layouts,
//! streaming builder, and live 3-Simulator whole-circuit certification harness.
//!
//! Shared `Q = 625` physical wire map (`max_q = 624` exact):
//! - Walk interface: `r = 0..256`, `p = 256..493`, `H = [499, 500, 501]`, `V[127] = 502`,
//!   `sigma = 503`, `V[0..127] = 493..499 ++ 504..625`.
//! - Paired `W2` & `Mid` `toggle_carry16_977` on `q532` dropped so `Scan I` reclaims `q532` (`512..625`).
//! - Big-4 canonical layout (`C = 130`): `r = 0..128`, `y = 256..512`, `pass = 512..623` (`sig = 622`),
//!   `clean = 128..256 ++ [623, 624]`.

#![allow(dead_code)]

use super::algebra;
use super::bigscan_e1_fp17_626;
use super::cl::{Big, Cl};
use super::cuts_626_wire::{
    prepare_patch15_626, BigScanF18E5Slots, Prod626Slots, E1_ERASE_BITS_626, E5_ERASE_BITS_626,
    F18_ERASE_BITS_626, FP17_ERASE_BITS_626,
};
use super::cuts_628_wire::{
    decode_patch0_and_patch15_626, transform_patch0_628, AlgebraSink, PieceStreamMetric,
    StreamCircuitReport,
};
use super::cuts_big4_wire::{
    emit_cneg_mod_p_625, layout_canonical_625, wired_i10_625, wired_i12_625_s2spare, wired_i2_625,
    wired_i4_625_s2spare, Q626_BIG4_SIGMA,
};
use super::cuts_walkscans_e19;
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::walkpair_k5::{
    self, emit_w1_k5_e19_625, emit_w2_k5_e19_625_from_erased, emit_w3_k5_e19_625_from_erased,
    emit_w4_k5_e19_625_from_erased, SIG_LANE_625, V_LANES_E19_625, W2_ENTRY_HMR_E19_626,
    W3_ENTRY_HMR_E19_626, W4_ENTRY_HMR_E19_626,
};
use super::walkscan_vm::Vm;
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_625: usize = 625;
/// Hard inclusive grader cap is 4,000,000,000; working target cap leaves headroom for tail/safety.
pub const HARD_OP_CAP_625: u64 = 3_999_500_000;

/// Pluggable Big-4 (`I2_625`, `I4_625`, `I10_625`, `I12_625`) emitter trait at canonical `C = 130` (`max_q <= 624`).
pub trait Big4_625Slots {
    fn emit_i2_625(&mut self) -> Vec<Row>;
    fn emit_i4_625(&mut self) -> Vec<Row>;
    fn emit_i10_625(&mut self) -> Vec<Row>;
    fn emit_i12_625(&mut self) -> Vec<Row>;
}

/// Emit exact `3`-CX swap chain reconciling a permutation of `0..625` (`src[i]` -> `dst[i]`).
pub fn emit_lane_permutation_625(src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    let mut loc = [0u16; TARGET_WIDTH_625];
    let mut who = [0u16; TARGET_WIDTH_625];
    for q in 0..TARGET_WIDTH_625 {
        loc[q] = q as u16;
        who[q] = q as u16;
    }
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!((s as usize) < TARGET_WIDTH_625 && (d as usize) < TARGET_WIDTH_625);
        let a = loc[s as usize];
        let b = d;
        if a != b {
            out.push([8, a, b, NONE]);
            out.push([8, b, a, NONE]);
            out.push([8, a, b, NONE]);
            let oa = who[a as usize];
            let ob = who[b as usize];
            who[a as usize] = ob;
            who[b as usize] = oa;
            loc[oa as usize] = b;
            loc[ob as usize] = a;
        }
    }
}

/// Clean-room pure-Rust `Q = 625` replacement for legacy `Patch(8)` (`max_q = 612 <= 624`, `0` Hmr).
/// Identical to `emit_mid_u1_to_zdiff_626` EXCEPT drops the `toggle_carry16_977` on `q532`
/// (paired with `emit_w2_k5_e19_625_from_erased` so `Scan I` reclaims `q532` as clean `|0>`).
/// Entry: `q0..256 = u_1`, `q256..512 = lam`, ALL `q512..625 = |0>`, `bits[0..256] = a`, `Cl[2]` free.
/// Exit:  `q0..256 = z_diff = (lam^2 - 3*a - u_1) mod p`, `q256..512 = lam`, ALL `q512..625 = |0>`.
pub fn emit_mid_u1_to_zdiff_625(out: &mut dyn FnMut(Row)) {
    const CP_VAL: u64 = (1u64 << 32) + 977; // 0x1_0000_03d1 (33 bits)
    let mut vm = Vm::new(out, 0);
    let u: Vec<u16> = (0..256).collect();
    let lam: Vec<u16> = (256..512).collect();
    let z: u16 = 512;
    let ext: u16 = 513;
    let flg: u16 = 514;
    let cbit: u16 = 515;
    let tmp64: Vec<u16> = (516..580).collect(); // 64 clean lanes
    let cp33: Vec<u16> = (580..613).collect(); // 33 clean lanes (max_q = 612 <= 624)

    let load_cp33 = |vm: &mut Vm, ctl: i32| {
        for j in 0..33usize {
            if ((CP_VAL >> j) & 1) != 0 {
                if ctl >= 0 {
                    vm.cx(ctl as u16, cp33[j]);
                } else {
                    vm.x(cp33[j]);
                }
            }
        }
    };

    let add_cp_257 = |vm: &mut Vm, ctl: i32| {
        let mut a257 = Vec::with_capacity(257);
        a257.extend_from_slice(&cp33);
        a257.extend_from_slice(&lam[..224]);
        let mut b257 = Vec::with_capacity(257);
        b257.extend_from_slice(&u);
        b257.push(ext);
        load_cp33(vm, ctl);
        vm.add(&a257, &b257, z, -1, -1);
        vm.sub(&lam[..224], &b257[33..257], z, -1, -1);
        load_cp33(vm, ctl);
    };

    let sub_cp_256 = |vm: &mut Vm, ctl: i32| {
        let mut a256 = Vec::with_capacity(256);
        a256.extend_from_slice(&cp33);
        a256.extend_from_slice(&lam[..223]);
        load_cp33(vm, ctl);
        vm.sub(&a256, &u, z, -1, -1);
        vm.add(&lam[..223], &u[33..256], z, -1, -1);
        load_cp33(vm, ctl);
    };

    let add_mod_p_lam = |vm: &mut Vm, ctl: u16| {
        vm.ttk_ctrl_add(ctl, &lam, &u, z, ext as i32);
        add_cp_257(vm, -1);
        vm.cx(ext, flg);
        vm.x(flg);
        sub_cp_256(vm, flg as i32);
        vm.x(flg);
        vm.cx(ext, flg);
        vm.gt(&lam, &u, z, ext, ctl as i32);
    };

    vm.cap_begin();
    {
        vm.swap(ext, u[255]);
        for i in (0..255usize).rev() {
            vm.swap(u[i + 1], u[i]);
        }
        add_cp_257(&mut vm, -1);
        vm.cx(ext, flg);
        vm.x(flg);
        sub_cp_256(&mut vm, flg as i32);
        vm.x(flg);
        vm.cx(ext, flg);
        vm.cx(u[0], ext);
    }
    let dbl_blk = vm.cap_end();

    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let c3a = cl.mul_small(&mut |g| vm.rec(g), &a_cl, &Big::from_u64(3));
    let c3a_k = cl.keep(&mut |g| vm.rec(g), cl_start, &c3a);
    let c3a_neg = cl.negp(&mut |g| vm.rec(g), &c3a_k);
    let c3a_neg_k = cl.keep(&mut |g| vm.rec(g), cl_start, &c3a_neg);
    let krt_ids: Vec<u32> = c3a_neg_k.iter().map(|&b| b as u32 + 2).collect();

    vm.xs(&u);
    {
        let cpm1 = CP_VAL - 1;
        let mut a256 = Vec::with_capacity(256);
        a256.extend_from_slice(&cp33);
        a256.extend_from_slice(&lam[..223]);
        for j in 0..33usize {
            if ((cpm1 >> j) & 1) != 0 {
                vm.x(cp33[j]);
            }
        }
        vm.sub(&a256, &u, z, -1, -1);
        vm.add(&lam[..223], &u[33..256], z, -1, -1);
        for j in 0..33usize {
            if ((cpm1 >> j) & 1) != 0 {
                vm.x(cp33[j]);
            }
        }
    }

    vm.cap_begin();
    {
        let mut b257 = Vec::with_capacity(257);
        b257.extend_from_slice(&u);
        b257.push(ext);
        vm.krt(&tmp64, &krt_ids[192..256], -1);
        vm.add(&tmp64, &u[192..256], z, -1, ext as i32);
        vm.krt(&tmp64, &krt_ids[192..256], -1);
        for off in [128usize, 64, 0] {
            let w = 257 - off;
            let p_len = w - 64;
            let mut a_w = Vec::with_capacity(w);
            a_w.extend_from_slice(&tmp64);
            a_w.extend_from_slice(&lam[..p_len]);
            vm.krt(&tmp64, &krt_ids[off..off + 64], -1);
            vm.add(&a_w, &b257[off..257], z, -1, -1);
            vm.sub(&lam[..p_len], &b257[off + 64..257], z, -1, -1);
            vm.krt(&tmp64, &krt_ids[off..off + 64], -1);
        }
    }
    let add_c3a_blk = vm.cap_end();

    vm.play(&add_c3a_blk, false);
    add_cp_257(&mut vm, -1);
    vm.cx(ext, flg);
    vm.x(flg);
    sub_cp_256(&mut vm, flg as i32);
    vm.x(flg);
    vm.cx(ext, flg);
    vm.swap(ext, cbit);
    vm.play(&add_c3a_blk, true);
    vm.cx(ext, cbit);
    vm.play(&add_c3a_blk, false);
    cl.release(&mut |g| vm.rec(g), 25200);

    for _ in 0..256 {
        vm.play(&dbl_blk, true);
    }
    for i in (0..256usize).rev() {
        vm.play(&dbl_blk, false);
        vm.cx(lam[i], cbit);
        add_mod_p_lam(&mut vm, cbit);
        vm.cx(lam[i], cbit);
    }
}

// ===========================================================================
// Canonical `Q = 625` Seam Emitters (strictly `max_q <= 624`)
// ===========================================================================

/// Seam `Scan B -> I2_625`: erase `r_1[110..128]` into `E1_ERASE_BITS_626`, permute to `layout_canonical_625()`.
pub fn emit_seam_b_to_i2_625(out: &mut Vec<Row>) {
    for (j, &b) in E1_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    src.extend_from_slice(&V_LANES_E19_625);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    src.extend_from_slice(&cuts_walkscans_e19::B_OUT_LANES_626);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.push(SIG_LANE_625);
    dst.push(Q626_BIG4_SIGMA);
    emit_lane_permutation_625(&src, &dst, out);
}

/// Seam `E1ScanD -> I4_625`: erase `|v_1|[110..128]` into `F18_ERASE_BITS_626`, permute to `layout_canonical_625()`.
pub fn emit_seam_e1_to_i4_625(out: &mut Vec<Row>) {
    for (j, &b) in F18_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    src.extend(256..512u16);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.push(Q626_BIG4_SIGMA);
    dst.push(Q626_BIG4_SIGMA);
    emit_lane_permutation_625(&src, &dst, out);
}

/// Seam `F18 -> W2_625`: erase `lam[237..256]` into `W2_ENTRY_HMR_E19_626`, permute to `W2_625` entry.
pub fn emit_seam_f18_to_w2_625(out: &mut Vec<Row>) {
    for &(q, b) in &W2_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(0..128u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    dst.extend(256..493u16);
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend_from_slice(&V_LANES_E19_625);
    src.push(Q626_BIG4_SIGMA);
    dst.push(SIG_LANE_625);
    emit_lane_permutation_625(&src, &dst, out);
}

/// Seam `Mid -> W3_625`: erase `lam[237..256]` into `W3_ENTRY_HMR_E19_626`.
pub fn emit_seam_mid_to_w3_625(out: &mut Vec<Row>) {
    for &(q, b) in &W3_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
}

/// Seam `Scan B' -> I10_625`: erase `|v_3|[110..128]` into `E5_ERASE_BITS_626`, permute to `layout_canonical_625()`.
pub fn emit_seam_bp_to_i10_625(out: &mut Vec<Row>) {
    for (j, &b) in E5_ERASE_BITS_626.iter().enumerate() {
        out.push([12, V_LANES_E19_625[110 + j], b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    src.extend(0..128u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    src.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626);
    dst.extend(256..512u16);
    src.extend_from_slice(&V_LANES_E19_625[0..110]);
    dst.extend(512..622u16);
    src.push(SIG_LANE_625);
    dst.push(Q626_BIG4_SIGMA);
    emit_lane_permutation_625(&src, &dst, out);
}

/// Seam `E5ScanDp -> I12_625`: erase `r_3[110..128]` into `FP17_ERASE_BITS_626`, permute to `layout_canonical_625()`.
pub fn emit_seam_e5_to_i12_625(out: &mut Vec<Row>) {
    for (j, &b) in FP17_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    src.extend(256..512u16);
    dst.extend(256..512u16);
    src.extend(0..110u16);
    dst.extend(512..622u16);
    src.push(Q626_BIG4_SIGMA);
    dst.push(Q626_BIG4_SIGMA);
    emit_lane_permutation_625(&src, &dst, out);
}

/// Seam `Fp17 -> W4_625`: erase `m[237..256]` into `W4_ENTRY_HMR_E19_626`, permute to `W4_625` entry.
pub fn emit_seam_fp17_to_w4_625(out: &mut Vec<Row>) {
    for &(q, b) in &W4_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    src.extend(256..493u16);
    dst.extend(256..493u16);
    src.extend(0..128u16);
    dst.extend_from_slice(&V_LANES_E19_625);
    src.push(Q626_BIG4_SIGMA);
    dst.push(SIG_LANE_625);
    emit_lane_permutation_625(&src, &dst, out);
}

/// Default `G_CAP = 0` bitmask for `Q = 625`: `7` (all 3 WalkScans: Scan I, Scan B', Scan I').
pub const DEFAULT_WS_GCAP0_MASK_625: u8 = 7;

pub fn resolve_ws_gcap0_mask_625() -> u8 {
    std::env::var("Q625_WS_GCAP0_MASK")
        .ok()
        .and_then(|s| s.parse::<u8>().ok())
        .unwrap_or(DEFAULT_WS_GCAP0_MASK_625)
}

pub const DEFAULT_ROW_A_MBU_CAP_625: u64 = 0;

pub fn resolve_row_a_mbu_cap_625() -> u64 {
    std::env::var("Q625_ROW_A_CAP")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(DEFAULT_ROW_A_MBU_CAP_625)
}

pub fn resolve_walk_cfg_625() -> walkpair_k5::WalkConfig {
    match std::env::var("Q625_WALK_CFG").ok().as_deref() {
        Some("c16_k123") => walkpair_k5::WalkConfig::n256_q626_tail([16, 16, 16, 16, 16, 16], 123),
        Some("c18_k123") => walkpair_k5::WalkConfig::n256_q626_c18_k123(),
        Some("sel242018") => walkpair_k5::WalkConfig::n256_q626_tail([24, 20, 20, 20, 18, 18], 123),
        Some("sel242020") => walkpair_k5::WalkConfig::n256_q626_tail([24, 20, 20, 20, 16, 16], 123),
        _ => walkpair_k5::WalkConfig::n256_q626_c20_k123(),
    }
}

/// Stream the entire `Q = 625` (`max_q <= 624`) circuit (`Patch(0)` -> `Patch(15)[1053..]`, excluding 96-row tail)
/// through bounded-RSS `StreamPostPass(width=625)` with `OPT_OUTER_CTRL_LOAN = true` & `WS_GCAP0_MASK = 7`.
pub fn stream_circuit_625<S: BigScanF18E5Slots, B: Big4_625Slots, F: FnMut(&[Row])>(
    slots: &mut S,
    big4: &mut B,
    cfg: StreamPostConfig,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    assert_eq!(cfg.max_width, TARGET_WIDTH_625, "stream_circuit_625 requires max_width==625");

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
    post_pass::set_pp_ops_clean(true);

    let walk_cfg = resolve_walk_cfg_625();
    let ws_gcap0_mask = resolve_ws_gcap0_mask_625();
    let lay = layout_canonical_625();
    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(TARGET_WIDTH_625);
            sp.push_slice(&rows);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: TARGET_WIDTH_625 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(TARGET_WIDTH_625);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: TARGET_WIDTH_625 });
        }};
    }

    // 1. Patch(0) (<= 559 Q; leaves PushCondition(b768) OPEN)
    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    // 2. Walk 1 (Q=625, Sym-(128,128), k=0..127 3h)
    push_stream!("seg01_Walk1_625", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_625);
        emit_w1_k5_e19_625(&mut e, walk_cfg);
    });
    // 3. Scan B (Q=625)
    push_stream!("seg02_ScanB_625", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_b_626_sym128(emit);
    });
    // 4. Seam B -> I2 + I2_625 + CNEG_625
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_b_to_i2_625(&mut g);
        push_vec!("seg03_Seam_B_to_I2_625", g);
    }
    {
        let i2 = big4.emit_i2_625();
        push_vec!("seg04_ITEM2_625", i2);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_625(Q626_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        push_vec!("seg05_CNEG_I2_625", cneg);
    }
    // 5. E1ScanD_625
    push_stream!("seg06_E1ScanD_625", |emit: &mut dyn FnMut(Row)| {
        bigscan_e1_fp17_626::emit_e1_scan_d_626_from_cl0(emit);
    });
    // 6. Seam E1 -> I4 + I4_625
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e1_to_i4_625(&mut g);
        push_vec!("seg07_Seam_E1_to_I4_625", g);
    }
    {
        let i4 = big4.emit_i4_625();
        push_vec!("seg08_ITEM4_625", i4);
    }
    // 7. F18_625
    push_stream!("seg09_F18_625", |emit: &mut dyn FnMut(Row)| {
        slots.emit_f18_626(emit);
    });
    // 8. Seam F18 -> W2 + W2_625 (no carry16!) + Scan I_625 (reclaims q532!)
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_f18_to_w2_625(&mut g);
        push_vec!("seg10_Seam_F18_to_W2_625", g);
    }
    push_stream!("seg11_Walk2_625", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_625);
        emit_w2_k5_e19_625_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg12_ScanI_625", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_i_626_gcap(emit, (ws_gcap0_mask & 1) != 0);
    });
    // 9. Clean-room Mid_625 (no carry16!) + Seam Mid -> W3
    push_stream!("seg13_Mid_u1_to_zdiff_625", |emit: &mut dyn FnMut(Row)| {
        emit_mid_u1_to_zdiff_625(emit);
    });
    {
        let mut g = Vec::with_capacity(32);
        emit_seam_mid_to_w3_625(&mut g);
        push_vec!("seg14_Seam_Mid_to_W3_625", g);
    }
    // 10. Walk 3 + Scan B'_625
    push_stream!("seg15_Walk3_625", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_625);
        emit_w3_k5_e19_625_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg16_ScanBp_625", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_bp_626_sym128_gcap(emit, (ws_gcap0_mask & 2) != 0);
    });
    // 11. Seam B' -> I10 + I10_625
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_bp_to_i10_625(&mut g);
        push_vec!("seg17_Seam_Bp_to_I10_625", g);
    }
    {
        let i10 = big4.emit_i10_625();
        push_vec!("seg18_ITEM10_625", i10);
    }
    // 12. E5ScanDp_625
    push_stream!("seg19_E5ScanDp_625", |emit: &mut dyn FnMut(Row)| {
        slots.emit_e5_626(emit);
    });
    // 13. Seam E5 -> I12 + I12_625 + X(622)+CNEG_625+X(622)
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e5_to_i12_625(&mut g);
        push_vec!("seg20_Seam_E5_to_I12_625", g);
    }
    {
        let i12 = big4.emit_i12_625();
        push_vec!("seg21_ITEM12_625", i12);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q626_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_625(Q626_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        cneg.push([6, Q626_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12_625", cneg);
    }
    // 14. Fp17_625
    push_stream!("seg23_Fp17_625", |emit: &mut dyn FnMut(Row)| {
        bigscan_e1_fp17_626::emit_fp17_626_from_cl0(emit);
    });
    // 15. Seam Fp17 -> W4 + W4_625 + Scan I'_625
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_fp17_to_w4_625(&mut g);
        push_vec!("seg24_Seam_Fp17_to_W4_625", g);
    }
    push_stream!("seg25_Walk4_625", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_625);
        emit_w4_k5_e19_625_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg26_ScanIp_625", |emit: &mut dyn FnMut(Row)| {
        if (ws_gcap0_mask & 4) != 0 {
            // ScanIp_625_TIGHT (br41/B41/t34, 0 Hmr, max_q=624): 224/262,144 paired union (PD_proj+1SE=8.110).
            cuts_walkscans_e19::emit_ip_626_cfg(emit, 41, 41, 34, 0, 0);
        } else {
            cuts_walkscans_e19::emit_ip_626_gcap(emit, false);
        }
    });
    // 16. Patch(15)[1053..] finish (<= 548 Q, clean q512..625 = |0> entry, closes PushCondition(b768)!)
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15_625", p15);
    }

    let post = sp.finish();
    post_pass::set_pp_ops_clean(false);
    walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);

    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < TARGET_WIDTH_625 as u16, "stream_circuit_625: post max_q={} >= 625", post.max_q);
    assert!(post.max_bit <= 65534, "stream_circuit_625: post max_bit={} > 65534", post.max_bit);
    StreamCircuitReport {
        post,
        pieces,
        use_r2_spare: false,
        use_r3_spare: false,
    }
}

/// Streaming `Q = 625` circuit builder directly to `OpsWriter::create_default()`.
pub fn build_625_streaming_to_ops_writer<S: BigScanF18E5Slots, B: Big4_625Slots>(
    slots: &mut S,
    big4: &mut B,
) -> (StreamCircuitReport, algebra::Stats) {
    use std::sync::{atomic::Ordering, mpsc};
    let t0 = std::time::Instant::now();
    let threads = std::env::var("POST_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or(4);
    let row_a_cap = resolve_row_a_mbu_cap_625();
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(row_a_cap, Ordering::Relaxed);
    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_625,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: std::env::var_os("POST_LOG").is_some(),
        ..StreamPostConfig::default()
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);

    let (report, alg_stats, row_a_stats, tail_stats, fold_stats) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new()
            .name("q625-prod-alg".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_625, |rows: &[Row]| {
                    if !rows.is_empty() {
                        tx_rowa.send(rows.to_vec()).expect("tx_rowa");
                    }
                });
                while let Ok(chunk) = rx_alg.recv() {
                    alg.push_slice(&chunk);
                }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .name("q625-prod-rowa".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_625, |rows: &[Row]| {
                    if !rows.is_empty() {
                        tx_tail.send(rows.to_vec()).expect("tx_tail");
                    }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_tail_fold = std::thread::Builder::new()
            .name("q625-prod-tailfold".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (tail_stats, fold_stats) = {
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            tx_ops.send(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536))).expect("tx_ops");
                        }
                    });
                    let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| {
                        fold.push_rows(rows);
                    });
                    while let Ok(chunk) = rx_tail.recv() {
                        tail_sink.push_slice(&chunk);
                    }
                    let t_st = tail_sink.finish();
                    let f_st = fold.finish();
                    if !op_buf.is_empty() {
                        tx_ops.send(op_buf).expect("tx_ops final");
                    }
                    (t_st, f_st)
                };
                drop(tx_ops);
                (tail_stats, fold_stats)
            })
            .expect("spawn h_tail_fold");

        let h_writer = std::thread::Builder::new()
            .name("q625-prod-writer".into())
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut writer = crate::ops_io::OpsWriter::create_default().expect("OpsWriter::create_default");
                while let Ok(ops) = rx_ops.recv() {
                    for op in &ops {
                        writer.push(op).expect("OpsWriter::push");
                    }
                }
                let tail = post_pass::tail_rows();
                for &r in &tail {
                    writer.push(&row_to_op(r)).expect("OpsWriter::push tail");
                }
                writer.finish().expect("OpsWriter::finish");
            })
            .expect("spawn h_writer");

        let report = stream_circuit_625(slots, big4, cfg, |chunk: &[Row]| {
            if !chunk.is_empty() {
                tx_alg.send(chunk.to_vec()).expect("tx_alg");
            }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, fold_stats) = h_tail_fold.join().expect("h_tail_fold");
        h_writer.join().expect("h_writer");
        (report, alg_stats, row_a_stats, tail_stats, fold_stats)
    });
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);

    let tail_len = post_pass::tail_rows().len() as u64;
    let final_total = fold_stats.out_ops + tail_len;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    eprintln!(
        "\n=== BUILD_625_STREAMING COMPLETE ({:.2}s, threads={}, ws_gcap0_mask={}, row_a_cap={}) ===",
        t0.elapsed().as_secs_f64(),
        threads,
        resolve_ws_gcap0_mask_625(),
        row_a_cap
    );
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  post_pass : raw={} -> post={} ccx={} hmr={} chunks={} max_q={} max_bit={}",
        report.post.raw_ops, report.post.post_ops, report.post.post_ccx, report.post.post_hmr,
        report.post.chunks, report.post.max_q, report.post.max_bit
    );
    eprintln!(
        "  algebra   : in={} -> out={} (dropped={}) | row_a_post: out={} | tail_schn: out={}",
        alg_stats.in_rows, alg_stats.out_rows, alg_stats.in_rows.saturating_sub(alg_stats.out_rows),
        row_a_stats.out_rows, tail_stats.out_rows
    );
    eprintln!(
        "  FINAL 625Q: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total, tail_len, static_t, fold_stats.out_ccx, fold_stats.out_ccz,
        fold_stats.out_hmr, fold_stats.max_q + 1, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth
    );
    assert_eq!(fold_stats.max_q, 624, "build_625: expected exact max_q==624 (625Q), got {}", fold_stats.max_q);
    assert!(fold_stats.max_bit <= 65534, "build_625: max_bit={} > 65534", fold_stats.max_bit);
    assert_eq!(fold_stats.depth, 0, "build_625: final depth={} != 0", fold_stats.depth);
    assert!(final_total <= HARD_OP_CAP_625, "build_625: final_total={} > {}!", final_total, HARD_OP_CAP_625);
    (report, alg_stats)
}

/// Live 3-Simulator whole-circuit `Q = 625` (`max_q == 624`) verification harness:
/// Sim A (`b768=all-1s` 64/64 EC), Sim B (`b768=0` exact identity), Sim C (`b768=0xaaaa` 32/32 mixed).
pub fn run_whole_circuit_625_3sim<S: BigScanF18E5Slots, B: Big4_625Slots>(
    slots: &mut S,
    big4: &mut B,
) {
    use crate::circuit::{BitId, OperationType, QubitId};
    use crate::sim::{SimExecState, Simulator};
    use alloy_primitives::U256;
    use quantum_ecc::eval_stream::generate_test_points;
    use sha3::{
        digest::{ExtendableOutput, Update},
        Shake256,
    };
    use std::sync::{atomic::Ordering, mpsc, Arc};
    use std::time::Instant;

    let xof_seeded = |tag: &[u8]| {
        let mut h = Shake256::default();
        h.update(tag);
        h.finalize_xof()
    };

    let t0 = Instant::now();
    let threads = std::env::var("POST_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(4);

    let mut xof_pts = xof_seeded(b"q625-whole-circuit-3sim-live-v1");
    let pts = Arc::new(generate_test_points(&mut xof_pts, 64, 4));
    assert!(pts.targets.len() >= 64);

    let tail_rows = Arc::new(post_pass::tail_rows());
    let row_a_cap = resolve_row_a_mbu_cap_625();
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(row_a_cap, Ordering::Relaxed);

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_625,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: std::env::var_os("POST_LOG").is_some(),
        ..StreamPostConfig::default()
    };

    struct SimOut {
        qubits: Vec<u64>,
        bits: Vec<u64>,
        phase: u64,
        reg_q: [Vec<QubitId>; 2],
        snap_q: Vec<u64>,
        snap_ph: u64,
        b768_injected: bool,
    }

    let spawn_sim = |tag: &'static [u8],
                     b768_override: Option<u64>,
                     rx: mpsc::Receiver<Arc<Vec<crate::circuit::Op>>>,
                     pts_c: Arc<quantum_ecc::eval_stream::TestPoints>,
                     tail_c: Arc<Vec<Row>>|
     -> std::thread::JoinHandle<SimOut> {
        std::thread::Builder::new()
            .name(format!("sim-{}", std::str::from_utf8(tag).unwrap_or("x")))
            .stack_size(16 << 20)
            .spawn(move || {
                let mut h = Shake256::default();
                h.update(tag);
                let mut xof = h.finalize_xof();
                let mut sim = Simulator::new(TARGET_WIDTH_625, 65_535, &mut xof);
                let mut exec = SimExecState::new();
                let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
                let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
                let mut initialized = false;
                let mut b768_injected = false;
                let mut sim_cond_depth = 0usize;
                let mut sim_rows_seen = 0usize;
                let mut snap_q = vec![0u64; TARGET_WIDTH_625];
                let mut snap_ph = 0u64;

                while let Ok(buf) = rx.recv() {
                    if buf.is_empty() { continue; }
                    if !initialized {
                        for op in buf.iter().take(2000) {
                            if op.kind == OperationType::AppendToRegister {
                                let ri = op.r_target.0 as usize;
                                if op.q_target.0 != u64::MAX && ri < 2 { reg_q[ri].push(op.q_target); }
                                if op.c_target.0 != u64::MAX && (2..4).contains(&ri) { reg_c[ri - 2].push(op.c_target); }
                            }
                        }
                        assert_eq!(reg_q[0].len(), 256); assert_eq!(reg_q[1].len(), 256);
                        assert_eq!(reg_c[0].len(), 256); assert_eq!(reg_c[1].len(), 256);
                        for s in 0..64 {
                            let mask = 1u64 << s;
                            for b in 0..256 {
                                if pts_c.targets[s].0.bit(b) { sim.qubits[reg_q[0][b].0 as usize] |= mask; }
                                if pts_c.targets[s].1.bit(b) { sim.qubits[reg_q[1][b].0 as usize] |= mask; }
                                if pts_c.offsets[s].0.bit(b) { sim.bits[reg_c[0][b].0 as usize] |= mask; }
                                if pts_c.offsets[s].1.bit(b) { sim.bits[reg_c[1][b].0 as usize] |= mask; }
                            }
                        }
                        initialized = true;
                    }
                    if !b768_injected {
                        let mut pos_b768: Option<usize> = None;
                        for (i, op) in buf.iter().enumerate() {
                            if op.kind == OperationType::PushCondition {
                                if sim_cond_depth == 0 && sim_rows_seen + i >= 15_000_000 && op.c_condition == BitId(768) {
                                    pos_b768 = Some(i);
                                    sim_cond_depth += 1;
                                    break;
                                }
                                sim_cond_depth += 1;
                            } else if op.kind == OperationType::PopCondition {
                                sim_cond_depth = sim_cond_depth.checked_sub(1).expect("Patch(0) unmatched Pop");
                            }
                        }
                        sim_rows_seen += buf.len();
                        if let Some(pos_push) = pos_b768 {
                            sim.apply_chunk(&mut exec, buf[..pos_push].iter());
                            assert_eq!(sim.bits[768], u64::MAX, "distinct EC inputs should set b768=all-1s");
                            snap_q.copy_from_slice(&sim.qubits);
                            snap_ph = sim.phase;
                            if let Some(ov) = b768_override {
                                sim.bits[768] = ov;
                            }
                            sim.apply_chunk(&mut exec, buf[pos_push..].iter());
                            b768_injected = true;
                        } else {
                            sim.apply_chunk(&mut exec, buf.iter());
                        }
                    } else {
                        sim.apply_chunk(&mut exec, buf.iter());
                    }
                }
                let mut tbuf = Vec::with_capacity(tail_c.len());
                for &r in tail_c.iter() { tbuf.push(row_to_op(r)); }
                sim.apply_chunk(&mut exec, tbuf.iter());
                SimOut {
                    qubits: sim.qubits,
                    bits: sim.bits,
                    phase: sim.phase,
                    reg_q,
                    snap_q,
                    snap_ph,
                    b768_injected,
                }
            })
            .expect("spawn sim thread")
    };

    let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(16);
    let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(4);
    let (tx_sa, rx_sa) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sb, rx_sb) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);
    let (tx_sc, rx_sc) = mpsc::sync_channel::<Arc<Vec<crate::circuit::Op>>>(8);

    let h_sim_a = spawn_sim(b"q625-3sim-a", None, rx_sa, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_b = spawn_sim(b"q625-3sim-b", Some(0u64), rx_sb, Arc::clone(&pts), Arc::clone(&tail_rows));
    let h_sim_c = spawn_sim(b"q625-3sim-c", Some(0xaaaa_aaaa_aaaa_aaaa_u64), rx_sc, Arc::clone(&pts), Arc::clone(&tail_rows));

    let mut b65532_touched = 0usize;
    let (report, alg_stats, row_a_stats, tail_stats, fold_stats) = std::thread::scope(|sc| {
        let h_alg = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_625, |rows: &[Row]| {
                    if !rows.is_empty() {
                        tx_rowa.send(rows.to_vec()).expect("tx_rowa");
                    }
                });
                while let Ok(chunk) = rx_alg.recv() {
                    alg.push_slice(&chunk);
                }
                let (st, _, _) = alg.finish();
                drop(tx_rowa);
                st
            })
            .expect("spawn h_alg");

        let h_rowa = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_625, |rows: &[Row]| {
                    if !rows.is_empty() {
                        tx_tail.send(rows.to_vec()).expect("tx_tail");
                    }
                });
                drop(tx_tail);
                st
            })
            .expect("spawn h_rowa");

        let h_tail_fold = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let send_all = |buf: Vec<crate::circuit::Op>| {
                    if buf.is_empty() { return; }
                    let arc = Arc::new(buf);
                    tx_sa.send(Arc::clone(&arc)).expect("tx_sa");
                    tx_sb.send(Arc::clone(&arc)).expect("tx_sb");
                    tx_sc.send(arc).expect("tx_sc");
                };
                let (tail_stats, fold_stats) = {
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new(|op: &crate::circuit::Op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            let full = std::mem::replace(&mut op_buf, Vec::with_capacity(65_536));
                            send_all(full);
                        }
                    });
                    let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| {
                        fold.push_rows(rows);
                    });
                    while let Ok(chunk) = rx_tail.recv() {
                        tail_sink.push_slice(&chunk);
                    }
                    let t_st = tail_sink.finish();
                    let f_st = fold.finish();
                    send_all(op_buf);
                    (t_st, f_st)
                };
                drop(tx_sa);
                drop(tx_sb);
                drop(tx_sc);
                (tail_stats, fold_stats)
            })
            .expect("spawn h_tail_fold");

        let report = stream_circuit_625(slots, big4, cfg, |chunk: &[Row]| {
            for &r in chunk {
                if r.contains(&65532) {
                    b65532_touched += 1;
                }
            }
            if !chunk.is_empty() {
                tx_alg.send(chunk.to_vec()).expect("tx_alg");
            }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, fold_stats) = h_tail_fold.join().expect("h_tail_fold");
        (report, alg_stats, row_a_stats, tail_stats, fold_stats)
    });
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);

    let sim_a = h_sim_a.join().expect("h_sim_a");
    let sim_b = h_sim_b.join().expect("h_sim_b");
    let sim_c = h_sim_c.join().expect("h_sim_c");
    assert!(sim_a.b768_injected && sim_b.b768_injected && sim_c.b768_injected, "never observed Patch(0) open PushCondition(b768)!");
    let reg_q = &sim_a.reg_q;
    let snap_b_after_p0_q = &sim_b.snap_q;
    let snap_b_after_p0_ph = sim_b.snap_ph;
    let snap_c_after_p0_q = &sim_c.snap_q;
    let snap_c_after_p0_ph = sim_c.snap_ph;
    let tail = &*tail_rows;

    let mut is_out_q = [false; TARGET_WIDTH_625];
    for b in 0..256 {
        is_out_q[reg_q[0][b].0 as usize] = true;
        is_out_q[reg_q[1][b].0 as usize] = true;
    }
    let check_ec = |sim: &SimOut| -> u64 {
        let mut pm = 0u64;
        for s in 0..64 {
            let mut gx = U256::ZERO;
            let mut gy = U256::ZERO;
            for b in 0..256 {
                if (sim.qubits[reg_q[0][b].0 as usize] >> s) & 1 != 0 { gx.set_bit(b, true); }
                if (sim.qubits[reg_q[1][b].0 as usize] >> s) & 1 != 0 { gy.set_bit(b, true); }
            }
            if gx == pts.expected[s].0 && gy == pts.expected[s].1 {
                pm |= 1u64 << s;
            }
        }
        pm
    };

    let pm_a = check_ec(&sim_a);
    let ph_err_a = (sim_a.phase & pm_a).count_ones();
    let anc_err_a: usize = (0..TARGET_WIDTH_625)
        .filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0)
        .count();
    let dirty_a_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_62550: u64 = sim_a.bits[62_550];
    let dirty_a_walk: u64 = (62_552..=63_220).fold(0u64, |a, b| a | sim_a.bits[b]);
    let dirty_a_63999: u64 = sim_a.bits[63_999];
    let dirty_a_65500: u64 = sim_a.bits[65_500] | sim_a.bits[65_501];
    let dirty_a_65532: u64 = sim_a.bits[65_532];
    let dirty_a_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_a.bits[b]);

    let mut leak_b_q = 0u64;
    for q in 0..TARGET_WIDTH_625 {
        leak_b_q |= sim_b.qubits[q] ^ snap_b_after_p0_q[q];
    }
    let leak_b_ph = sim_b.phase ^ snap_b_after_p0_ph;
    let dirty_b_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_b.bits[b]);
    let dirty_b_62550: u64 = sim_b.bits[62_550];
    let dirty_b_walk: u64 = (62_552..=63_220).fold(0u64, |a, b| a | sim_b.bits[b]);
    let dirty_b_63999: u64 = sim_b.bits[63_999];
    let dirty_b_65500: u64 = sim_b.bits[65_500] | sim_b.bits[65_501];
    let dirty_b_65532: u64 = sim_b.bits[65_532];
    let dirty_b_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_b.bits[b]);

    let en_c: u64 = 0xaaaa_aaaa_aaaa_aaaa;
    let dis_c: u64 = !en_c;
    let pm_c = check_ec(&sim_c) & en_c;
    let ph_err_c = (sim_c.phase & pm_c).count_ones();
    let anc_err_c: usize = (0..TARGET_WIDTH_625)
        .filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0)
        .count();
    let mut leak_c_dis_q = 0u64;
    for q in 0..TARGET_WIDTH_625 {
        leak_c_dis_q |= (sim_c.qubits[q] ^ snap_c_after_p0_q[q]) & dis_c;
    }
    let leak_c_dis_ph = (sim_c.phase ^ snap_c_after_p0_ph) & dis_c;
    let dirty_c_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_62550: u64 = sim_c.bits[62_550];
    let dirty_c_walk: u64 = (62_552..=63_220).fold(0u64, |a, b| a | sim_c.bits[b]);
    let dirty_c_63999: u64 = sim_c.bits[63_999];
    let dirty_c_65500: u64 = sim_c.bits[65_500] | sim_c.bits[65_501];
    let dirty_c_65532: u64 = sim_c.bits[65_532];
    let dirty_c_hi: u64 = (65_032..=65_534).fold(0u64, |a, b| a | sim_c.bits[b]);

    let final_total = fold_stats.out_ops + tail.len() as u64;
    eprintln!("\n=== [M] Q=625 WHOLE-CIRCUIT 3-SIM LIVE VERIFICATION ({:.1}s) ===", t0.elapsed().as_secs_f64());
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} -> tail={} -> FINAL={} (+{} tail) | T={} (ccx={} ccz={}) | hmr={} | Q={} (max_q={}) | max_bit={} | depth={} | b65532_up={}",
        report.post.raw_ops, report.post.post_ops, alg_stats.out_rows, row_a_stats.out_rows, tail_stats.out_rows,
        final_total, tail.len(), fold_stats.out_ccx + fold_stats.out_ccz, fold_stats.out_ccx, fold_stats.out_ccz,
        fold_stats.out_hmr, fold_stats.max_q + 1, fold_stats.max_q, fold_stats.max_bit, fold_stats.depth, b65532_touched
    );
    eprintln!(
        "  SIM A (b768=all-1s): PASS={}/64 ph_err={} anc_err={} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63220={:#x} cl_63999={:#x} cl_65532={:#x}",
        pm_a.count_ones(), ph_err_a, anc_err_a, dirty_a_b512, dirty_a_62550, dirty_a_walk, dirty_a_63999, dirty_a_65532
    );
    eprintln!(
        "  SIM B (b768=0x0000): q_leak={:#x} ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63220={:#x} cl_63999={:#x} cl_65532={:#x}",
        leak_b_q, leak_b_ph, dirty_b_b512, dirty_b_62550, dirty_b_walk, dirty_b_63999, dirty_b_65532
    );
    eprintln!(
        "  SIM C (b768=0xaaaa): PASS={}/32 ph_err={} anc_err={} | dis_q_leak={:#x} dis_ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63220={:#x} cl_63999={:#x} cl_65532={:#x}",
        pm_c.count_ones(), ph_err_c, anc_err_c, leak_c_dis_q, leak_c_dis_ph, dirty_c_b512, dirty_c_62550, dirty_c_walk, dirty_c_63999, dirty_c_65532
    );

    assert_eq!(fold_stats.max_q, 624, "max_q must be exact 624 (625Q)!");
    assert!(fold_stats.max_bit <= 65534, "max_bit > 65534!");
    assert_eq!(fold_stats.depth, 0, "final depth != 0!");
    assert_eq!(b65532_touched, 0, "reserved bit 65532 touched upstream of RowAChainSink!");
    assert!(pm_a.count_ones() >= 62, "Sim A PASS too low: {}/64", pm_a.count_ones());
    assert_eq!(ph_err_a, 0, "Sim A phase error!");
    assert_eq!(anc_err_a, 0, "Sim A ancilla error!");
    assert_eq!(dirty_a_b512, 0, "Sim A dirty b512..=9985!");
    assert_eq!(dirty_a_62550, 0, "Sim A dirty b62550!");
    assert_eq!(dirty_a_walk, 0, "Sim A dirty b62552..=63220!");
    assert_eq!(dirty_a_63999, 0, "Sim A dirty b63999!");
    assert_eq!(dirty_a_65500, 0, "Sim A dirty b65500/65501!");
    assert_eq!(dirty_a_65532, 0, "Sim A dirty b65532!");
    assert_eq!(dirty_a_hi, 0, "Sim A dirty b65032..=65534!");
    assert_eq!(leak_b_q, 0, "Sim B qubit leak!");
    assert_eq!(leak_b_ph, 0, "Sim B phase leak!");
    assert_eq!(dirty_b_b512, 0, "Sim B dirty b512..=9985!");
    assert_eq!(dirty_b_62550, 0, "Sim B dirty b62550!");
    assert_eq!(dirty_b_walk, 0, "Sim B dirty b62552..=63220!");
    assert_eq!(dirty_b_63999, 0, "Sim B dirty b63999!");
    assert_eq!(dirty_b_65500, 0, "Sim B dirty b65500/65501!");
    assert_eq!(dirty_b_65532, 0, "Sim B dirty b65532!");
    assert_eq!(dirty_b_hi, 0, "Sim B dirty b65032..=65534!");
    assert!(pm_c.count_ones() >= 30, "Sim C enabled PASS too low: {}/32", pm_c.count_ones());
    assert_eq!(ph_err_c, 0, "Sim C phase error!");
    assert_eq!(anc_err_c, 0, "Sim C ancilla error!");
    assert_eq!(leak_c_dis_q, 0, "Sim C disabled qubit leak!");
    assert_eq!(leak_c_dis_ph, 0, "Sim C disabled phase leak!");
    assert_eq!(dirty_c_b512, 0, "Sim C dirty b512..=9985!");
    assert_eq!(dirty_c_62550, 0, "Sim C dirty b62550!");
    assert_eq!(dirty_c_walk, 0, "Sim C dirty b62552..=63220!");
    assert_eq!(dirty_c_63999, 0, "Sim C dirty b63999!");
    assert_eq!(dirty_c_65500, 0, "Sim C dirty b65500/65501!");
    assert_eq!(dirty_c_65532, 0, "Sim C dirty b65532!");
    assert_eq!(dirty_c_hi, 0, "Sim C dirty b65032..=65534!");
    eprintln!("WHOLE_CIRCUIT_625_3SIM_PASS");
}

/// Production `Q = 625` Big-4 slots (`I2_625` iter4 + `I4_625_s2spare` r>=8, exact `C = 130`, `max_q = 624`).
pub struct Prod625Big4Slots;

impl Big4_625Slots for Prod625Big4Slots {
    fn emit_i2_625(&mut self) -> Vec<Row> {
        wired_i2_625().0
    }
    fn emit_i4_625(&mut self) -> Vec<Row> {
        wired_i4_625_s2spare().0
    }
    fn emit_i10_625(&mut self) -> Vec<Row> {
        wired_i10_625().0
    }
    fn emit_i12_625(&mut self) -> Vec<Row> {
        wired_i12_625_s2spare().0
    }
}

/// Production entrypoint for `Q = 625` (`max_q == 624`) streaming circuit builder.
pub fn build_625_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats) {
    std::thread::Builder::new()
        .name("q625-prod-main".into())
        .stack_size(32 << 20)
        .spawn(|| {
            let mut scan_slots = Prod626Slots;
            let mut big4_slots = Prod625Big4Slots;
            build_625_streaming_to_ops_writer(&mut scan_slots, &mut big4_slots)
        })
        .expect("spawn q625-prod-main")
        .join()
        .expect("q625-prod-main panicked")
}

/// Convenience helper for production `Prod626Slots` (after `scans-v4+` patch is applied).
pub fn prod_625_scan_slots() -> Prod626Slots {
    Prod626Slots
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, row_to_op};
    use crate::sim::{SimExecState, Simulator};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn secp256k1_p() -> U256 {
        U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
    }

    fn secp256k1_curve() -> WeierstrassEllipticCurve {
        WeierstrassEllipticCurve {
            modulus: secp256k1_p(),
            a: U256::from(0),
            b: U256::from(7),
            gx: U256::from_str_radix("79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798", 16).unwrap(),
            gy: U256::from_str_radix("483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8", 16).unwrap(),
            order: U256::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap(),
        }
    }

    fn xof_seeded(tag: &[u8]) -> sha3::Shake256Reader {
        let mut h = Shake256::default();
        h.update(tag);
        h.finalize_xof()
    }

    fn sim_rows<R: XofReader>(s: &mut Simulator<'_, R>, st: &mut SimExecState, rows: &[Row]) {
        let mut buf = Vec::with_capacity(65_536);
        for chunk in rows.chunks(65_536) {
            buf.clear();
            for &r in chunk { buf.push(row_to_op(r)); }
            s.apply_chunk(st, buf.iter());
        }
    }

    fn pack_u256(vals: &[U256; 64], lanes: &[u16], dst: &mut [u64]) {
        for (bit_i, &q) in lanes.iter().enumerate() {
            let mut w = 0u64;
            for shot in 0..64 {
                if vals[shot].bit(bit_i) { w |= 1u64 << shot; }
            }
            dst[q as usize] = w;
        }
    }

    fn unpack_u256(lanes: &[u16], src: &[u64]) -> [U256; 64] {
        let mut out = [U256::ZERO; 64];
        for shot in 0..64 {
            let mut limbs = [0u64; 4];
            for (bit_i, &q) in lanes.iter().enumerate() {
                if ((src[q as usize] >> shot) & 1) != 0 {
                    limbs[bit_i / 64] |= 1u64 << (bit_i % 64);
                }
            }
            out[shot] = U256::from_limbs(limbs);
        }
        out
    }

    #[test]
    #[ignore]
    fn verify_mid_cneg_and_seams_625() {
        let p = secp256k1_p();
        let c = secp256k1_curve();
        let mut xof = xof_seeded(b"q625-mid-cneg-seams-64");
        let mut u1 = [U256::ZERO; 64];
        let mut lam = [U256::ZERO; 64];
        let mut a_s = [U256::ZERO; 64];
        let mut z_want = [U256::ZERO; 64];
        let mut n = 0usize;
        while n < 64 {
            let mut b1 = [0u8; 32];
            let mut b2 = [0u8; 32];
            xof.read(&mut b1);
            xof.read(&mut b2);
            let k1 = U256::from_le_bytes(b1) % c.order;
            let k2 = U256::from_le_bytes(b2) % c.order;
            if k1.is_zero() || k2.is_zero() { continue; }
            let p1 = c.mul(c.gx, c.gy, k1);
            let p2 = c.mul(c.gx, c.gy, k2);
            if p1.0 == p2.0 { continue; }
            let p3 = c.add(p1.0, p1.1, p2.0, p2.1);
            u1[n] = if p1.0 >= p2.0 { p1.0 - p2.0 } else { p - (p2.0 - p1.0) };
            let w = if p1.1 >= p2.1 { p1.1 - p2.1 } else { p - (p2.1 - p1.1) };
            let exp = p - U256::from(2);
            let mut base = u1[n] % p;
            let mut inv = U256::from(1);
            for i in 0..256 {
                if exp.bit(i) { inv = inv.mul_mod(base, p); }
                base = base.mul_mod(base, p);
            }
            lam[n] = w.mul_mod(inv, p);
            a_s[n] = p2.0;
            z_want[n] = if p3.0 >= p2.0 { p3.0 - p2.0 } else { p - (p2.0 - p3.0) };
            n += 1;
        }

        // 1. Mid_625 (no carry16, max_q <= 624):
        let mut mid_rows = Vec::new();
        emit_mid_u1_to_zdiff_625(&mut |r| mid_rows.push(r));
        let ms = cuts::piece_stats(&mid_rows);
        assert!(ms.max_q.unwrap() < 625, "Mid_625 max_q >= 625: {:?}", ms.max_q);
        assert_eq!(ms.hmr, 0);
        let mut sx = xof_seeded(b"q625-mid-sim");
        let mut sim = Simulator::new(625, 65536, &mut sx);
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        pack_u256(&a_s, &q0_256, &mut sim.bits);
        pack_u256(&u1, &q0_256, &mut sim.qubits);
        pack_u256(&lam, &q256_512, &mut sim.qubits);
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &mid_rows);
        assert_eq!(sim.phase, 0);
        assert_eq!(unpack_u256(&q0_256, &sim.qubits), z_want);
        assert_eq!(unpack_u256(&q256_512, &sim.qubits), lam);
        for q in 512..625 { assert_eq!(sim.qubits[q], 0, "Mid_625 dirty q{q}"); }
        for b in 25200..51700 { assert_eq!(sim.bits[b], 0, "Mid_625 dirty bit {b}"); }
        eprintln!("[M] Mid_625 64/64 PASS | ops={} ccx={} max_q={}", ms.ops, ms.ccx, ms.max_q.unwrap());

        // 2. CNEG_625 (max_q <= 624):
        let lay = layout_canonical_625();
        let mut cneg_rows = Vec::new();
        emit_cneg_mod_p_625(Q626_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg_rows);
        let cs = cuts::piece_stats(&cneg_rows);
        assert!(cs.max_q.unwrap() < 625);
        assert_eq!(cs.hmr, 0);
        let mut sx2 = xof_seeded(b"q625-cneg-sim");
        let mut sim2 = Simulator::new(625, 65536, &mut sx2);
        pack_u256(&lam, &lay.y, &mut sim2.qubits);
        pack_u256(&u1, &lay.r, &mut sim2.qubits);
        let sig_mask = 0x55aa_33cc_f00f_1234u64;
        sim2.qubits[Q626_BIG4_SIGMA as usize] = sig_mask;
        let init_r: Vec<u64> = lay.r.iter().map(|&q| sim2.qubits[q as usize]).collect();
        let mut st2 = SimExecState::new();
        sim_rows(&mut sim2, &mut st2, &cneg_rows);
        assert_eq!(sim2.phase, 0);
        let gy = unpack_u256(&lay.y, &sim2.qubits);
        for s in 0..64 {
            let want = if ((sig_mask >> s) & 1) != 0 && !lam[s].is_zero() { p - lam[s] } else { lam[s] };
            assert_eq!(gy[s], want, "CNEG_625 mismatch shot {s}");
        }
        for (i, &q) in lay.r.iter().enumerate() { assert_eq!(sim2.qubits[q as usize], init_r[i]); }
        for &q in &lay.clean { assert_eq!(sim2.qubits[q as usize], 0); }
        eprintln!("[M] CNEG_625 64/64 PASS | ops={} ccx={} max_q={}", cs.ops, cs.ccx, cs.max_q.unwrap());

        // 3. All 6 Q=625 seams max_q <= 624:
        for (nm, f) in [
            ("B->I2", emit_seam_b_to_i2_625 as fn(&mut Vec<Row>)),
            ("E1->I4", emit_seam_e1_to_i4_625),
            ("F18->W2", emit_seam_f18_to_w2_625),
            ("Mid->W3", emit_seam_mid_to_w3_625),
            ("Bp->I10", emit_seam_bp_to_i10_625),
            ("E5->I12", emit_seam_e5_to_i12_625),
            ("Fp17->W4", emit_seam_fp17_to_w4_625),
        ] {
            let mut g = Vec::new();
            f(&mut g);
            let gs = cuts::piece_stats(&g);
            assert!(gs.max_q.unwrap() < 625, "seam {nm} max_q >= 625: {:?}", gs.max_q);
            eprintln!("[M] Seam {nm:<9} OK | ops={} hmr={} max_q={}", gs.ops, gs.hmr, gs.max_q.unwrap());
        }
        eprintln!("VERIFY_MID_CNEG_AND_SEAMS_625_PASS");
    }

    /// World's first complete 29-segment `Q = 625` (`max_q == 624` EXACT!) live 3-Simulator verification!
    #[test]
    #[ignore]
    fn verify_whole_circuit_625_3sim() {
        std::thread::Builder::new()
            .name("q625-3sim-main".into())
            .stack_size(32 << 20)
            .spawn(|| {
                let mut scan_slots = Prod626Slots;
                let mut big4_slots = Prod625Big4Slots;
                run_whole_circuit_625_3sim(&mut scan_slots, &mut big4_slots);
            })
            .expect("spawn q625-3sim-main")
            .join()
            .expect("q625-3sim-main panicked");
    }

    /// Exact `[M]` substep ops breakdown of `Q = 625` walks vs `Q = 626` walks (identifies every 10M+ ops cut!).
    #[test]
    #[ignore]
    fn profile_q625_walks_substeps() {
        use std::sync::atomic::Ordering;
        walkpair_k5::OPT_OUTER_CTRL_LOAN.store(true, Ordering::Relaxed);
        post_pass::set_pp_ops_clean(true);
        let cfg = walkpair_k5::WalkConfig::n256_q626_c20_k123();
        let p_b625 = walkpair_k5::sym128_body_params_625();
        let p_126 = walkpair_k5::sym128_k126_params_625();
        let p_127 = walkpair_k5::sym128_k127_params_625();
        let p_127_626 = walkpair_k5::sym128_k127_params();

        let measure = |name: &str, wcap: usize, f: &dyn Fn(&mut walkpair_k5::Emit)| {
            let mut rows = Vec::new();
            {
                let mut push = |r| rows.push(r);
                let mut e = walkpair_k5::Emit::streaming(&mut push, wcap);
                f(&mut e);
            }
            let raw = rows.len();
            let mut post_ops = 0usize;
            let cfg_pp = StreamPostConfig {
                max_width: wcap,
                cut_lo: 10_000_000,
                cut_hi: 12_000_000,
                threads: 4,
                run_pre_peephole: true,
                tight_chunk_width: true,
                ..StreamPostConfig::default()
            };
            let mut sp = StreamPostPass::new(cfg_pp, |ch: &[Row]| post_ops += ch.len());
            sp.set_piece_width_cap(wcap);
            sp.push_slice(&rows);
            let st = sp.finish();
            eprintln!("[M] {:<32} raw={:11} post={:11} ccx={:11} hmr={:5} mq={}", name, raw, post_ops, st.post_ccx, st.post_hmr, st.max_q);
        };

        let d127 = cfg.d_cap_c_for(&p_b625, 127);
        let ctz127 = cfg.ctz_for(&p_b625, 127);
        let d126 = cfg.d_cap_c_for(&p_b625, 126);
        let ctz126 = cfg.ctz_for(&p_b625, 126);
        eprintln!("Config c20_k123: d126={} ctz126={} d127={} ctz127={}", d126, ctz126, d127, ctz127);

        // 1. Q=626 reference k=127 (4h):
        measure("Q626_W1_k127_4h(c20)", 626, &|e| walkpair_k5::emit_w1_k127_sym128(e, &p_127_626, d127, ctz127));
        measure("Q626_W2_k127_4h(c20)", 626, &|e| walkpair_k5::emit_w2_k127_sym128(e, &p_127_626, d127, ctz127));

        // 2. Q=625 k=126 (4h) & k=127 (3h) substeps:
        measure("Q625_W1_k126_4h(c20)", 625, &|e| walkpair_k5::emit_w1_level_4h(e, &p_126, 126, d126, ctz126, [63180, 63181, 63182, 63183]));
        measure("Q625_W2_k126_4h(c20)", 625, &|e| walkpair_k5::emit_w2_level_4h(e, &p_126, 126, d126, ctz126, [63180, 63181, 63182, 63183]));
        measure("Q625_W1_k127_3h(c20)", 625, &|e| walkpair_k5::emit_w1_k127_3h(e, &p_127, d127, ctz127));
        measure("Q625_W1_k127_t_hat_only(d20)", 625, &|e| walkpair_k5::emit_compute_t_hat_k127_3h_pub(e, &p_127, d127, true));
        measure("Q625_W1_k127_t_hat_only(d18)", 625, &|e| walkpair_k5::emit_compute_t_hat_k127_3h_pub(e, &p_127, 18, true));
        measure("Q625_W1_k127_t_hat_only(d16)", 625, &|e| walkpair_k5::emit_compute_t_hat_k127_3h_pub(e, &p_127, 16, true));
        measure("Q625_W2_k127_3h(c20)", 625, &|e| walkpair_k5::emit_w2_k127_3h(e, &p_127, d127, ctz127));
        measure("Q625_W2_k127_un_t_hat(d20)", 625, &|e| walkpair_k5::emit_uncompute_t_hat_k127_3h_pub(e, &p_127, d127, false));
        measure("Q625_W2_k127_3h(d18,ctz20)", 625, &|e| walkpair_k5::emit_w2_k127_3h(e, &p_127, 18, ctz127));
        measure("Q625_W2_k127_3h(d16,ctz20)", 625, &|e| walkpair_k5::emit_w2_k127_3h(e, &p_127, 16, ctz127));
        measure("Q625_W2_k127_3h(d20,ctz18)", 625, &|e| walkpair_k5::emit_w2_k127_3h(e, &p_127, d127, 18));
        measure("Q625_W2_k127_3h(d18,ctz18)", 625, &|e| walkpair_k5::emit_w2_k127_3h(e, &p_127, 18, 18));

        // 3. Q=625 t_final_3h:
        let t_fin = p_127.t_reg(128);
        measure("Q625_t_final_3h", 625, &|e| {
            walkpair_k5::emit_t_final_sym128_3h(e, &p_127.r_lanes[..128], &p_127.v_lanes, &t_fin, [499, 500, 501], &p_127.p_lanes, 63998);
        });
        walkpair_k5::OPT_OUTER_CTRL_LOAN.store(false, Ordering::Relaxed);
        post_pass::set_pp_ops_clean(false);
    }
}
