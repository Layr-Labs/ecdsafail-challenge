//! Whole-circuit `Q = 626 Option B` (`max_q <= 625`, `Sym-(128, 128)`, `e_walk = 19`,
//! `e_big = 18/18/18/18`, `C = n + 3 = 131` on all 4 Big-4 cores) integration, seam glue,
//! canonical `< 626` wire layouts, and streaming builder.

#![allow(dead_code)]

use super::algebra;
use super::bigscan_e1_fp17_626;
use super::cl::{Big, Cl};
use super::walkscan_vm::Vm;
use super::cuts_628_wire::{
    decode_patch0_and_patch15_626, prepare_patch15_628, transform_patch0_628, AlgebraSink,
    PieceStreamMetric, StreamCircuitReport,
};
use super::cuts_big4_wire::{
    emit_cneg_mod_p_626, layout_canonical_626, wired_i10_626, wired_i12_626, wired_i2_626,
    wired_i4_626, Q626_BIG4_SIGMA,
};
use super::cuts_walkscans_e19;
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::walkpair_k5::{
    self, emit_w1_k5_e19_626, emit_w2_k5_e19_626_from_erased, emit_w3_k5_e19_626_from_erased,
    emit_w4_k5_e19_626_from_erased, SIG_LANE_626,
    V_LANES_E19_626, W2_ENTRY_HMR_E19_626, W3_ENTRY_HMR_E19_626, W4_ENTRY_HMR_E19_626,
};
use super::{row_to_op, Row, NONE};

pub const TARGET_WIDTH_626: usize = 626;
/// Working ops cap (10M below inclusive MAX_OPS = 4,000,000,000).
pub const HARD_OP_CAP_626: u64 = 3_998_500_000;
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

/// Shared MBU bit for clean-room Big Scans (`62_551`, disjoint from Walk-Scan `WS_MBU_BIT_627 = 62_550`
/// and reserved `65_532`).
pub const BS_MBU_BIT_626: u16 = 62_551;

/// Emit exact `3`-CX swap chain reconciling a permutation of `0..width` (`src_of_val[i]` holds item `i`,
/// moves every item `i` to `dst_of_val[i]`). `src_of_val` and `dst_of_val` must both contain distinct lanes `< width`.
pub fn emit_lane_permutation_626(src: &[u16], dst: &[u16], out: &mut Vec<Row>) {
    assert_eq!(src.len(), dst.len());
    let mut cur = [NONE; TARGET_WIDTH_626];
    let mut inv = [NONE; TARGET_WIDTH_626];
    for q in 0..TARGET_WIDTH_626 {
        cur[q] = q as u16;
        inv[q] = q as u16;
    }
    // We want physical wire currently at `src[k]` to end up at `dst[k]`.
    // Track `loc[orig_phys] = cur_phys` and `who[cur_phys] = orig_phys`.
    let mut loc = [0u16; TARGET_WIDTH_626];
    let mut who = [0u16; TARGET_WIDTH_626];
    for q in 0..TARGET_WIDTH_626 {
        loc[q] = q as u16;
        who[q] = q as u16;
    }
    for (&s, &d) in src.iter().zip(dst.iter()) {
        assert!((s as usize) < TARGET_WIDTH_626 && (d as usize) < TARGET_WIDTH_626);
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
    let _ = (cur, inv);
}

/// Clean-room pure-Rust `Q = 626` replacement for legacy `Patch(8)` (`max_q <= 625`, `0` Hmr, `~1.0M` ops).
/// Entry (exact `Scan I_626` exit):
///   - `q0..256` = `u_1 = (x - a) mod p` (`0 < u_1 < p`)
///   - `q256..512` = `lam = (y - b) / u_1 mod p` (`0 <= lam < p`)
///   - `q532` = `carry16(u_1 + 977)`
///   - all other `q512..626` = `|0>`, classical `bits[0..256]` = `a`, `Cl[2]` (`25200..51700`) free.
/// Exit (exact clean `W3_626` entry):
///   - `q0..256` = `z_diff = (lam^2 - 3*a - u_1) mod p`
///   - `q256..512` = `lam` (unchanged)
///   - ALL `q512..626` = `|0>` (`q532` cleared!).
pub fn emit_mid_u1_to_zdiff_626(out: &mut dyn FnMut(Row)) {
    const CP_VAL: u64 = (1u64 << 32) + 977; // 0x1_0000_03d1 (33 bits)
    // 1. Clear q532 = carry16(u_1 + 977) using clean scratch 512..528 (skip when `Q626_SCANI_Q532_CLEAN=1`
    //    paired with dropping dead `toggle_carry16_977` at `walkpair_k5.rs:11433` -> frees `q532` for `ScanI`!).
    if !resolve_scani_q532_clean_626() {
        let mut e = walkpair_k5::Emit::streaming(out, TARGET_WIDTH_626);
        let u16_lanes: [u16; 16] = std::array::from_fn(|i| i as u16);
        let scr16: [u16; 16] = std::array::from_fn(|i| 512 + i as u16);
        let dp16: [u16; 32] = std::array::from_fn(|i| 533 + i as u16);
        walkpair_k5::toggle_carry16_977(&mut e, &u16_lanes, 532, &scr16, &dp16);
    }

    let mut vm = Vm::new(out, 0);
    let u: Vec<u16> = (0..256).collect();
    let lam: Vec<u16> = (256..512).collect();
    let z: u16 = 512;
    let ext: u16 = 513;
    let flg: u16 = 514;
    let cbit: u16 = 515;
    let tmp64: Vec<u16> = (516..580).collect(); // 64 clean lanes
    let cp33: Vec<u16> = (580..613).collect(); // 33 clean lanes

    // Helper: load `CP_VAL` into `cp33` unconditionally (`ctl < 0`) or controlled on `ctl >= 0`.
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

    // Helper: `(dst256, ext) += [ctl] * CP_VAL` mod 2^257 (pad = lam[0..224]).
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

    // Helper: `u -= [ctl] * CP_VAL` mod 2^256 (pad = lam[0..223]).
    let sub_cp_256 = |vm: &mut Vm, ctl: i32| {
        let mut a256 = Vec::with_capacity(256);
        a256.extend_from_slice(&cp33);
        a256.extend_from_slice(&lam[..223]);
        load_cp33(vm, ctl);
        vm.sub(&a256, &u, z, -1, -1);
        vm.add(&lam[..223], &u[33..256], z, -1, -1);
        load_cp33(vm, ctl);
    };

    // Helper: `u <- (u + [ctl]*src) mod p` (src disjoint from u, z, ext, flg, cp33; ctl disjoint from src).
    // Uses `lam` as dirty pad for `cp33` ONLY when `u` is dst (safe since `add_cp_257` restores `lam` via sub!).
    let add_mod_p_lam = |vm: &mut Vm, ctl: u16| {
        // 1. (ext, u) = u + ctl * lam (< 2*p)
        vm.ttk_ctrl_add(ctl, &lam, &u, z, ext as i32);
        // 2. (ext, u) += CP_VAL => ext == 1 iff (u + ctl*lam) >= p!
        add_cp_257(vm, -1);
        // 3. flg = !ext (1 iff we must undo +CP_VAL)
        vm.cx(ext, flg);
        vm.x(flg);
        // 4. u -= flg * CP_VAL (leaves u = (u_0 + ctl*lam) mod p, ext still == reduced)
        sub_cp_256(vm, flg as i32);
        // 5. Uncompute flg from ext, then uncompute ext via `gt(lam, u, ctl)` (reduced <=> ctl && u_final < lam!)
        vm.x(flg);
        vm.cx(ext, flg);
        vm.gt(&lam, &u, z, ext, ctl as i32);
    };

    // Capture `mod_dbl_256`: `u <- (2 * u) mod p` (exact; reverse is `u <- (u / 2) mod p`!).
    vm.cap_begin();
    {
        // Cyclic shift left by 1 into `(ext, u[255..1], u[0]=0)`:
        // Start with `ext = 0`: swap `ext` with `u[255]`, then `u[255]` with `u[254]`, ..., `u[1]` with `u[0]`.
        vm.swap(ext, u[255]);
        for i in (0..255usize).rev() {
            vm.swap(u[i + 1], u[i]);
        }
        // Now (ext, u) = 2*u_0 < 2*p. Add CP_VAL => ext == 1 iff 2*u_0 >= p.
        add_cp_257(&mut vm, -1);
        vm.cx(ext, flg);
        vm.x(flg);
        sub_cp_256(&mut vm, flg as i32);
        vm.x(flg);
        vm.cx(ext, flg);
        // Since p is odd, reduction happened iff `u_final[0] == 1`!
        vm.cx(u[0], ext);
    }
    let dbl_blk = vm.cap_end();

    // 2. Compute classical `c3a_neg = (p - 3*a) mod p` in Cl[2] (25200..51700):
    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let c3a = cl.mul_small(&mut |g| vm.rec(g), &a_cl, &Big::from_u64(3));
    let c3a_k = cl.keep(&mut |g| vm.rec(g), cl_start, &c3a);
    let c3a_neg = cl.negp(&mut |g| vm.rec(g), &c3a_k);
    let c3a_neg_k = cl.keep(&mut |g| vm.rec(g), cl_start, &c3a_neg);
    let krt_ids: Vec<u32> = c3a_neg_k.iter().map(|&b| b as u32 + 2).collect();

    // 3. Step A: `u <- (p - u) mod p` (exact for 0 < u < p: `~u - (CP_VAL - 1) = (2^256 - 1 - u) - (2^256 - p - 1) = p - u`!):
    vm.xs(&u);
    {
        let cpm1 = CP_VAL - 1; // 2^32 + 976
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

    // 4. Step B: `u <- (u + c3a_neg) mod p` via top-to-bottom 4x64-bit KRT add into `(ext, u)`:
    // Helper closure for `(ext, u) += c3a_neg` mod 2^257 (captured so reverse is exact subtraction!).
    vm.cap_begin();
    {
        let mut b257 = Vec::with_capacity(257);
        b257.extend_from_slice(&u);
        b257.push(ext);
        // Chunk 3 (bits 192..256 -> b257[192..257], width 65):
        vm.krt(&tmp64, &krt_ids[192..256], -1);
        vm.add(&tmp64, &u[192..256], z, -1, ext as i32);
        vm.krt(&tmp64, &krt_ids[192..256], -1);
        // Chunks 2, 1, 0 (shifted adds into b257[off..257] using lam as dirty pad):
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
    // Uncompute `ext` (`reduced <=> u_final < c3a_neg <=> (0, u_final) - c3a_neg has borrow ext_new == 1`!):
    // Temporarily move `ext` to `cbit`, play `add_c3a_blk` in reverse (sets `ext = [u_final < c3a_neg]`),
    // XOR `ext` into `cbit` (canceling `cbit` to 0!), then play `add_c3a_blk` forward (restoring `u` & `ext=0`)!
    vm.swap(ext, cbit);
    vm.play(&add_c3a_blk, true);
    vm.cx(ext, cbit);
    vm.play(&add_c3a_blk, false);
    // Release ALL classical scratch (including `Cl::carry` starting at 25200) now that `c3a_neg` is done!
    cl.release(&mut |g| vm.rec(g), 25200);

    // 5. Step C: `256` modular halvings (`u <- u * 2^{-256} mod p`):
    for _ in 0..256 {
        vm.play(&dbl_blk, true);
    }

    // 6. Step D: Horner squaring `for i in (0..256).rev(): u <- (2*u + lam[i]*lam) mod p`:
    for i in (0..256usize).rev() {
        vm.play(&dbl_blk, false);
        vm.cx(lam[i], cbit);
        add_mod_p_lam(&mut vm, cbit);
        vm.cx(lam[i], cbit);
    }
}

// ===========================================================================
// Canonical `Q = 626 Option B` Seam Emitters (strictly `max_q <= 625`)
// ===========================================================================

/// Seam `Scan B -> I2_626`: erase `r_1[110..128]` into `E1_ERASE_BITS_626`, permute `495` live lanes to `layout_canonical_626()`.
pub fn emit_seam_b_to_i2_626(out: &mut Vec<Row>) {
    for (j, &b) in E1_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    // r (0..128) <- |v_1| (V_LANES_E19_626)
    src.extend_from_slice(&V_LANES_E19_626);
    dst.extend(0..128u16);
    // y (256..512) <- w (256..493 ++ B_OUT_LANES_626)
    src.extend(256..493u16);
    src.extend_from_slice(&cuts_walkscans_e19::B_OUT_LANES_626);
    dst.extend(256..512u16);
    // pass (512..622) <- r_1[0..110] (0..110)
    src.extend(0..110u16);
    dst.extend(512..622u16);
    // sig (622) <- sig_1 (SIG_LANE_626)
    src.push(SIG_LANE_626);
    dst.push(Q626_BIG4_SIGMA);
    emit_lane_permutation_626(&src, &dst, out);
}

/// Seam `E1ScanD -> I4_626`: erase `|v_1|[110..128]` into `F18_ERASE_BITS_626`, permute to `layout_canonical_626()`.
pub fn emit_seam_e1_to_i4_626(out: &mut Vec<Row>) {
    for (j, &b) in F18_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    // r (0..128) <- r_1 (512..622 ++ 128..146)
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    // y (256..512) <- y_i2_s (256..512)
    src.extend(256..512u16);
    dst.extend(256..512u16);
    // pass (512..622) <- |v_1|[0..110] (0..110)
    src.extend(0..110u16);
    dst.extend(512..622u16);
    // sig (622) <- sig_1 (622)
    src.push(Q626_BIG4_SIGMA);
    dst.push(Q626_BIG4_SIGMA);
    emit_lane_permutation_626(&src, &dst, out);
}

/// Seam `F18 -> W2_626`: erase `lam[237..256]` into `W2_ENTRY_HMR_E19_626`, permute to `W2_626` entry.
pub fn emit_seam_f18_to_w2_626(out: &mut Vec<Row>) {
    for &(q, b) in &W2_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    // r_1 (0..128)
    src.extend(0..128u16);
    dst.extend(0..128u16);
    // lam[0..237] (256..493)
    src.extend(256..493u16);
    dst.extend(256..493u16);
    // |v_1| (V_LANES_E19_626) <- (512..622 ++ 128..146)
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend_from_slice(&V_LANES_E19_626);
    // sig_1 (SIG_LANE_626) <- 622
    src.push(Q626_BIG4_SIGMA);
    dst.push(SIG_LANE_626);
    emit_lane_permutation_626(&src, &dst, out);
}

/// Seam `Mid -> W3_626`: erase `lam[237..256]` into `W3_ENTRY_HMR_E19_626`.
pub fn emit_seam_mid_to_w3_626(out: &mut Vec<Row>) {
    for &(q, b) in &W3_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
}

/// Seam `Scan B' -> I10_626`: erase `|v_3|[110..128]` into `E5_ERASE_BITS_626`, permute to `layout_canonical_626()`.
pub fn emit_seam_bp_to_i10_626(out: &mut Vec<Row>) {
    for (j, &b) in E5_ERASE_BITS_626.iter().enumerate() {
        out.push([12, V_LANES_E19_626[110 + j], b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    // r (0..128) <- r_3 (0..128)
    src.extend(0..128u16);
    dst.extend(0..128u16);
    // y (256..512) <- lam (256..493 ++ BP_OUT_LANES_626)
    src.extend(256..493u16);
    src.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626);
    dst.extend(256..512u16);
    // pass (512..622) <- |v_3|[0..110] (V_LANES_E19_626[0..110])
    src.extend_from_slice(&V_LANES_E19_626[0..110]);
    dst.extend(512..622u16);
    // sig (622) <- sig_3 (SIG_LANE_626)
    src.push(SIG_LANE_626);
    dst.push(Q626_BIG4_SIGMA);
    emit_lane_permutation_626(&src, &dst, out);
}

/// Seam `E5ScanDp -> I12_626`: erase `r_3[110..128]` into `FP17_ERASE_BITS_626`, permute to `layout_canonical_626()`.
pub fn emit_seam_e5_to_i12_626(out: &mut Vec<Row>) {
    for (j, &b) in FP17_ERASE_BITS_626.iter().enumerate() {
        out.push([12, 110 + j as u16, b, NONE]);
    }
    let mut src = Vec::with_capacity(495);
    let mut dst = Vec::with_capacity(495);
    // r (0..128) <- |v_3| (512..622 ++ 128..146)
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    // y (256..512) <- y_i10 (256..512)
    src.extend(256..512u16);
    dst.extend(256..512u16);
    // pass (512..622) <- r_3[0..110] (0..110)
    src.extend(0..110u16);
    dst.extend(512..622u16);
    // sig (622) <- sig_3 (622)
    src.push(Q626_BIG4_SIGMA);
    dst.push(Q626_BIG4_SIGMA);
    emit_lane_permutation_626(&src, &dst, out);
}

/// Seam `Fp17 -> W4_626`: erase `m[237..256]` into `W4_ENTRY_HMR_E19_626`, permute to `W4_626` entry.
pub fn emit_seam_fp17_to_w4_626(out: &mut Vec<Row>) {
    for &(q, b) in &W4_ENTRY_HMR_E19_626 {
        out.push([12, q, b, NONE]);
    }
    let mut src = Vec::with_capacity(494);
    let mut dst = Vec::with_capacity(494);
    // r_3 (0..128) <- (512..622 ++ 128..146)
    src.extend(512..622u16);
    src.extend(128..146u16);
    dst.extend(0..128u16);
    // m[0..237] (256..493)
    src.extend(256..493u16);
    dst.extend(256..493u16);
    // |v_3| (V_LANES_E19_626) <- (0..128)
    src.extend(0..128u16);
    dst.extend_from_slice(&V_LANES_E19_626);
    // sig_3 (SIG_LANE_626) <- 622
    src.push(Q626_BIG4_SIGMA);
    dst.push(SIG_LANE_626);
    emit_lane_permutation_626(&src, &dst, out);
}

/// Pluggable emitter trait for the two parallel clean-room Big Scans (`F18_626`, `E5ScanDp_626`).
pub trait BigScanF18E5Slots {
    fn emit_f18_626(&mut self, out: &mut dyn FnMut(Row));
    fn emit_e5_626(&mut self, out: &mut dyn FnMut(Row));
}

/// Per-WalkScan `G_CAP -> 0` bitmask: bit 0 = `Scan I`, bit 1 = `Scan B'`, bit 2 = `Scan I'`.
/// Default `7` (all 3 WS `G_CAP -> 0`, required to clear `ops <= 3.990B` per measured MASK=0 overflow; switchable via `Q626_WS_GCAP0_MASK`).
pub const DEFAULT_WS_GCAP0_MASK_626: u8 = 3;

pub fn resolve_ws_gcap0_mask_626() -> u8 {
    std::env::var("Q626_WS_GCAP0_MASK")
        .ok()
        .and_then(|s| s.parse::<u8>().ok())
        .unwrap_or(DEFAULT_WS_GCAP0_MASK_626)
}

pub const DEFAULT_ROW_A_MBU_CAP_626: u64 = 50_000_000;

pub fn resolve_row_a_mbu_cap_626() -> u64 {
    std::env::var("Q626_ROW_A_CAP")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(DEFAULT_ROW_A_MBU_CAP_626)
}

pub fn resolve_row_a_clears_first_626() -> bool {
    std::env::var("Q626_ROW_A_CLEARS_FIRST")
        .ok()
        .map(|s| s != "0" && !s.eq_ignore_ascii_case("false"))
        .unwrap_or(true)
}

pub fn resolve_row_a_loan_cap_626() -> u64 {
    std::env::var("Q626_ROW_A_LOAN_CAP")
        .ok()
        .and_then(|s| if s.eq_ignore_ascii_case("max") { Some(u64::MAX) } else { s.parse::<u64>().ok() })
        .unwrap_or(u64::MAX)
}

pub fn resolve_whole_cln_cap_626() -> u64 {
    std::env::var("Q626_WHOLE_CLN_CAP")
        .ok()
        .and_then(|s| if s.eq_ignore_ascii_case("max") { Some(u64::MAX) } else { s.parse::<u64>().ok() })
        .unwrap_or(u64::MAX)
}

pub fn resolve_pp_peep_expand_626() -> bool {
    std::env::var("Q626_PP_PEEP_EXPAND")
        .ok()
        .map(|s| s != "0" && !s.eq_ignore_ascii_case("false"))
        .unwrap_or(true)
}

pub fn resolve_pp_join_merge_626() -> bool {
    std::env::var("Q626_PP_JOIN_MERGE")
        .ok()
        .map(|s| s == "1" || s.eq_ignore_ascii_case("true"))
        .unwrap_or(false)
}

pub fn resolve_scani_q532_clean_626() -> bool {
    std::env::var("Q626_SCANI_Q532_CLEAN")
        .ok()
        .map(|s| s != "0" && !s.eq_ignore_ascii_case("false"))
        .unwrap_or(true)
}

pub fn resolve_scanip_extra_clean_626() -> bool {
    std::env::var("Q626_SCANIP_EXTRA_CLEAN")
        .ok()
        .map(|s| s != "0" && !s.eq_ignore_ascii_case("false"))
        .unwrap_or(true)
}

fn parse_csv_usize(var: &str) -> Option<Vec<usize>> {
    let raw = std::env::var(var).ok()?;
    let mut out = Vec::new();
    for tok in raw.split(',') {
        let t = tok.trim();
        if t.is_empty() { return None; }
        out.push(t.parse::<usize>().ok()?);
    }
    Some(out)
}

#[derive(Clone, Copy, Debug)]
pub struct Q626ScanPlan {
    pub sb_m: usize,
    pub sb_b: usize,
    pub si_b: usize,
    pub si_t: usize,
    pub si_ex: cuts_walkscans_e19::WsExchangeCfg,
    pub sbp_b: usize,
    pub sbp_t: usize,
    pub sbp_ex: cuts_walkscans_e19::WsExchangeCfg,
    pub sip_br: usize,
    pub sip_b: usize,
    pub sip_m: usize,
    pub sip_t: usize,
    pub sip_ex: cuts_walkscans_e19::WsExchangeCfg,
    pub e1: (usize, usize, usize, usize, usize, usize),
    pub fp17: (usize, usize, usize, usize, usize, usize),
    pub f18: (usize, usize, usize, usize, usize, usize, usize),
    pub e5: (usize, usize, usize, usize, usize, usize, usize),
}

pub fn resolve_scan_plan_626() -> Q626ScanPlan {
    use cuts_walkscans_e19::WsExchangeCfg;
    let si_q532 = resolve_scani_q532_clean_626();
    let sip_extra = resolve_scanip_extra_clean_626();
    // Production zero-env strict 0-lambda Q=626 plan (exact 0-lambda match on Walk/ScanB/BigScans,
    // Tier-0+1 MBU across all 7 scans, Tier-3 continuous Gidney adders filling cleanly to ~3,998.0M ops).
    let mut plan = Q626ScanPlan {
        sb_m: 32,
        sb_b: 41,
        si_b: 43,
        si_t: 33,
        si_ex: WsExchangeCfg {
            mcx_mbu_cap: if si_q532 { 15 } else { 14 },
            mcx_mbu_slices: 8192,
            add_gidney_levels: 1,
            add_mbu_slices: 8192,
            use_extra_clean: si_q532,
        },
        sbp_b: 44,
        sbp_t: 33,
        sbp_ex: WsExchangeCfg {
            mcx_mbu_cap: 22,
            mcx_mbu_slices: 8192,
            add_gidney_levels: 1,
            add_mbu_slices: 8192,
            use_extra_clean: false,
        },
        sip_br: 40,
        sip_b: 40,
        sip_m: 64,
        sip_t: 33,
        sip_ex: WsExchangeCfg {
            mcx_mbu_cap: 16,
            mcx_mbu_slices: 8192,
            add_gidney_levels: 0,
            add_mbu_slices: 0,
            use_extra_clean: sip_extra,
        },
        e1: (42, 34, 23, 8192, 24, 8192),
        fp17: (42, 34, 23, 8192, 24, 8192),
        f18: (32, 42, 34, 24, 8192, 25, 8192),
        e5: (32, 42, 34, 18, 8192, 19, 1408),
    };
    if let Some(preset) = std::env::var("Q626_EXCHANGE_PRESET").ok() {
        if preset == "legacy_9145" {
            let mask = resolve_ws_gcap0_mask_626();
            plan.si_ex = if (mask & 1) != 0 {
                WsExchangeCfg { use_extra_clean: si_q532, ..WsExchangeCfg::PURE_NCT }
            } else {
                WsExchangeCfg {
                    mcx_mbu_cap: if si_q532 { 15 } else { 14 },
                    mcx_mbu_slices: 8192,
                    add_gidney_levels: if si_q532 { 16 } else { 15 },
                    add_mbu_slices: 8_192,
                    use_extra_clean: si_q532,
                }
            };
            plan.sbp_ex = if (mask & 2) != 0 {
                WsExchangeCfg::PURE_NCT
            } else {
                WsExchangeCfg {
                    mcx_mbu_cap: 22,
                    mcx_mbu_slices: 8192,
                    add_gidney_levels: 23,
                    add_mbu_slices: 8_192,
                    use_extra_clean: false,
                }
            };
            plan.sip_ex = if (mask & 4) != 0 {
                WsExchangeCfg { use_extra_clean: sip_extra, ..WsExchangeCfg::PURE_NCT }
            } else {
                WsExchangeCfg {
                    mcx_mbu_cap: 16,
                    mcx_mbu_slices: 8192,
                    add_gidney_levels: 17,
                    add_mbu_slices: cuts_walkscans_e19::IP1_BIT0_MBU_SLICES,
                    use_extra_clean: sip_extra,
                }
            };
            plan.e1 = (42, 34, 0, 0, 0, 0);
            plan.fp17 = (42, 34, 0, 0, 0, 0);
            plan.f18 = (32, 42, 34, 0, 0, 0, 0);
            plan.e5 = (32, 42, 34, 0, 0, 0, 0);
        } else if preset == "zero_lam_t0_t1" {
            plan.e1 = (42, 34, 23, 8192, 1, 8192);
            plan.fp17 = (42, 34, 23, 8192, 1, 8192);
            plan.f18 = (32, 42, 34, 24, 8192, 1, 8192);
            plan.e5 = (32, 42, 34, 18, 8192, 1, 8192);
        }
    }
    if let Some(v) = parse_csv_usize("Q626_SCANB_CFG") {
        assert_eq!(v.len(), 2, "Q626_SCANB_CFG expects m_in,b_in");
        plan.sb_m = v[0]; plan.sb_b = v[1];
    }
    if let Some(v) = parse_csv_usize("Q626_SCANI_CFG") {
        assert_eq!(v.len(), 6, "Q626_SCANI_CFG expects b_in,top_w,mcx_cap,mcx_slices,add_lvls,add_slices");
        plan.si_b = v[0]; plan.si_t = v[1];
        plan.si_ex = WsExchangeCfg { mcx_mbu_cap: v[2], mcx_mbu_slices: v[3], add_gidney_levels: v[4], add_mbu_slices: v[5], use_extra_clean: si_q532 };
    }
    if let Some(v) = parse_csv_usize("Q626_SCANBP_CFG") {
        assert_eq!(v.len(), 6, "Q626_SCANBP_CFG expects b_in,top_w,mcx_cap,mcx_slices,add_lvls,add_slices");
        plan.sbp_b = v[0]; plan.sbp_t = v[1];
        plan.sbp_ex = WsExchangeCfg { mcx_mbu_cap: v[2], mcx_mbu_slices: v[3], add_gidney_levels: v[4], add_mbu_slices: v[5], use_extra_clean: false };
    }
    if let Some(v) = parse_csv_usize("Q626_SCANIP_CFG") {
        assert_eq!(v.len(), 8, "Q626_SCANIP_CFG expects br,b_in,m_blk,top_w,mcx_cap,mcx_slices,add_lvls,add_slices");
        plan.sip_br = v[0]; plan.sip_b = v[1]; plan.sip_m = v[2]; plan.sip_t = v[3];
        plan.sip_ex = WsExchangeCfg { mcx_mbu_cap: v[4], mcx_mbu_slices: v[5], add_gidney_levels: v[6], add_mbu_slices: v[7], use_extra_clean: sip_extra };
    }
    if let Some(v) = parse_csv_usize("Q626_E1_CFG") {
        assert_eq!(v.len(), 6, "Q626_E1_CFG expects b_in,top_w,mcx_cap,mcx_slices,add_lvls,add_slices");
        plan.e1 = (v[0], v[1], v[2], v[3], v[4], v[5]);
    }
    if let Some(v) = parse_csv_usize("Q626_FP17_CFG") {
        assert_eq!(v.len(), 6, "Q626_FP17_CFG expects b_in,top_w,mcx_cap,mcx_slices,add_lvls,add_slices");
        plan.fp17 = (v[0], v[1], v[2], v[3], v[4], v[5]);
    }
    if let Some(v) = parse_csv_usize("Q626_F18_CFG") {
        assert_eq!(v.len(), 7, "Q626_F18_CFG expects m_in,b_in,top_w,mcx_cap,mcx_slices,add_lvls,add_slices");
        plan.f18 = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
    }
    if let Some(v) = parse_csv_usize("Q626_E5_CFG") {
        assert_eq!(v.len(), 7, "Q626_E5_CFG expects m_in,b_in,top_w,mcx_cap,mcx_slices,add_lvls,add_slices");
        plan.e5 = (v[0], v[1], v[2], v[3], v[4], v[5], v[6]);
    }
    plan
}

fn ram_aware_threads_626() -> usize {
    let mem_kib: u64 = std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("MemTotal:")).and_then(|l| l.split_whitespace().nth(1)).and_then(|v| v.parse::<u64>().ok()))
        .unwrap_or(0);
    let cap = if mem_kib >= 200 * 1024 * 1024 { 32 } else if mem_kib >= 96 * 1024 * 1024 { 16 } else if mem_kib >= 24 * 1024 * 1024 { 8 } else { 3 };
    std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1).min(cap).max(1)
}

/// Production `Q = 626 Option B` Big Scan slots (`F18_626` + `E5ScanDp_626`).
pub struct Prod626Slots;

impl BigScanF18E5Slots for Prod626Slots {
    fn emit_f18_626(&mut self, out: &mut dyn FnMut(Row)) {
        let p = resolve_scan_plan_626().f18;
        super::bigscan_f18_626::emit_f18_626_ex(
            out,
            super::bigscan_f18_626::F18_Y_CL,
            super::bigscan_f18_626::F18_V_CL,
            super::bigscan_f18_626::F18_G_DIAG,
            p.0, p.1, p.2, p.3, p.4, p.5, p.6,
        );
    }
    fn emit_e5_626(&mut self, out: &mut dyn FnMut(Row)) {
        let p = resolve_scan_plan_626().e5;
        super::bigscan_e5_626::emit_e5_scan_dp_626_ex(out, p.0, p.1, p.2, p.3, p.4, p.5, p.6);
    }
}

/// Production entrypoint invoked by `post_pass::build_final()` for `Q = 626 Option B`.
pub fn build_626_prod_to_ops_writer() -> (StreamCircuitReport, algebra::Stats) {
    let mut slots = Prod626Slots;
    build_626_streaming_to_ops_writer(&mut slots, true)
}

/// Select the walk configuration for `Q = 626`: default is `WalkConfig::n256_q626_c20_k123()` (highest lambda margin!).
/// Optional override via `Q626_WALK_CFG` (`c20_k123` | `c19_k123` | `c18_k123` | `sel242018` | `sel242020`).
pub fn resolve_walk_cfg_626() -> walkpair_k5::WalkConfig {
    match std::env::var("Q626_WALK_CFG").ok().as_deref() {
        Some("c19_k123") => walkpair_k5::WalkConfig::n256_q626_tail([24, 19, 19, 19, 19, 19], 123),
        Some("c18_k123") => walkpair_k5::WalkConfig::n256_q626_c18_k123(),
        Some("sel242018") => walkpair_k5::WalkConfig::n256_q626_tail([24, 20, 20, 20, 18, 18], 123),
        Some("sel242020") => walkpair_k5::WalkConfig::n256_q626_tail([24, 20, 20, 20, 16, 16], 123),
        _ => walkpair_k5::WalkConfig::n256_q626_c20_k123(),
    }
}

/// Stream the entire `Q = 626 Option B` circuit (`Patch(0)` -> `Patch(15)`, without the 96-row nonce tail)
/// through bounded-RSS `StreamPostPass(width=626)` with exact `G_CAP -> 0` + Round-2 walk-scan cuts + `PP_OPS_CLEAN`.
/// All global atomic switches are guaranteed to be reset to `false` before returning so `627-B`/`628` are non-regressed.
pub fn stream_circuit_626<S: BigScanF18E5Slots, F: FnMut(&[Row])>(
    slots: &mut S,
    cfg: StreamPostConfig,
    _flip_q512_before_p15: bool,
    sink: F,
) -> StreamCircuitReport {
    use std::sync::atomic::Ordering;
    assert_eq!(cfg.max_width, TARGET_WIDTH_626, "stream_circuit_626 requires max_width==626");

    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
    let pp_peep_expand = resolve_pp_peep_expand_626();
    let pp_join_merge = resolve_pp_join_merge_626();
    post_pass::set_pp_ops_flags(true, true, true, !pp_peep_expand, true, !pp_join_merge, false);

    let walk_cfg = resolve_walk_cfg_626();
    let scan_plan = resolve_scan_plan_626();
    let lay = layout_canonical_626();
    let (mut p0_raw, mut p15_raw) = decode_patch0_and_patch15_626();
    let mut sp = StreamPostPass::new(cfg, sink);
    let mut pieces: Vec<PieceStreamMetric> = Vec::with_capacity(28);
    let mut raw_seen = 0usize;

    macro_rules! push_vec {
        ($name:expr, $rows:expr) => {{
            let rows: Vec<Row> = $rows;
            let len = rows.len();
            raw_seen += len;
            sp.set_piece_width_cap(TARGET_WIDTH_626);
            sp.push_slice(&rows);
            pieces.push(PieceStreamMetric { name: $name, raw_ops: len, width_cap: TARGET_WIDTH_626 });
        }};
    }
    macro_rules! push_stream {
        ($name:expr, $body:expr) => {{
            sp.set_piece_width_cap(TARGET_WIDTH_626);
            let mut n = 0usize;
            $body(&mut |r: Row| {
                sp.push_row(r);
                n += 1;
            });
            raw_seen += n;
            pieces.push(PieceStreamMetric { name: $name, raw_ops: n, width_cap: TARGET_WIDTH_626 });
        }};
    }

    // 1. Patch(0) (<= 559 Q; leaves PushCondition(b768) OPEN)
    {
        let mut p0 = std::mem::take(&mut p0_raw);
        transform_patch0_628(&mut p0);
        push_vec!("seg00_Patch0", p0);
        sp.enter_body_scope();
    }
    // 2. Walk 1 (Q=626, k=5, e=19, Sym-(128,128))
    push_stream!("seg01_Walk1_626", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_626);
        emit_w1_k5_e19_626(&mut e, walk_cfg);
    });
    // 3. Scan B (Q=626, e=19, Sym-(128,128))
    push_stream!("seg02_ScanB_626", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_b_626_sym128_cfg(emit, scan_plan.sb_m, scan_plan.sb_b, 44, 7);
    });
    // 4. Seam B -> I2 + I2_626 + CNEG
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_b_to_i2_626(&mut g);
        push_vec!("seg03_Seam_B_to_I2", g);
    }
    {
        let (i2, _rec) = wired_i2_626();
        push_vec!("seg04_ITEM2_626", i2);
        let mut cneg = Vec::with_capacity(120_000);
        emit_cneg_mod_p_626(Q626_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        push_vec!("seg05_CNEG_I2_626", cneg);
    }
    // 5. E1ScanD_626 (Q=626, e=18, 0 Hmr, reuses Scan B Cl[0][14400..17060])
    push_stream!("seg06_E1ScanD_626", |emit: &mut dyn FnMut(Row)| {
        let p = scan_plan.e1;
        bigscan_e1_fp17_626::emit_e1_scan_d_626_ex(emit, true, p.0, p.1, p.2, p.3, p.4, p.5);
    });
    // 6. Seam E1 -> I4 + I4_626
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e1_to_i4_626(&mut g);
        push_vec!("seg07_Seam_E1_to_I4", g);
    }
    {
        let (i4, _rec) = wired_i4_626();
        push_vec!("seg08_ITEM4_626", i4);
    }
    // 7. F18_626 (Q=626, e=18)
    push_stream!("seg09_F18_626", |emit: &mut dyn FnMut(Row)| {
        slots.emit_f18_626(emit);
    });
    // 8. Seam F18 -> W2 + W2_626 + Scan I_626 (G_CAP=0 + R2)
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_f18_to_w2_626(&mut g);
        push_vec!("seg10_Seam_F18_to_W2", g);
    }
    push_stream!("seg11_Walk2_626", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_626);
        emit_w2_k5_e19_626_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg12_ScanI_626", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_i_626_ex(emit, 39, 58, scan_plan.si_b, scan_plan.si_t, scan_plan.si_ex);
    });
    // 9. Clean-room Mid (`u_1 -> z_diff`, replaces legacy Patch(8)) + Seam Mid -> W3
    push_stream!("seg13_Mid_u1_to_zdiff_626", |emit: &mut dyn FnMut(Row)| {
        emit_mid_u1_to_zdiff_626(emit);
    });
    {
        let mut g = Vec::with_capacity(32);
        emit_seam_mid_to_w3_626(&mut g);
        push_vec!("seg14_Seam_Mid_to_W3", g);
    }
    // 10. Walk 3 + Scan B'_626 (G_CAP=0 + R2)
    push_stream!("seg15_Walk3_626", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_626);
        emit_w3_k5_e19_626_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg16_ScanBp_626", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_bp_626_sym128_ex(emit, 40, 62, scan_plan.sbp_b, scan_plan.sbp_t, scan_plan.sbp_ex);
    });
    // 11. Seam B' -> I10 + I10_626
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_bp_to_i10_626(&mut g);
        push_vec!("seg17_Seam_Bp_to_I10", g);
    }
    {
        let (i10, _rec) = wired_i10_626();
        push_vec!("seg18_ITEM10_626", i10);
    }
    // 12. E5ScanDp_626 (Q=626, e=18)
    push_stream!("seg19_E5ScanDp_626", |emit: &mut dyn FnMut(Row)| {
        slots.emit_e5_626(emit);
    });
    // 13. Seam E5 -> I12 + I12_626 + X(622)+CNEG+X(622)
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_e5_to_i12_626(&mut g);
        push_vec!("seg20_Seam_E5_to_I12", g);
    }
    {
        let (i12, _rec) = wired_i12_626();
        push_vec!("seg21_ITEM12_626", i12);
        let mut cneg = Vec::with_capacity(120_000);
        cneg.push([6, Q626_BIG4_SIGMA, NONE, NONE]);
        emit_cneg_mod_p_626(Q626_BIG4_SIGMA, &lay.y, &lay.clean[..35], &lay.r, &mut cneg);
        cneg.push([6, Q626_BIG4_SIGMA, NONE, NONE]);
        push_vec!("seg22_CNEG_I12_626", cneg);
    }
    // 14. Fp17_626 (Q=626, e=18, 0 Hmr, reuses Scan B Cl[0][14400..17060])
    push_stream!("seg23_Fp17_626", |emit: &mut dyn FnMut(Row)| {
        let p = scan_plan.fp17;
        bigscan_e1_fp17_626::emit_fp17_626_ex(emit, true, p.0, p.1, p.2, p.3, p.4, p.5);
    });
    // 15. Seam Fp17 -> W4 + W4_626 + Scan I'_626 (G_CAP=0 + R2 TTK-Lo)
    {
        let mut g = Vec::with_capacity(800);
        emit_seam_fp17_to_w4_626(&mut g);
        push_vec!("seg24_Seam_Fp17_to_W4", g);
    }
    push_stream!("seg25_Walk4_626", |emit: &mut dyn FnMut(Row)| {
        let mut e = walkpair_k5::Emit::streaming(emit, TARGET_WIDTH_626);
        emit_w4_k5_e19_626_from_erased(&mut e, walk_cfg);
    });
    push_stream!("seg26_ScanIp_626", |emit: &mut dyn FnMut(Row)| {
        cuts_walkscans_e19::emit_ip_626_ex_mb(
            emit, scan_plan.sip_br, scan_plan.sip_b, scan_plan.sip_m, scan_plan.sip_t, scan_plan.sip_ex,
        );
    });
    // 16. Patch(15)[1053..] finish (<= 548 Q, clean q512..626 = |0> entry, closes PushCondition(b768) at row 103_412!)
    {
        sp.enter_finish_scope();
        let mut p15 = std::mem::take(&mut p15_raw);
        prepare_patch15_626(&mut p15);
        push_vec!("seg27_Patch15_626", p15);
    }

    let post = sp.finish();
    // Always restore global switches cleanly so 627-B/628 paths remain 100% non-regressed!
    // (Keep OPS_NO_JOIN_MERGE untouched here; build_626_streaming_to_ops_writer resets it after h_rowa.join()!)
    let saved_no_join = crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.load(Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(saved_no_join, Ordering::Relaxed);
    super::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
    super::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);

    assert_eq!(post.raw_ops, raw_seen);
    assert!(post.max_q < 626, "stream_circuit_626: post max_q={} >= 626", post.max_q);
    assert!(post.max_bit <= 65534, "stream_circuit_626: post max_bit={} > 65534", post.max_bit);
    StreamCircuitReport {
        post,
        pieces,
        use_r2_spare: false,
        use_r3_spare: false,
    }
}

/// Production `Q = 626 Option B` streaming circuit builder (`max_q == 625`, `max_bit <= 65,534`,
/// `ops <= 3.990B`, `b65532 == 0`, `depth == 0`) directly to `OpsWriter::create_default()`.
pub fn build_626_streaming_to_ops_writer<S: BigScanF18E5Slots>(
    slots: &mut S,
    flip_q512_before_p15: bool,
) -> (StreamCircuitReport, algebra::Stats) {
    use std::sync::{mpsc, atomic::Ordering};
    let t0 = std::time::Instant::now();
    let default_threads = ram_aware_threads_626();
    let threads = std::env::var("POST_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or(default_threads);
    let row_a_cap = resolve_row_a_mbu_cap_626();
    let row_a_clears_first = resolve_row_a_clears_first_626();
    let row_a_loan_cap = resolve_row_a_loan_cap_626();
    let whole_cln_cap = resolve_whole_cln_cap_626();
    let pp_join_merge = resolve_pp_join_merge_626();
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(row_a_clears_first, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp_join_merge, Ordering::Relaxed);
    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_626,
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

    let (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats) = std::thread::scope(|sc| {
        let h_alg = sc.spawn(move || {
            let mut alg = AlgebraSink::new(TARGET_WIDTH_626, |rows: &[Row]| {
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
        });

        let h_rowa = sc.spawn(move || {
            let st = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_626, |rows: &[Row]| {
                if !rows.is_empty() {
                    tx_tail.send(rows.to_vec()).expect("tx_tail");
                }
            });
            drop(tx_tail);
            st
        });

        let (tx_ops, rx_ops) = mpsc::sync_channel::<Vec<crate::circuit::Op>>(8);

        let h_tail_fold = sc.spawn(move || {
            let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
            let (tail_stats, wc_stats, fold_stats) = {
                let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new(|op: &crate::circuit::Op| {
                    op_buf.push(*op);
                    if op_buf.len() >= 65_536 {
                        tx_ops.send(std::mem::replace(&mut op_buf, Vec::with_capacity(65_536))).expect("tx_ops");
                    }
                });
                let (t_st, w_st) = {
                    let mut wc = post_pass::WholeCleanupSink::new(
                        TARGET_WIDTH_626,
                        post_pass::WHOLE_CLEANUP_SCRATCH,
                        whole_cln_cap,
                        |rows: &[Row]| fold.push_rows(rows),
                    );
                    let mut tail_sink = TailSchnSwpSink::new_default(|rows: &[Row]| {
                        wc.push_slice(rows);
                    });
                    while let Ok(chunk) = rx_tail.recv() {
                        tail_sink.push_slice(&chunk);
                    }
                    let t_st = tail_sink.finish();
                    let w_st = wc.finish();
                    (t_st, w_st)
                };
                let f_st = fold.finish();
                if !op_buf.is_empty() {
                    tx_ops.send(op_buf).expect("tx_ops final");
                }
                (t_st, w_st, f_st)
            };
            drop(tx_ops);
            (tail_stats, wc_stats, fold_stats)
        });

        let h_writer = sc.spawn(move || {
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
        });

        let report = stream_circuit_626(slots, cfg, flip_q512_before_p15, |chunk: &[Row]| {
            if !chunk.is_empty() {
                tx_alg.send(chunk.to_vec()).expect("tx_alg");
            }
        });
        drop(tx_alg);
        let alg_stats = h_alg.join().expect("h_alg");
        let row_a_stats = h_rowa.join().expect("h_rowa");
        let (tail_stats, wc_stats, fold_stats) = h_tail_fold.join().expect("h_tail_fold");
        h_writer.join().expect("h_writer");
        (report, alg_stats, row_a_stats, tail_stats, wc_stats, fold_stats)
    });
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);

    let tail_len = post_pass::tail_rows().len() as u64;
    let final_total = fold_stats.out_ops + tail_len;
    let static_t = fold_stats.out_ccx + fold_stats.out_ccz;
    let ws_gcap0_mask = resolve_ws_gcap0_mask_626();
    eprintln!(
        "\n=== BUILD_626_STREAMING COMPLETE ({:.2}s, threads={}, ws_gcap0_mask={}, row_a_cap={}) ===",
        t0.elapsed().as_secs_f64(),
        threads,
        ws_gcap0_mask,
        row_a_cap
    );
    for p in &report.pieces {
        eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
    }
    eprintln!(
        "  post_pass : raw={} -> post={} ccx={} hmr={} chunks={} body_d1={} max_q={} max_bit={}",
        report.post.raw_ops,
        report.post.post_ops,
        report.post.post_ccx,
        report.post.post_hmr,
        report.post.chunks,
        report.post.body_chunks_at_depth1,
        report.post.max_q,
        report.post.max_bit
    );
    eprintln!(
        "  algebra   : in={} -> out={} (dropped={}) | ccx={} -> {} (saved={})",
        alg_stats.in_rows,
        alg_stats.out_rows,
        alg_stats.in_rows.saturating_sub(alg_stats.out_rows),
        alg_stats.ccx,
        alg_stats.after,
        alg_stats.ccx.saturating_sub(alg_stats.after)
    );
    eprintln!(
        "  row_a_post: in={} -> out={} (ccx={} hmr={} max_q={} max_bit={} depth={} | s1={}/{} s3={}/{} almond_stA={})",
        row_a_stats.in_rows,
        row_a_stats.out_rows,
        row_a_stats.out_ccx,
        row_a_stats.out_hmr,
        row_a_stats.max_q,
        row_a_stats.max_bit,
        row_a_stats.depth,
        row_a_stats.s1_clears,
        row_a_stats.s1_loans,
        row_a_stats.s3_clears,
        row_a_stats.s3_loans,
        row_a_stats.almond.stage_a_killed
    );
    eprintln!(
        "  whole_cln : elig={} meas={} (cap={}) simpler_ccx={} skipped_deep={}",
        wc_stats.eligible_depth1,
        wc_stats.measurements,
        whole_cln_cap,
        wc_stats.simpler_ccx,
        wc_stats.skipped_deep
    );
    eprintln!(
        "  tail_schn : out={} ccx={} hmr={} | OpFoldSink: out={} ccx={} ccz={} T={} cancels={} p02={} p15a={} p15b_ccz={} p57={}",
        tail_stats.out_rows,
        tail_stats.out_ccx,
        tail_stats.out_hmr,
        fold_stats.out_ops,
        fold_stats.out_ccx,
        fold_stats.out_ccz,
        static_t,
        fold_stats.cancels,
        fold_stats.p02_saved_ccx,
        fold_stats.p15a_saved_ccx,
        fold_stats.p15b_ccz,
        fold_stats.p57_saved_ccx
    );
    eprintln!(
        "  FINAL 626Q: total_ops={} (incl {} tail) | T={} (ccx={} ccz={}) | hmr={} | Q={} (max_q={}) | max_bit={} | depth={}",
        final_total,
        tail_len,
        static_t,
        fold_stats.out_ccx,
        fold_stats.out_ccz,
        fold_stats.out_hmr,
        fold_stats.max_q + 1,
        fold_stats.max_q,
        fold_stats.max_bit,
        fold_stats.depth
    );
    assert_eq!(
        fold_stats.max_q, 625,
        "build_626_streaming_to_ops_writer: expected exact max_q==625 (626Q), got {}",
        fold_stats.max_q
    );
    assert!(
        fold_stats.max_bit <= 65534,
        "build_626_streaming_to_ops_writer: final max_bit={} > 65534",
        fold_stats.max_bit
    );
    assert_eq!(
        fold_stats.depth, 0,
        "build_626_streaming_to_ops_writer: final depth={} != 0",
        fold_stats.depth
    );
    assert!(
        final_total <= HARD_OP_CAP_626,
        "build_626_streaming_to_ops_writer: final_total={} > {} hard cap!",
        final_total,
        HARD_OP_CAP_626
    );
    (report, alg_stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::point_add::{cuts, cuts_compact, row_to_op};
    use crate::point_add::cuts_628_wire::decode_kept_patches_628;
    use crate::point_add::walkpair_k5::{q626_default_walk_cfg, H4_LANES_626};
    use crate::sim::{SimExecState, Simulator};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    fn secp256k1_p() -> U256 {
        U256::from_str_radix(
            "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
            16,
        )
        .unwrap()
    }

    fn secp256k1_curve() -> WeierstrassEllipticCurve {
        WeierstrassEllipticCurve {
            modulus: secp256k1_p(),
            a: U256::from(0),
            b: U256::from(7),
            gx: U256::from_str_radix(
                "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798",
                16,
            )
            .unwrap(),
            gy: U256::from_str_radix(
                "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8",
                16,
            )
            .unwrap(),
            order: U256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141",
                16,
            )
            .unwrap(),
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
            for &r in chunk {
                buf.push(row_to_op(r));
            }
            s.apply_chunk(st, buf.iter());
        }
    }

    fn pack_u256_to_lanes(vals: &[U256; 64], lanes: &[u16], dst: &mut [u64]) {
        for (bit_i, &q) in lanes.iter().enumerate() {
            let mut w = 0u64;
            for shot in 0..64 {
                if vals[shot].bit(bit_i) {
                    w |= 1u64 << shot;
                }
            }
            dst[q as usize] = w;
        }
    }

    fn unpack_u256_from_lanes(lanes: &[u16], src: &[u64]) -> [U256; 64] {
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

    fn mod_add(a: U256, b: U256, p: U256) -> U256 {
        a.add_mod(b, p)
    }
    fn mod_sub(a: U256, b: U256, p: U256) -> U256 {
        if a >= b { a - b } else { p - (b - a) }
    }
    fn mod_mul(a: U256, b: U256, p: U256) -> U256 {
        a.mul_mod(b, p)
    }
    fn mod_neg(a: U256, p: U256) -> U256 {
        if a.is_zero() { U256::ZERO } else { p - a }
    }
    fn mod_inv(a: U256, p: U256) -> U256 {
        // Fermat: a^(p-2) mod p
        let exp = p - U256::from(2);
        let mut base = a % p;
        let mut res = U256::from(1);
        for i in 0..256 {
            if exp.bit(i) {
                res = res.mul_mod(base, p);
            }
            base = base.mul_mod(base, p);
        }
        res
    }

    /// Exact Sym-(128, 128) half-GCD (`r < 2^128, |v| < 2^128, r ≡ (-1)^sig * |v| * u (mod p)`).
    fn half_gcd_128(u: U256, p: U256) -> (U256, U256, bool) {
        let lim = U256::from(1u64) << 128;
        let mut r0 = p;
        let mut r1 = u;
        let mut t0 = U256::ZERO;
        let mut t0_neg = false;
        let mut t1 = U256::from(1u64);
        let mut t1_neg = false;
        while r1 >= lim {
            let (q, rem) = r0.div_rem(r1);
            let qt = q * t1;
            let (nt, nt_neg) = if t0_neg != t1_neg {
                (t0 + qt, t0_neg)
            } else if t0 >= qt {
                (t0 - qt, t0_neg)
            } else {
                (qt - t0, !t1_neg)
            };
            r0 = r1;
            r1 = rem;
            t0 = t1;
            t0_neg = t1_neg;
            t1 = nt;
            t1_neg = nt_neg;
        }
        assert!(r1 < lim && t1 < lim, "half_gcd_128 bound failed");
        (r1, t1, t1_neg)
    }

    fn gen_64_secp256k1() -> (
        [U256; 64],
        [U256; 64],
        [U256; 64],
        [U256; 64],
        [U256; 64],
        [U256; 64],
    ) {
        let c = secp256k1_curve();
        let mut xof = xof_seeded(b"q626-batch1-64-secp256k1-v1");
        let mut xs = [U256::ZERO; 64];
        let mut ys = [U256::ZERO; 64];
        let mut a_s = [U256::ZERO; 64];
        let mut ds = [U256::ZERO; 64];
        let mut rxs = [U256::ZERO; 64];
        let mut rys = [U256::ZERO; 64];
        let mut n = 0usize;
        while n < 64 {
            let mut b1 = [0u8; 32];
            let mut b2 = [0u8; 32];
            xof.read(&mut b1);
            xof.read(&mut b2);
            let k1 = U256::from_le_bytes(b1) % c.order;
            let k2 = U256::from_le_bytes(b2) % c.order;
            if k1.is_zero() || k2.is_zero() {
                continue;
            }
            let p1 = c.mul(c.gx, c.gy, k1);
            let p2 = c.mul(c.gx, c.gy, k2);
            if p1.0 == p2.0 {
                continue;
            }
            let p3 = c.add(p1.0, p1.1, p2.0, p2.1);
            xs[n] = p1.0;
            ys[n] = p1.1;
            a_s[n] = p2.0;
            ds[n] = p2.1;
            rxs[n] = p3.0;
            rys[n] = p3.1;
            n += 1;
        }
        (xs, ys, a_s, ds, rxs, rys)
    }

    fn post626_chunk(rows: &[Row]) -> Vec<Row> {
        post_pass::run_chunk_width(rows.to_vec(), post_pass::RECIPE, 626)
    }

    fn row_stats(rows: &[Row]) -> (usize, usize, usize, u16) {
        let mut ccx = 0usize;
        let mut hmr = 0usize;
        let mut mq = 0u16;
        for &r in rows {
            if r[0] == 13 {
                ccx += 1;
            } else if r[0] == 12 {
                hmr += 1;
            }
            if let Some(q) = cuts::row_max_qubit(r) {
                if q > mq {
                    mq = q;
                }
            }
        }
        (rows.len(), ccx, hmr, mq)
    }

    /// Batch-1 verification + `Patch(8)` exit & `Patch(15)` entry live-qubit probe on 64 real secp256k1 points!
    #[test]
    #[ignore]
    fn batch1_verify_and_probe_626() {
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, rys) = gen_64_secp256k1();
        let mut u1 = [U256::ZERO; 64];
        let mut w = [U256::ZERO; 64];
        let mut lam = [U256::ZERO; 64];
        let mut z_diff = [U256::ZERO; 64];
        let mut m_val = [U256::ZERO; 64];
        let mut r1 = [U256::ZERO; 64];
        let mut v1 = [U256::ZERO; 64];
        let mut sig1 = [false; 64];
        let mut r3 = [U256::ZERO; 64];
        let mut v3 = [U256::ZERO; 64];
        let mut sig3 = [false; 64];
        let mut y_i2 = [U256::ZERO; 64];
        let mut y_i2_s = [U256::ZERO; 64];
        let mut y_i10 = [U256::ZERO; 64];
        let mut y_i12_out = [U256::ZERO; 64];

        for s in 0..64 {
            u1[s] = mod_sub(xs[s], a_s[s], p);
            w[s] = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w[s], mod_inv(u1[s], p), p);
            z_diff[s] = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            // Verify exact algebraic relation `m_val == -lam * z_diff mod p`:
            assert_eq!(m_val[s], mod_neg(mod_mul(lam[s], z_diff[s], p), p), "m_val identity shot {s}");

            let (rr1, vv1, sg1) = half_gcd_128(u1[s], p);
            let (rr3, vv3, sg3) = half_gcd_128(z_diff[s], p);
            r1[s] = rr1;
            v1[s] = vv1;
            sig1[s] = sg1;
            r3[s] = rr3;
            v3[s] = vv3;
            sig3[s] = sg3;

            y_i2[s] = mod_mul(w[s], v1[s], p);
            y_i2_s[s] = if sig1[s] { mod_neg(y_i2[s], p) } else { y_i2[s] };
            assert_eq!(mod_mul(lam[s], r1[s], p), y_i2_s[s], "I4 identity shot {s}");

            y_i10[s] = mod_mul(lam[s], r3[s], p);
            // `y_i10 = lam * r3 = lam * (-1)^sig3 * |v3| * z_diff = -(-1)^sig3 * |v3| * m_val`
            // => `y_i10 / |v3| = (-1)^{!sig3} * m_val`!
            y_i12_out[s] = if !sig3[s] { mod_neg(m_val[s], p) } else { m_val[s] };
            assert_eq!(mod_mul(y_i12_out[s], v3[s], p), y_i10[s], "I12 identity shot {s}");
        }
        eprintln!("[M] Algebraic identities verified 64/64 for Sym-(128,128) secp256k1 points.");

        // -----------------------------------------------------------------
        // 1. Verify ALL 4 Big-4 Q=626 Cores + emit_cneg_mod_p_626 (RAW + POST626)
        // -----------------------------------------------------------------
        let lay626 = layout_canonical_626();
        let run_big4_check = |name: &str,
                              rows_raw: &[Row],
                              bit_lo: u16,
                              bit_hi: u16,
                              r_in: &[U256; 64],
                              y_in: &[U256; 64],
                              p_in: &[U256; 64],
                              s_in: &[bool; 64],
                              y_want: &[U256; 64]| {
            let (ro, rccx, rhmr, rmq) = row_stats(rows_raw);
            assert!(rmq < 626, "{name} RAW max_q={rmq} >= 626");
            let rows_post = post626_chunk(rows_raw);
            let (po, pccx, phmr, pmq) = row_stats(&rows_post);
            assert!(pmq < 626, "{name} POST626 max_q={pmq} >= 626");
            for (tag, rows) in [("RAW", rows_raw), ("POST626", rows_post.as_slice())] {
                let mut xof = xof_seeded(format!("b4-{name}-{tag}").as_bytes());
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(r_in, &lay626.r, &mut sim.qubits);
                pack_u256_to_lanes(y_in, &lay626.y, &mut sim.qubits);
                pack_u256_to_lanes(p_in, &lay626.pass[..110], &mut sim.qubits);
                let mut sm = 0u64;
                for s in 0..64 {
                    if s_in[s] { sm |= 1u64 << s; }
                }
                sim.qubits[Q626_BIG4_SIGMA as usize] = sm;
                let init_r: Vec<u64> = lay626.r.iter().map(|&q| sim.qubits[q as usize]).collect();
                let init_p: Vec<u64> = lay626.pass.iter().map(|&q| sim.qubits[q as usize]).collect();
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, rows);
                assert_eq!(sim.phase, 0, "{name} {tag}: phase = {:#x}", sim.phase);
                let got_y = unpack_u256_from_lanes(&lay626.y, &sim.qubits);
                for s in 0..64 {
                    assert_eq!(got_y[s], y_want[s], "{name} {tag}: y mismatch shot {s}");
                }
                for (i, &q) in lay626.r.iter().enumerate() {
                    assert_eq!(sim.qubits[q as usize], init_r[i], "{name} {tag}: r[{i}] changed");
                }
                for (i, &q) in lay626.pass.iter().enumerate() {
                    assert_eq!(sim.qubits[q as usize], init_p[i], "{name} {tag}: pass[{i}] changed");
                }
                for &q in &lay626.clean {
                    assert_eq!(sim.qubits[q as usize], 0, "{name} {tag}: clean q{q} dirty");
                }
                for b in 0..65536 {
                    if b < bit_lo as usize || b >= bit_hi as usize {
                        assert_eq!(sim.bits[b], 0, "{name} {tag}: bit {b} outside [{bit_lo}..{bit_hi}) leaked");
                    }
                }
            }
            eprintln!(
                "[M] BIG4 {name:<10} 64/64 PASS RAW+POST626 | raw={ro:>11} ccx={rccx:>10} hmr={rhmr:>7} mq={rmq} | post626={po:>11} ccx={pccx:>10} hmr={phmr:>7} mq={pmq}"
            );
        };

        let (i2_rows, i2_rec) = wired_i2_626();
        run_big4_check("I2_626", &i2_rows, i2_rec.bit_lo, i2_rec.bit_hi_excl, &v1, &w, &r1, &sig1, &y_i2);
        drop(i2_rows);
        let (i4_rows, i4_rec) = wired_i4_626();
        run_big4_check("I4_626", &i4_rows, i4_rec.bit_lo, i4_rec.bit_hi_excl, &r1, &y_i2_s, &v1, &sig1, &lam);
        drop(i4_rows);
        let (i10_rows, i10_rec) = wired_i10_626();
        run_big4_check("I10_626", &i10_rows, i10_rec.bit_lo, i10_rec.bit_hi_excl, &r3, &lam, &v3, &sig3, &y_i10);
        drop(i10_rows);
        let (i12_rows, i12_rec) = wired_i12_626();
        run_big4_check("I12_626", &i12_rows, i12_rec.bit_lo, i12_rec.bit_hi_excl, &v3, &y_i10, &r3, &sig3, &y_i12_out);
        drop(i12_rows);

        // Verify emit_cneg_mod_p_626:
        {
            let mut cneg_rows = Vec::new();
            emit_cneg_mod_p_626(
                Q626_BIG4_SIGMA,
                &lay626.y,
                &lay626.clean[..35],
                &lay626.r,
                &mut cneg_rows,
            );
            run_big4_check("CNEG_626", &cneg_rows, 0, 0, &v1, &y_i2, &r1, &sig1, &y_i2_s);
        }

        // -----------------------------------------------------------------
        // 2. Verify Patch(0) -> W1_626 -> Scan B_626 (64/64 PASS)
        // -----------------------------------------------------------------
        let mut patches = decode_kept_patches_628();
        let mut p0 = std::mem::take(&mut patches[0]);
        transform_patch0_628(&mut p0);
        let cfg = q626_default_walk_cfg();
        let mut w1_rows = Vec::new();
        {
            let mut sink = |r| w1_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, 626);
            emit_w1_k5_e19_626(&mut e, cfg);
        }
        let mut sb_rows = Vec::new();
        cuts_walkscans_e19::emit_b_626_sym128(&mut |r| sb_rows.push(r));

        let (w1o, w1ccx, w1hmr, w1mq) = row_stats(&w1_rows);
        let (sbo, sbccx, sbhmr, sbmq) = row_stats(&sb_rows);
        assert!(w1mq < 626 && sbmq < 626);
        let w1_post = post626_chunk(&w1_rows);
        let sb_post = post626_chunk(&sb_rows);
        let (w1po, w1pccx, w1phmr, w1pmq) = row_stats(&w1_post);
        let (sbpo, sbpccx, sbphmr, sbpmq) = row_stats(&sb_post);
        assert!(w1pmq < 626 && sbpmq < 626);
        eprintln!("[M] W1_626    raw={w1o:>11} ccx={w1ccx:>10} hmr={w1hmr:>7} mq={w1mq} | post626={w1po:>11} ccx={w1pccx:>10} hmr={w1phmr:>7} mq={w1pmq}");
        eprintln!("[M] ScanB_626 raw={sbo:>11} ccx={sbccx:>10} hmr={sbhmr:>7} mq={sbmq} | post626={sbpo:>11} ccx={sbpccx:>10} hmr={sbphmr:>7} mq={sbpmq}");

        let mut xof_p0 = xof_seeded(b"q626-first-half");
        let mut sim1 = Simulator::new(626, 65536, &mut xof_p0);
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        pack_u256_to_lanes(&xs, &q0_256, &mut sim1.qubits);
        pack_u256_to_lanes(&ys, &q256_512, &mut sim1.qubits);
        pack_u256_to_lanes(&a_s, &q0_256, &mut sim1.bits);
        pack_u256_to_lanes(&ds, &q256_512, &mut sim1.bits);
        let mut st1 = SimExecState::new();
        sim_rows(&mut sim1, &mut st1, &p0);
        assert_eq!(sim1.bits[768], u64::MAX, "b768 must be 1 on all 64 shots");

        sim_rows(&mut sim1, &mut st1, &w1_post);
        // Check W1 exit:
        let got_r1 = unpack_u256_from_lanes(&(0..128u16).collect::<Vec<_>>(), &sim1.qubits);
        let got_v1 = unpack_u256_from_lanes(&V_LANES_E19_626, &sim1.qubits);
        let mut w_lo_want = [U256::ZERO; 64];
        for s in 0..64 {
            assert_eq!(got_r1[s], r1[s], "W1 r1 mismatch shot {s}");
            assert_eq!(got_v1[s], v1[s], "W1 |v1| mismatch shot {s}");
            assert_eq!(((sim1.qubits[SIG_LANE_626 as usize] >> s) & 1) != 0, sig1[s], "W1 sig1 mismatch shot {s}");
            w_lo_want[s] = w[s] & ((U256::from(1u64) << 237) - U256::from(1u64));
        }
        let got_wlo = unpack_u256_from_lanes(&(256..493u16).collect::<Vec<_>>(), &sim1.qubits);
        for s in 0..64 {
            assert_eq!(got_wlo[s], w_lo_want[s], "W1 w_lo mismatch shot {s}");
        }
        for q in (128..256u16).chain(H4_LANES_626) {
            assert_eq!(sim1.qubits[q as usize], 0, "W1 clean q{q} dirty");
        }
        eprintln!("[M] Patch(0) -> W1_626 (POST626) 64/64 PASS!");

        sim_rows(&mut sim1, &mut st1, &sb_post);
        // Check Scan B exit: w[237..256] in B_OUT_LANES_626 = 237..256!
        let mut w_full_lanes: Vec<u16> = (256..493u16).collect();
        w_full_lanes.extend_from_slice(&cuts_walkscans_e19::B_OUT_LANES_626);
        let got_w_full = unpack_u256_from_lanes(&w_full_lanes, &sim1.qubits);
        for s in 0..64 {
            assert_eq!(got_w_full[s], w[s], "Scan B_626 w mismatch shot {s}");
        }
        for q in (128..237u16).chain(H4_LANES_626) {
            assert_eq!(sim1.qubits[q as usize], 0, "Scan B_626 clean q{q} dirty");
        }
        for &b in &cuts_walkscans_e19::B_REPAY_626 {
            assert_eq!(sim1.bits[b as usize], 0, "Scan B_626 repay bit {b} not cleared");
        }
        for b in 62500..62507 {
            assert_eq!(sim1.bits[b], 0, "Scan B_626 y_lo bit {b} not cleared");
        }
        assert_eq!(sim1.bits[cuts_walkscans_e19::WS_MBU_BIT_627 as usize], 0);
        eprintln!("[M] Scan B_626 (POST626) 64/64 PASS! (Cl[0][14400..=17059] populated)");

        // Save Patch(0) bits + W1->W2 private bits + phase to feed directly into W2 -> Scan I -> Patch(8)!
        let saved_bits_after_sb = sim1.bits.clone();
        let saved_phase_after_sb = sim1.phase;

        // -----------------------------------------------------------------
        // 3. Verify W2_626 -> Scan I_626 -> Patch(8)_626 + PROBE Patch(8) exit!
        // -----------------------------------------------------------------
        let mut w2_rows = Vec::new();
        {
            let mut sink = |r| w2_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, 626);
            emit_w2_k5_e19_626_from_erased(&mut e, cfg);
        }
        let mut si_rows = Vec::new();
        cuts_walkscans_e19::emit_i_626(&mut |r| si_rows.push(r));
        let (w2o, w2ccx, w2hmr, w2mq) = row_stats(&w2_rows);
        let (sio, siccx, sihmr, simq) = row_stats(&si_rows);
        assert!(w2mq < 626 && simq < 626);
        let w2_post = post626_chunk(&w2_rows);
        let si_post = post626_chunk(&si_rows);
        let (w2po, w2pccx, w2phmr, w2pmq) = row_stats(&w2_post);
        let (sipo, sipccx, siphmr, sipmq) = row_stats(&si_post);
        assert!(w2pmq < 626 && sipmq < 626);
        eprintln!("[M] W2_626    raw={w2o:>11} ccx={w2ccx:>10} hmr={w2hmr:>7} mq={w2mq} | post626={w2po:>11} ccx={w2pccx:>10} hmr={w2phmr:>7} mq={w2pmq}");
        eprintln!("[M] ScanI_626 raw={sio:>11} ccx={siccx:>10} hmr={sihmr:>7} mq={simq} | post626={sipo:>11} ccx={sipccx:>10} hmr={siphmr:>7} mq={sipmq}");

        let mut xof_w2 = xof_seeded(b"q626-w2-si-p8");
        let mut sim2 = Simulator::new(626, 65536, &mut xof_w2);
        sim2.bits.copy_from_slice(&saved_bits_after_sb);
        sim2.phase = saved_phase_after_sb;
        pack_u256_to_lanes(&r1, &(0..128u16).collect::<Vec<_>>(), &mut sim2.qubits);
        pack_u256_to_lanes(&v1, &V_LANES_E19_626, &mut sim2.qubits);
        let mut s1m = 0u64;
        for s in 0..64 {
            if sig1[s] { s1m |= 1u64 << s; }
        }
        sim2.qubits[SIG_LANE_626 as usize] = s1m;
        pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim2.qubits);
        // Simulate W2_ENTRY_HMR_E19_626 erasure of lam[237..256] on clean temp lanes (using `128..147`):
        let mut hmr_prep = Vec::new();
        for (j, &(_, bit)) in W2_ENTRY_HMR_E19_626.iter().enumerate() {
            let tmp_q = 128 + j as u16;
            let mut mask = 0u64;
            for s in 0..64 {
                if lam[s].bit(237 + j) { mask |= 1u64 << s; }
            }
            sim2.qubits[tmp_q as usize] = mask;
            hmr_prep.push([12, tmp_q, bit, NONE]);
        }
        let mut st2 = SimExecState::new();
        // Match Patch(0) open PushCondition(768) scope:
        sim_rows(&mut sim2, &mut st2, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim2, &mut st2, &hmr_prep);
        sim_rows(&mut sim2, &mut st2, &w2_post);
        sim_rows(&mut sim2, &mut st2, &si_post);

        let got_u1 = unpack_u256_from_lanes(&q0_256, &sim2.qubits);
        let got_lam = unpack_u256_from_lanes(&q256_512, &sim2.qubits);
        for s in 0..64 {
            assert_eq!(got_u1[s], u1[s], "W2->ScanI u1 mismatch shot {s}");
            assert_eq!(got_lam[s], lam[s], "W2->ScanI lam mismatch shot {s}");
            let want_532 = !resolve_scani_q532_clean_626() && ((u1[s].as_limbs()[0] & 0xffff) + 977 >= 65536);
            assert_eq!(((sim2.qubits[532] >> s) & 1) != 0, want_532, "W2->ScanI q532 mismatch shot {s}");
        }
        for q in (512..626).filter(|&q| q != 532) {
            assert_eq!(sim2.qubits[q], 0, "W2->ScanI clean q{q} dirty");
        }
        assert_eq!(sim2.phase, 0, "W1->ScanB + W2->ScanI phase leak: {:#x}", sim2.phase);
        for b in 62552..=63188 {
            assert_eq!(sim2.bits[b], 0, "W1/W2 private bit {b} leaked");
        }
        for &b in &cuts_walkscans_e19::I_REPAY_627 {
            assert_eq!(sim2.bits[b as usize], 0, "Scan I repay bit {b} leaked");
        }
        eprintln!("[M] W1->ScanB + W2->ScanI (POST626) 64/64 PASS with ZERO phase/anc/bit error!");

        // Run Patch(8) compacted to Q = 626!
        let mut p8 = std::mem::take(&mut patches[8]);
        let rec8 = cuts_compact::compact_patch8_ptops(&mut p8, 626);
        let (p8o, p8ccx, p8hmr, p8mq) = row_stats(&p8);
        assert!(p8mq < 626, "Patch(8) max_q={p8mq} >= 626");
        let p8_post = post626_chunk(&p8);
        let (p8po, p8pccx, p8phmr, p8pmq) = row_stats(&p8_post);
        assert!(p8pmq < 626);
        eprintln!("[M] Patch8_626 raw={p8o:>11} ccx={p8ccx:>10} hmr={p8hmr:>7} mq={p8mq} | post626={p8po:>11} ccx={p8pccx:>10} hmr={p8phmr:>7} mq={p8pmq}");
        let bits_before_p8 = sim2.bits.clone();
        sim_rows(&mut sim2, &mut st2, &p8_post);
        let got_zdiff = unpack_u256_from_lanes(&q0_256, &sim2.qubits);
        let got_lam_p8 = unpack_u256_from_lanes(&q256_512, &sim2.qubits);
        let mut z_ok = 0usize;
        let mut l_ok = 0usize;
        for s in 0..64 {
            if got_zdiff[s] == z_diff[s] { z_ok += 1; }
            if got_lam_p8[s] == lam[s] { l_ok += 1; }
        }
        eprintln!("[M] PROBE Patch(8)_626 exit: z_diff_ok={z_ok}/64 lam_ok={l_ok}/64 phase={:#x}", sim2.phase);
        assert_eq!(z_ok, 64, "Patch(8)_626 z_diff_ok != 64!");
        assert_eq!(l_ok, 64, "Patch(8)_626 lam_ok != 64!");
        assert_eq!(sim2.phase, 0, "Patch(8)_626 phase leak!");
        let mut nz_hi = Vec::new();
        for q in 512..626 {
            if sim2.qubits[q] != 0 {
                // Check common identities:
                let mut m_z977 = 0u64;
                let mut m_l977 = 0u64;
                let mut m_u977 = 0u64;
                for s in 0..64 {
                    if (z_diff[s].as_limbs()[0] & 0xffff) + 977 >= 65536 { m_z977 |= 1u64 << s; }
                    if (lam[s].as_limbs()[0] & 0xffff) + 977 >= 65536 { m_l977 |= 1u64 << s; }
                    if (u1[s].as_limbs()[0] & 0xffff) + 977 >= 65536 { m_u977 |= 1u64 << s; }
                }
                let tag = if sim2.qubits[q] == m_z977 { "carry16(z_diff+977)" }
                    else if sim2.qubits[q] == m_l977 { "carry16(lam+977)" }
                    else if sim2.qubits[q] == m_u977 { "carry16(u1+977)" }
                    else { "OTHER" };
                nz_hi.push((q, sim2.qubits[q], tag));
            }
        }
        eprintln!("[M] PROBE Patch(8)_626 exit non-zero qubits >= 512: {:?}", nz_hi);
        let mut changed_bits = Vec::new();
        for b in 0..65536 {
            if sim2.bits[b] != bits_before_p8[b] {
                changed_bits.push(b);
            }
        }
        eprintln!(
            "[M] PROBE Patch(8)_626 changed classical bits count={} first20={:?}",
            changed_bits.len(),
            &changed_bits[..changed_bits.len().min(20)]
        );
        // Check rec8.exit_v2p non-identity entries for live qubits:
        let mut non_id = Vec::new();
        for lq in 0..633usize {
            let pq = rec8.exit_v2p[lq];
            if pq != NONE && pq as usize != lq {
                non_id.push((lq, pq));
            }
        }
        eprintln!("[M] PROBE Patch(8)_626 exit_v2p non-identity: {:?}", non_id);

        // -----------------------------------------------------------------
        // 4. Verify W3_626 -> Scan B'_626 AND W4_626 -> Scan I'_626 -> Patch(15)
        // -----------------------------------------------------------------
        let mut w3_rows = Vec::new();
        {
            let mut sink = |r| w3_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, 626);
            emit_w3_k5_e19_626_from_erased(&mut e, cfg);
        }
        let mut sbp_rows = Vec::new();
        cuts_walkscans_e19::emit_bp_626_sym128(&mut |r| sbp_rows.push(r));
        let mut w4_rows = Vec::new();
        {
            let mut sink = |r| w4_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, 626);
            emit_w4_k5_e19_626_from_erased(&mut e, cfg);
        }
        let mut sip_rows = Vec::new();
        cuts_walkscans_e19::emit_ip_626(&mut |r| sip_rows.push(r));

        let w3_post = post626_chunk(&w3_rows);
        let sbp_post = post626_chunk(&sbp_rows);
        let w4_post = post626_chunk(&w4_rows);
        let sip_post = post626_chunk(&sip_rows);
        let (w3po, w3pccx, w3phmr, w3pmq) = row_stats(&w3_post);
        let (sbppo, sbppccx, sbpphmr, sbppmq) = row_stats(&sbp_post);
        let (w4po, w4pccx, w4phmr, w4pmq) = row_stats(&w4_post);
        let (sippo, sippccx, sipphmr, sippmq) = row_stats(&sip_post);
        assert!(w3pmq < 626 && sbppmq < 626 && w4pmq < 626 && sippmq < 626);
        eprintln!("[M] W3_626     post626={w3po:>11} ccx={w3pccx:>10} hmr={w3phmr:>7} mq={w3pmq}");
        eprintln!("[M] ScanBp_626 post626={sbppo:>11} ccx={sbppccx:>10} hmr={sbpphmr:>7} mq={sbppmq}");
        eprintln!("[M] W4_626     post626={w4po:>11} ccx={w4pccx:>10} hmr={w4phmr:>7} mq={w4pmq}");
        eprintln!("[M] ScanIp_626 post626={sippo:>11} ccx={sippccx:>10} hmr={sipphmr:>7} mq={sippmq}");

        // Test W3 -> Scan B'
        let mut xof_w3 = xof_seeded(b"q626-w3-sbp");
        let mut sim3 = Simulator::new(626, 65536, &mut xof_w3);
        sim3.bits.copy_from_slice(&sim2.bits);
        pack_u256_to_lanes(&z_diff, &q0_256, &mut sim3.qubits);
        pack_u256_to_lanes(&lam, &q256_512, &mut sim3.qubits);
        let mut st3 = SimExecState::new();
        sim_rows(&mut sim3, &mut st3, &[[15, 768, NONE, NONE]]);
        let hmr_w3: Vec<Row> = W3_ENTRY_HMR_E19_626.iter().map(|&(q, b)| [12, q, b, NONE]).collect();
        sim_rows(&mut sim3, &mut st3, &hmr_w3);
        sim_rows(&mut sim3, &mut st3, &w3_post);
        sim_rows(&mut sim3, &mut st3, &sbp_post);
        let got_r3 = unpack_u256_from_lanes(&(0..128u16).collect::<Vec<_>>(), &sim3.qubits);
        let got_v3 = unpack_u256_from_lanes(&V_LANES_E19_626, &sim3.qubits);
        let mut lam_full_lanes: Vec<u16> = (256..493u16).collect();
        lam_full_lanes.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626);
        let got_lam_bp = unpack_u256_from_lanes(&lam_full_lanes, &sim3.qubits);
        for s in 0..64 {
            assert_eq!(got_r3[s], r3[s], "W3->ScanBp r3 mismatch shot {s}");
            assert_eq!(got_v3[s], v3[s], "W3->ScanBp |v3| mismatch shot {s}");
            assert_eq!(((sim3.qubits[SIG_LANE_626 as usize] >> s) & 1) != 0, sig3[s], "W3->ScanBp sig3 mismatch shot {s}");
            assert_eq!(got_lam_bp[s], lam[s], "W3->ScanBp lam mismatch shot {s}");
        }
        for q in (128..237u16).chain(H4_LANES_626) {
            assert_eq!(sim3.qubits[q as usize], 0, "Scan B'_626 clean q{q} dirty");
        }
        for &b in &cuts_walkscans_e19::BP_REPAY_627 {
            assert_eq!(sim3.bits[b as usize], 0, "Scan B'_626 repay bit {b} leaked");
        }
        eprintln!("[M] W3_626 -> Scan B'_626 (POST626) 64/64 PASS!");

        // Test W4 -> Scan I' -> Patch(15) probe!
        let mut xof_w4 = xof_seeded(b"q626-w4-sip-p15");
        let mut sim4 = Simulator::new(626, 65536, &mut xof_w4);
        sim4.bits.copy_from_slice(&sim3.bits);
        sim4.phase = sim3.phase;
        pack_u256_to_lanes(&r3, &(0..128u16).collect::<Vec<_>>(), &mut sim4.qubits);
        pack_u256_to_lanes(&v3, &V_LANES_E19_626, &mut sim4.qubits);
        let mut s3m = 0u64;
        for s in 0..64 {
            if sig3[s] { s3m |= 1u64 << s; }
        }
        sim4.qubits[SIG_LANE_626 as usize] = s3m;
        pack_u256_to_lanes(&m_val, &(256..493u16).collect::<Vec<_>>(), &mut sim4.qubits);
        let mut hmr_w4 = Vec::new();
        for (j, &(_, bit)) in W4_ENTRY_HMR_E19_626.iter().enumerate() {
            let tmp_q = 128 + j as u16;
            let mut mask = 0u64;
            for s in 0..64 {
                if m_val[s].bit(237 + j) { mask |= 1u64 << s; }
            }
            sim4.qubits[tmp_q as usize] = mask;
            hmr_w4.push([12, tmp_q, bit, NONE]);
        }
        let mut st4 = SimExecState::new();
        sim_rows(&mut sim4, &mut st4, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim4, &mut st4, &hmr_w4);
        sim_rows(&mut sim4, &mut st4, &w4_post);
        sim_rows(&mut sim4, &mut st4, &sip_post);

        let got_z4 = unpack_u256_from_lanes(&q0_256, &sim4.qubits);
        let got_m4 = unpack_u256_from_lanes(&q256_512, &sim4.qubits);
        for s in 0..64 {
            assert_eq!(got_z4[s], z_diff[s], "W4->ScanIp z_diff mismatch shot {s}");
            assert_eq!(got_m4[s], m_val[s], "W4->ScanIp m_val mismatch shot {s}");
        }
        for q in 512..626 {
            assert_eq!(sim4.qubits[q], 0, "W4->ScanIp clean q{q} dirty");
        }
        assert_eq!(sim4.phase, 0, "W3->ScanBp + W4->ScanIp phase leak: {:#x}", sim4.phase);
        for b in 62552..=63188 {
            assert_eq!(sim4.bits[b], 0, "W3/W4 private bit {b} leaked");
        }
        for &b in &cuts_walkscans_e19::IP_REPAY_627 {
            assert_eq!(sim4.bits[b as usize], 0, "Scan Ip repay bit {b} leaked");
        }
        eprintln!("[M] W3->ScanB' + W4->ScanI' (POST626) 64/64 PASS with ZERO phase/anc/bit error!");

        // Now verify Patch(15)[1053..] directly on top of clean W4->ScanI' exit (ALL q512..626 = |0>)!
        let mut p15 = std::mem::take(&mut patches[15]);
        prepare_patch15_626(&mut p15);
        let mut x_t = xof_seeded(b"p15-probe");
        let mut sm = Simulator::new(626, 65536, &mut x_t);
        sm.qubits.copy_from_slice(&sim4.qubits);
        sm.bits.copy_from_slice(&sim4.bits);
        let mut stt = SimExecState::new();
        sim_rows(&mut sm, &mut stt, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sm, &mut stt, &p15);
        let gx = unpack_u256_from_lanes(&q0_256, &sm.qubits);
        let gy = unpack_u256_from_lanes(&q256_512, &sm.qubits);
        let xok = (0..64).filter(|&s| gx[s] == rxs[s]).count();
        let yok = (0..64).filter(|&s| gy[s] == rys[s]).count();
        let nz_anc: Vec<usize> = (512..626).filter(|&q| sm.qubits[q] != 0).collect();
        let nz_bits: Vec<usize> = (512..65536).filter(|&b| sm.bits[b] != 0).collect();
        eprintln!(
            "[M] Patch(15)[1053..] clean entry: rx_ok={xok}/64 ry_ok={yok}/64 phase={:#x} nz_anc={:?} nz_bits_cnt={}",
            sm.phase, nz_anc, nz_bits.len()
        );
        assert_eq!(xok, 64, "Patch(15)[1053..] rx_ok != 64!");
        assert_eq!(yok, 64, "Patch(15)[1053..] ry_ok != 64!");
        assert_eq!(sm.phase, 0, "Patch(15)[1053..] phase != 0!");
        assert!(nz_anc.is_empty(), "Patch(15)[1053..] dirty ancillas: {:?}", nz_anc);
        eprintln!("BATCH1_VERIFY_AND_PROBE_626_DONE");
    }

    /// Fast RAW diagnostic (~30s): tests `emit_mid_u1_to_zdiff_626`, diagnoses `W3 -> ScanBp_626` (all 64 shots),
    /// and verifies `W4 -> ScanIp_626 -> Patch(15)` probe (with `G_CAP -> 0` + Round-2 walk-scan cuts).
    #[test]
    #[ignore]
    fn diag_sbp_w4_sip_p15_626() {
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, rys) = gen_64_secp256k1();
        let mut u1 = [U256::ZERO; 64];
        let mut w = [U256::ZERO; 64];
        let mut lam = [U256::ZERO; 64];
        let mut z_diff = [U256::ZERO; 64];
        let mut m_val = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64];
        let mut v3 = [U256::ZERO; 64];
        let mut sig3 = [false; 64];
        for s in 0..64 {
            u1[s] = mod_sub(xs[s], a_s[s], p);
            w[s] = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w[s], mod_inv(u1[s], p), p);
            z_diff[s] = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff[s], p);
            r3[s] = rr3;
            v3[s] = vv3;
            sig3[s] = ss3;
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();

        // 1. Verify clean-room `emit_mid_u1_to_zdiff_626` 64/64 RAW + POST626!
        {
            let mut mid_rows = Vec::new();
            emit_mid_u1_to_zdiff_626(&mut |r| mid_rows.push(r));
            let (mo, mccx, mhmr, mmq) = row_stats(&mid_rows);
            assert!(mmq < 626);
            let mid_post = post626_chunk(&mid_rows);
            let (mpo, mpccx, mphmr, mpmq) = row_stats(&mid_post);
            assert!(mpmq < 626);
            for (tag, rows) in [("RAW", &mid_rows), ("POST626", &mid_post)] {
                let mut xof = xof_seeded(b"mid-u1-zdiff");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&u1, &q0_256, &mut sim.qubits);
                pack_u256_to_lanes(&lam, &q256_512, &mut sim.qubits);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                let mut c977 = 0u64;
                for s in 0..64 {
                    if (u1[s].as_limbs()[0] & 0xffff) + 977 >= 65536 {
                        c977 |= 1u64 << s;
                    }
                }
                sim.qubits[532] = if resolve_scani_q532_clean_626() { 0 } else { c977 };
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, rows);
                let gz = unpack_u256_from_lanes(&q0_256, &sim.qubits);
                let gl = unpack_u256_from_lanes(&q256_512, &sim.qubits);
                for s in 0..64 {
                    assert_eq!(gz[s], z_diff[s], "mid {tag} z_diff mismatch shot {s}");
                    assert_eq!(gl[s], lam[s], "mid {tag} lam mismatch shot {s}");
                }
                for q in 512..626 {
                    assert_eq!(sim.qubits[q], 0, "mid {tag} anc q{q} dirty");
                }
                for b in 512..65536 {
                    assert_eq!(sim.bits[b], 0, "mid {tag} bit {b} leaked");
                }
                assert_eq!(sim.phase, 0, "mid {tag} phase != 0");
            }
            eprintln!("[M] MID u1->zdiff 64/64 PASS RAW+POST626 | raw={mo} ccx={mccx} hmr={mhmr} mq={mmq} | post626={mpo} ccx={mpccx} hmr={mphmr} mq={mpmq}");
        }

        // Enable verified Round-2 bonus walk-scan cuts (`-8.80M` exact 0-lam)!
        crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, std::sync::atomic::Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, std::sync::atomic::Ordering::Relaxed);

        // 2. Diagnose RAW `ScanBp_626` (G_CAP=0 + WS_ZERO_MAJ_RELOAD=true) directly on exact W3 exit!
        let mut sbp_rows = Vec::new();
        cuts_walkscans_e19::emit_bp_626_sym128(&mut |r| sbp_rows.push(r));
        let (sbpo, sbpccx, sbphmr, sbpmq) = row_stats(&sbp_rows);
        eprintln!("[M] ScanBp_626 (G0+R2) RAW ops={sbpo} ccx={sbpccx} hmr={sbphmr} mq={sbpmq}");
        {
            let mut xof = xof_seeded(b"diag-sbp");
            let mut sim = Simulator::new(626, 65536, &mut xof);
            pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
            pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
            pack_u256_to_lanes(&r3, &(0..128u16).collect::<Vec<_>>(), &mut sim.qubits);
            pack_u256_to_lanes(&v3, &V_LANES_E19_626, &mut sim.qubits);
            let mut s3m = 0u64;
            for s in 0..64 {
                if sig3[s] { s3m |= 1u64 << s; }
            }
            sim.qubits[SIG_LANE_626 as usize] = s3m;
            pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
            // Also record Hmr bits on clean temp lanes 128..147 to verify phase cancellation:
            let mut hmr_bp = Vec::new();
            for (j, &b) in cuts_walkscans_e19::BP_REPAY_627.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 {
                    if lam[s].bit(237 + j) { m |= 1u64 << s; }
                }
                sim.qubits[128 + j] = m;
                hmr_bp.push([12, 128 + j as u16, b, NONE]);
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &hmr_bp);
            sim_rows(&mut sim, &mut st, &sbp_rows);
            let mut lam_lanes: Vec<u16> = (256..493u16).collect();
            lam_lanes.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626);
            let gl = unpack_u256_from_lanes(&lam_lanes, &sim.qubits);
            let ok = (0..64).filter(|&s| gl[s] == lam[s]).count();
            let r_ok = (0..64).filter(|&s| unpack_u256_from_lanes(&(0..128u16).collect::<Vec<_>>(), &sim.qubits)[s] == r3[s]).count();
            let v_ok = (0..64).filter(|&s| unpack_u256_from_lanes(&V_LANES_E19_626, &sim.qubits)[s] == v3[s]).count();
            let dirty_anc: Vec<usize> = (128..237).chain(H4_LANES_626.iter().map(|&q| q as usize)).filter(|&q| sim.qubits[q] != 0).collect();
            eprintln!("[M] DIAG ScanBp_626 RAW: lam_ok={ok}/64 r3_ok={r_ok}/64 v3_ok={v_ok}/64 phase={:#x} dirty_anc={:?}", sim.phase, dirty_anc);
            for s in 0..64 {
                if gl[s] != lam[s] {
                    eprintln!("  FAIL shot {s}: got_hi={:#x} want_hi={:#x} sig3={} v3_even={}", (gl[s] >> 237usize).as_limbs()[0], (lam[s] >> 237usize).as_limbs()[0], sig3[s], !v3[s].bit(0));
                }
            }
            assert_eq!(ok, 64, "ScanBp_626 RAW lam_ok != 64!");
            assert_eq!(r_ok, 64, "ScanBp_626 RAW r3_ok != 64!");
            assert_eq!(v_ok, 64, "ScanBp_626 RAW v3_ok != 64!");
            assert_eq!(sim.phase, 0, "ScanBp_626 RAW phase leak!");
            assert!(dirty_anc.is_empty(), "ScanBp_626 RAW dirty_anc: {:?}", dirty_anc);
        }

        // 3. Verify RAW `W3 -> ScanBp` + `W4 -> ScanIp` + PROBE `Patch(15)`!
        let cfg = walkpair_k5::WalkConfig::n256_q626_c20_k123();
        let mut w3_rows = Vec::new();
        {
            let mut sink = |r| w3_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, 626);
            emit_w3_k5_e19_626_from_erased(&mut e, cfg);
        }
        let mut w4_rows = Vec::new();
        {
            let mut sink = |r| w4_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, 626);
            emit_w4_k5_e19_626_from_erased(&mut e, cfg);
        }
        let mut sip_rows = Vec::new();
        cuts_walkscans_e19::emit_ip_626(&mut |r| sip_rows.push(r));
        let (sipo, sipccx, siphmr, sipmq) = row_stats(&sip_rows);
        eprintln!("[M] ScanIp_626 (G0+R2) RAW ops={sipo} ccx={sipccx} hmr={siphmr} mq={sipmq}");

        let mut patches = decode_kept_patches_628();
        let mut p0 = std::mem::take(&mut patches[0]);
        transform_patch0_628(&mut p0);
        let mut p15 = std::mem::take(&mut patches[15]);
        prepare_patch15_626(&mut p15);
        drop(patches);

        // Run Patch(0) to get exact Patch(0) classical bits (b768 + b512..=9985), then W3+W4+ScanIp -> Patch(15)!
        let mut xof0 = xof_seeded(b"diag-p0-w3-w4-p15");
        let mut sim0 = Simulator::new(626, 65536, &mut xof0);
        pack_u256_to_lanes(&xs, &q0_256, &mut sim0.qubits);
        pack_u256_to_lanes(&ys, &q256_512, &mut sim0.qubits);
        pack_u256_to_lanes(&a_s, &q0_256, &mut sim0.bits);
        pack_u256_to_lanes(&ds, &q256_512, &mut sim0.bits);
        let mut st0 = SimExecState::new();
        sim_rows(&mut sim0, &mut st0, &p0);
        let p0_bits = sim0.bits.clone();

        // Run W3 on (z_diff, lam_lo) to generate W3->W4 private bits & phase, then W4 + ScanIp!
        let mut sim3 = Simulator::new(626, 65536, &mut xof0);
        sim3.bits.copy_from_slice(&p0_bits);
        pack_u256_to_lanes(&z_diff, &q0_256, &mut sim3.qubits);
        pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim3.qubits);
        let mut st3 = SimExecState::new();
        sim_rows(&mut sim3, &mut st3, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim3, &mut st3, &w3_rows);
        let w3_bits = sim3.bits.clone();
        let w3_ph = sim3.phase;

        let mut sim4 = Simulator::new(626, 65536, &mut xof0);
        sim4.bits.copy_from_slice(&w3_bits);
        sim4.phase = w3_ph;
        pack_u256_to_lanes(&r3, &(0..128u16).collect::<Vec<_>>(), &mut sim4.qubits);
        pack_u256_to_lanes(&v3, &V_LANES_E19_626, &mut sim4.qubits);
        let mut s3m = 0u64;
        for s in 0..64 {
            if sig3[s] { s3m |= 1u64 << s; }
        }
        sim4.qubits[SIG_LANE_626 as usize] = s3m;
        pack_u256_to_lanes(&m_val, &(256..493u16).collect::<Vec<_>>(), &mut sim4.qubits);
        let mut hmr_w4 = Vec::new();
        for (j, &(_, bit)) in W4_ENTRY_HMR_E19_626.iter().enumerate() {
            let mut m = 0u64;
            for s in 0..64 {
                if m_val[s].bit(237 + j) { m |= 1u64 << s; }
            }
            sim4.qubits[128 + j] = m;
            hmr_w4.push([12, 128 + j as u16, bit, NONE]);
        }
        let mut st4 = SimExecState::new();
        sim_rows(&mut sim4, &mut st4, &[[15, 768, NONE, NONE]]);
        sim_rows(&mut sim4, &mut st4, &hmr_w4);
        sim_rows(&mut sim4, &mut st4, &w4_rows);
        sim_rows(&mut sim4, &mut st4, &sip_rows);

        let gz4 = unpack_u256_from_lanes(&q0_256, &sim4.qubits);
        let gm4 = unpack_u256_from_lanes(&q256_512, &sim4.qubits);
        let z4_ok = (0..64).filter(|&s| gz4[s] == z_diff[s]).count();
        let m4_ok = (0..64).filter(|&s| gm4[s] == m_val[s]).count();
        let nz4: Vec<usize> = (512..626).filter(|&q| sim4.qubits[q] != 0).collect();
        eprintln!("[M] W3+W4->ScanIp_626 (G0+R2) RAW: z_diff_ok={z4_ok}/64 m_ok={m4_ok}/64 phase={:#x} nz_512={:?}", sim4.phase, nz4);
        assert_eq!(z4_ok, 64);
        assert_eq!(m4_ok, 64);
        assert_eq!(sim4.phase, 0);

        // Verify Patch(15)[1053..] directly on clean W4->ScanIp exit (ALL q512..626 = |0>)!
        {
            let mut x_t = xof_seeded(b"p15-probe");
            let mut sm = Simulator::new(626, 65536, &mut x_t);
            sm.qubits.copy_from_slice(&sim4.qubits);
            sm.bits.copy_from_slice(&sim4.bits);
            let mut stt = SimExecState::new();
            sim_rows(&mut sm, &mut stt, &[[15, 768, NONE, NONE]]);
            sim_rows(&mut sm, &mut stt, &p15);
            let gx = unpack_u256_from_lanes(&q0_256, &sm.qubits);
            let gy = unpack_u256_from_lanes(&q256_512, &sm.qubits);
            let xok = (0..64).filter(|&s| gx[s] == rxs[s]).count();
            let yok = (0..64).filter(|&s| gy[s] == rys[s]).count();
            let nz_anc: Vec<usize> = (512..626).filter(|&q| sm.qubits[q] != 0).collect();
            let nz_bits: Vec<usize> = (512..65536).filter(|&b| sm.bits[b] != 0).collect();
            eprintln!(
                "[M] Patch(15)[1053..] (as_is clean): rx_ok={xok}/64 ry_ok={yok}/64 phase={:#x} nz_anc={:?} nz_bits_cnt={}",
                sm.phase, nz_anc, nz_bits.len()
            );
            assert_eq!(xok, 64, "Patch(15)[1053..] rx_ok != 64!");
            assert_eq!(yok, 64, "Patch(15)[1053..] ry_ok != 64!");
            assert_eq!(sm.phase, 0, "Patch(15)[1053..] phase != 0!");
            assert!(nz_anc.is_empty(), "Patch(15)[1053..] dirty ancillas: {:?}", nz_anc);
        }
        crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, std::sync::atomic::Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, std::sync::atomic::Ordering::Relaxed);
        eprintln!("DIAG_SBP_W4_SIP_P15_626_DONE");
    }

    /// Dedicated exact-unitary verification for `G_CAP -> 0` on ALL 3 Walk Scans (`Scan I`, `Scan B'`, `Scan I'`):
    /// 1. Proves **exact unitary equivalence** (`G_CAP=0` vs `G_CAP>0`): bit-for-bit identical 626-qubit output state
    ///    and `phase == 0` across all 64 real secp256k1 shots (`0` predicate change, `0` lambda delta!).
    /// 2. Verifies `64/64 PASS RAW + POST626 (PP_OPS_TAIL)`, `max_q <= 625`, `Hmr == 0`, `0` ancilla error,
    ///    and **strict bit-disjointness** (`0` touches to `WS_MBU_BIT_627 = 62550`, `0` touches to `b65532`,
    ///    all 19 repay bits cleared to `0`).
    /// 3. Measures exact `[M]` ops / CCX / Hmr delta (`G_CAP > 0` vs `G_CAP -> 0` + R2 + `PP_OPS_TAIL`).
    /// 4. Also verifies `Patch(0) -> Patch(15)` live ancilla (`q512/q532`) and register mapping!
    #[test]
    #[ignore]
    fn verify_gcap0_exact_unitary_626() {
        use std::sync::atomic::Ordering;
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, rys) = gen_64_secp256k1();
        let mut u1 = [U256::ZERO; 64];
        let mut w = [U256::ZERO; 64];
        let mut lam = [U256::ZERO; 64];
        let mut z_diff = [U256::ZERO; 64];
        let mut m_val = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64];
        let mut v3 = [U256::ZERO; 64];
        let mut sig3 = [false; 64];
        for s in 0..64 {
            u1[s] = mod_sub(xs[s], a_s[s], p);
            w[s] = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w[s], mod_inv(u1[s], p), p);
            z_diff[s] = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff[s], p);
            r3[s] = rr3;
            v3[s] = vv3;
            sig3[s] = ss3;
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();

        let post626_pp_tail = |rows: &[Row]| -> Vec<Row> {
            post_pass::set_pp_ops_clean(true);
            let mut out = Vec::new();
            let mut tail_sink = post_pass::TailSchnSwpSink::new_default(|sl: &[Row]| {
                out.extend_from_slice(sl);
            });
            // Chunk at 16M rows inside depth 0 (single-piece test):
            let mut cur = Vec::with_capacity(16_000_000);
            let mut depth = 0i32;
            for &r in rows {
                if r[0] == 15 { depth += 1; } else if r[0] == 16 { depth -= 1; }
                cur.push(r);
                if cur.len() >= 16_000_000 && depth == 0 {
                    let c = post_pass::run_chunk_width(std::mem::take(&mut cur), post_pass::RECIPE, 626);
                    tail_sink.push_slice(&c);
                }
            }
            if !cur.is_empty() {
                let c = post_pass::run_chunk_width(cur, post_pass::RECIPE, 626);
                tail_sink.push_slice(&c);
            }
            let _ = tail_sink.finish();
            post_pass::set_pp_ops_clean(false);
            out
        };

        let check_bit_hygiene = |tag: &str, rows: &[Row], expect_zero_hmr: bool| {
            let mut touch_62550 = 0usize;
            let mut touch_65532 = 0usize;
            let mut hmr = 0usize;
            let mut max_q = 0u16;
            let mut max_b = 0u16;
            for &r in rows {
                if r[0] == 12 { hmr += 1; }
                if let Some(q) = cuts::row_max_qubit(r) {
                    assert!(q < 626, "{tag}: q={q} >= 626");
                    if q > max_q { max_q = q; }
                }
                if let Some(b) = post_pass::row_max_bit(r) {
                    if b == 62_550 { touch_62550 += 1; }
                    if b == 65_532 { touch_65532 += 1; }
                    assert!(b <= 65_534, "{tag}: bit={b} > 65534");
                    if b > max_b { max_b = b; }
                }
                // Also check explicit bit fields for 62550 / 65532:
                match r[0] {
                    3 | 4 | 5 => {
                        for b in [r[1], r[2]] {
                            if b == 62_550 { touch_62550 += 1; }
                            if b == 65_532 { touch_65532 += 1; }
                        }
                    }
                    6 | 7 | 12 => {
                        if r[2] == 62_550 { touch_62550 += 1; }
                        if r[2] == 65_532 { touch_65532 += 1; }
                    }
                    8 | 9 => {
                        if r[3] == 62_550 { touch_62550 += 1; }
                        if r[3] == 65_532 { touch_65532 += 1; }
                    }
                    _ => {}
                }
            }
            assert_eq!(touch_65532, 0, "{tag}: touched reserved bit 65532!");
            if expect_zero_hmr {
                assert_eq!(hmr, 0, "{tag}: expected 0 Hmr under G_CAP->0, got {hmr}");
                assert_eq!(touch_62550, 0, "{tag}: G_CAP->0 touched WS_MBU_BIT 62550 ({touch_62550} times)!");
            }
            (max_q, max_b, hmr)
        };

        // Helper to compare G_CAP>0 vs G_CAP=0 (+R2) on identical initial Simulator state + check POST626 (PP_OPS_TAIL)!
        eprintln!("=== VERIFY G_CAP -> 0 EXACT UNITARY EQUIVALENCE & 0-LAM (Q = 626, 64 REAL SECP256K1 SHOTS) ===");

        // 1. Scan I_626
        {
            crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);
            let mut base_rows = Vec::new();
            cuts_walkscans_e19::emit_i_626_cfg(&mut |r| base_rows.push(r), 39, 58, 43, 33, 14, true);
            let (bo, bccx, bhmr, bmq) = row_stats(&base_rows);

            crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
            let mut g0_rows = Vec::new();
            cuts_walkscans_e19::emit_i_626(&mut |r| g0_rows.push(r));
            let (g0o, g0ccx, g0hmr, g0mq) = row_stats(&g0_rows);
            check_bit_hygiene("ScanI_626_G0_RAW", &g0_rows, true);

            let g0_post = post626_pp_tail(&g0_rows);
            let (po, pccx, phmr, pmq) = row_stats(&g0_post);
            let (_, pmaxb, _) = check_bit_hygiene("ScanI_626_G0_POST", &g0_post, true);

            let run_si = |rows: &[Row], seed: &[u8]| -> (Vec<u64>, u64, Vec<u64>) {
                let mut xof = xof_seeded(seed);
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&u1, &q0_256, &mut sim.qubits);
                pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let mut c977 = 0u64;
                for s in 0..64 {
                    if (u1[s].as_limbs()[0] & 0xffff) + 977 >= 65536 { c977 |= 1u64 << s; }
                }
                sim.qubits[532] = if resolve_scani_q532_clean_626() { 0 } else { c977 };
                let mut hmr_prep = Vec::new();
                for (j, &b) in cuts_walkscans_e19::I_REPAY_627.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if lam[s].bit(237 + j) { m |= 1u64 << s; } }
                    sim.qubits[513 + j] = m;
                    hmr_prep.push([12, 513 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &hmr_prep);
                sim_rows(&mut sim, &mut st, rows);
                let gu = unpack_u256_from_lanes(&q0_256, &sim.qubits);
                let gl = unpack_u256_from_lanes(&q256_512, &sim.qubits);
                for s in 0..64 {
                    assert_eq!(gu[s], u1[s], "ScanI u1 mismatch shot {s}");
                    assert_eq!(gl[s], lam[s], "ScanI lam mismatch shot {s}");
                }
                assert_eq!(sim.qubits[532], c977, "ScanI q532 changed");
                for q in (512..626).filter(|&q| q != 532) {
                    assert_eq!(sim.qubits[q], 0, "ScanI anc q{q} dirty");
                }
                assert_eq!(sim.phase, 0, "ScanI phase != 0 ({:#x})", sim.phase);
                for &b in &cuts_walkscans_e19::I_REPAY_627 {
                    assert_eq!(sim.bits[b as usize], 0, "ScanI repay bit {b} leaked");
                }
                assert_eq!(sim.bits[62_550], 0, "ScanI bit 62550 leaked");
                (sim.qubits, sim.phase, sim.bits)
            };
            let (qb, phb, _) = run_si(&base_rows, b"si-equiv");
            let (q0, ph0, _) = run_si(&g0_rows, b"si-equiv");
            let (qp, php, _) = run_si(&g0_post, b"si-equiv");
            assert_eq!(q0, qb, "ScanI G_CAP=0 != G_CAP>0 qubits!");
            assert_eq!(qp, qb, "ScanI POST != G_CAP>0 qubits!");
            assert_eq!(ph0, 0); assert_eq!(phb, 0); assert_eq!(php, 0);
            eprintln!("[M] ScanI_626  64/64 EXACT UNITARY MATCH (G0==G_BASE==POST, phase=0, 62550=0, b65532=0)");
            eprintln!("    BASE(G14) raw={bo:>11} ccx={bccx:>10} hmr={bhmr:>9} mq={bmq}");
            eprintln!("    G0+R2     raw={g0o:>11} ccx={g0ccx:>10} hmr={g0hmr:>9} mq={g0mq} | post_tail={po:>11} ccx={pccx:>10} hmr={phmr:>9} mq={pmq} maxb={pmaxb}");
            drop(base_rows); drop(g0_rows); drop(g0_post);
        }

        // 2. Scan B'_626 (y38/v64/B44/t33 + exact +-256 bias centering)
        {
            crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);
            let mut base_rows = Vec::new();
            cuts_walkscans_e19::emit_bp_626_sym128_cfg(&mut |r| base_rows.push(r), 38, 64, 44, 33, 22, true);
            let (bo, bccx, bhmr, bmq) = row_stats(&base_rows);

            crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
            let mut g0_rows = Vec::new();
            cuts_walkscans_e19::emit_bp_626_sym128(&mut |r| g0_rows.push(r));
            let (g0o, g0ccx, g0hmr, g0mq) = row_stats(&g0_rows);
            check_bit_hygiene("ScanBp_626_G0_RAW", &g0_rows, true);

            let g0_post = post626_pp_tail(&g0_rows);
            let (po, pccx, phmr, pmq) = row_stats(&g0_post);
            let (_, pmaxb, _) = check_bit_hygiene("ScanBp_626_G0_POST", &g0_post, true);

            let run_sbp = |rows: &[Row], seed: &[u8]| -> (Vec<u64>, u64) {
                let mut xof = xof_seeded(seed);
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&r3, &(0..128u16).collect::<Vec<_>>(), &mut sim.qubits);
                pack_u256_to_lanes(&v3, &V_LANES_E19_626, &mut sim.qubits);
                let mut s3m = 0u64;
                for s in 0..64 { if sig3[s] { s3m |= 1u64 << s; } }
                sim.qubits[SIG_LANE_626 as usize] = s3m;
                pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let mut hmr_prep = Vec::new();
                for (j, &b) in cuts_walkscans_e19::BP_REPAY_627.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if lam[s].bit(237 + j) { m |= 1u64 << s; } }
                    sim.qubits[128 + j] = m;
                    hmr_prep.push([12, 128 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &hmr_prep);
                sim_rows(&mut sim, &mut st, rows);
                let mut lam_lanes: Vec<u16> = (256..493u16).collect();
                lam_lanes.extend_from_slice(&cuts_walkscans_e19::BP_OUT_LANES_626);
                let gl = unpack_u256_from_lanes(&lam_lanes, &sim.qubits);
                let gr = unpack_u256_from_lanes(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
                let gv = unpack_u256_from_lanes(&V_LANES_E19_626, &sim.qubits);
                for s in 0..64 {
                    assert_eq!(gl[s], lam[s], "ScanBp lam mismatch shot {s}");
                    assert_eq!(gr[s], r3[s], "ScanBp r3 mismatch shot {s}");
                    assert_eq!(gv[s], v3[s], "ScanBp v3 mismatch shot {s}");
                }
                assert_eq!(sim.qubits[SIG_LANE_626 as usize], s3m, "ScanBp sig3 changed");
                for q in (128..237).chain(H4_LANES_626.iter().map(|&x| x as usize)) {
                    assert_eq!(sim.qubits[q], 0, "ScanBp anc q{q} dirty");
                }
                assert_eq!(sim.phase, 0, "ScanBp phase != 0 ({:#x})", sim.phase);
                for &b in &cuts_walkscans_e19::BP_REPAY_627 {
                    assert_eq!(sim.bits[b as usize], 0, "ScanBp repay bit {b} leaked");
                }
                assert_eq!(sim.bits[62_550], 0, "ScanBp bit 62550 leaked");
                (sim.qubits, sim.phase)
            };
            let (qb, phb) = run_sbp(&base_rows, b"sbp-equiv");
            let (q0, ph0) = run_sbp(&g0_rows, b"sbp-equiv");
            let (qp, php) = run_sbp(&g0_post, b"sbp-equiv");
            assert_eq!(q0, qb, "ScanBp G_CAP=0 != G_CAP>0 qubits!");
            assert_eq!(qp, qb, "ScanBp POST != G_CAP>0 qubits!");
            assert_eq!(ph0, 0); assert_eq!(phb, 0); assert_eq!(php, 0);
            eprintln!("[M] ScanBp_626 64/64 EXACT UNITARY MATCH (G0==G_BASE==POST, phase=0, 62550=0, b65532=0)");
            eprintln!("    BASE(G22) raw={bo:>11} ccx={bccx:>10} hmr={bhmr:>9} mq={bmq}");
            eprintln!("    G0+R2     raw={g0o:>11} ccx={g0ccx:>10} hmr={g0hmr:>9} mq={g0mq} | post_tail={po:>11} ccx={pccx:>10} hmr={phmr:>9} mq={pmq} maxb={pmaxb}");
            drop(base_rows); drop(g0_rows); drop(g0_post);
        }

        // 3. Scan I'_626
        {
            crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
            let mut base_rows = Vec::new();
            cuts_walkscans_e19::emit_ip_626_cfg(&mut |r| base_rows.push(r), 40, 40, 33, 16, 8192);
            let (bo, bccx, bhmr, bmq) = row_stats(&base_rows);

            crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
            let mut g0_rows = Vec::new();
            cuts_walkscans_e19::emit_ip_626(&mut |r| g0_rows.push(r));
            let (g0o, g0ccx, g0hmr, g0mq) = row_stats(&g0_rows);
            check_bit_hygiene("ScanIp_626_G0_RAW", &g0_rows, true);

            let g0_post = post626_pp_tail(&g0_rows);
            let (po, pccx, phmr, pmq) = row_stats(&g0_post);
            let (_, pmaxb, _) = check_bit_hygiene("ScanIp_626_G0_POST", &g0_post, true);

            let run_sip = |rows: &[Row], seed: &[u8]| -> (Vec<u64>, u64) {
                let mut xof = xof_seeded(seed);
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&z_diff, &q0_256, &mut sim.qubits);
                pack_u256_to_lanes(&m_val, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let m512 = 0xa5a5_5a5a_f00f_0ff0u64; // arbitrary passenger state on q512
                let m532 = 0x1234_5678_9abc_def0u64; // arbitrary passenger state on q532
                sim.qubits[512] = m512;
                sim.qubits[532] = m532;
                let mut hmr_prep = Vec::new();
                for (j, &b) in cuts_walkscans_e19::IP_REPAY_627.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if m_val[s].bit(237 + j) { m |= 1u64 << s; } }
                    sim.qubits[513 + j] = m;
                    hmr_prep.push([12, 513 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &hmr_prep);
                sim_rows(&mut sim, &mut st, rows);
                let gz = unpack_u256_from_lanes(&q0_256, &sim.qubits);
                let gm = unpack_u256_from_lanes(&q256_512, &sim.qubits);
                for s in 0..64 {
                    assert_eq!(gz[s], z_diff[s], "ScanIp z_diff mismatch shot {s}");
                    assert_eq!(gm[s], m_val[s], "ScanIp m_val mismatch shot {s}");
                }
                assert_eq!(sim.qubits[512], m512, "ScanIp q512 changed");
                assert_eq!(sim.qubits[532], m532, "ScanIp q532 changed");
                for q in (513..626).filter(|&q| q != 532) {
                    assert_eq!(sim.qubits[q], 0, "ScanIp anc q{q} dirty");
                }
                assert_eq!(sim.phase, 0, "ScanIp phase != 0 ({:#x})", sim.phase);
                for &b in &cuts_walkscans_e19::IP_REPAY_627 {
                    assert_eq!(sim.bits[b as usize], 0, "ScanIp repay bit {b} leaked");
                }
                assert_eq!(sim.bits[62_550], 0, "ScanIp bit 62550 leaked");
                (sim.qubits, sim.phase)
            };
            let (qb, phb) = run_sip(&base_rows, b"sip-equiv");
            let (q0, ph0) = run_sip(&g0_rows, b"sip-equiv");
            let (qp, php) = run_sip(&g0_post, b"sip-equiv");
            assert_eq!(q0, qb, "ScanIp G_CAP=0 != G_CAP>0 qubits!");
            assert_eq!(qp, qb, "ScanIp POST != G_CAP>0 qubits!");
            assert_eq!(ph0, 0); assert_eq!(phb, 0); assert_eq!(php, 0);
            eprintln!("[M] ScanIp_626 64/64 EXACT UNITARY MATCH (G0==G_BASE==POST, phase=0, 62550=0, b65532=0, q512/q532 PASSENGER OK)");
            eprintln!("    BASE(G16) raw={bo:>11} ccx={bccx:>10} hmr={bhmr:>9} mq={bmq}");
            eprintln!("    G0+R2     raw={g0o:>11} ccx={g0ccx:>10} hmr={g0hmr:>9} mq={g0mq} | post_tail={po:>11} ccx={pccx:>10} hmr={phmr:>9} mq={pmq} maxb={pmaxb}");
            drop(base_rows); drop(g0_rows); drop(g0_post);
        }

        // 4. Inspect Patch(0) exit qubits + verify exact Patch(15) seam!
        {
            let (mut p0, mut p15) = decode_patch0_and_patch15_626();
            transform_patch0_628(&mut p0);
            prepare_patch15_626(&mut p15);

            let mut xof0 = xof_seeded(b"p0-p15-check");
            let mut sim0 = Simulator::new(626, 65536, &mut xof0);
            // Parse actual register mappings from Patch(0):
            let mut rq0 = Vec::new();
            let mut rq1 = Vec::new();
            let mut rc0 = Vec::new();
            let mut rc1 = Vec::new();
            for &r in p0.iter().take(2000) {
                if r[0] == 2 {
                    if r[1] == 0 { rq0.push(r[2]); } else if r[1] == 1 { rq1.push(r[2]); }
                } else if r[0] == 18 {
                    if r[1] == 2 { rc0.push(r[2]); } else if r[1] == 3 { rc1.push(r[2]); }
                }
            }
            eprintln!("  Patch(0) reg lens: rq0={} rq1={} rc0={} rc1={} | first4 rq0={:?} rq1={:?} rc0={:?} rc1={:?}",
                rq0.len(), rq1.len(), rc0.len(), rc1.len(), &rq0[..4], &rq1[..4], &rc0[..4], &rc1[..4]);
            pack_u256_to_lanes(&xs, &rq0, &mut sim0.qubits);
            pack_u256_to_lanes(&ys, &rq1, &mut sim0.qubits);
            pack_u256_to_lanes(&a_s, &rc0, &mut sim0.bits);
            pack_u256_to_lanes(&ds, &rc1, &mut sim0.bits);
            let mut st0 = SimExecState::new();
            sim_rows(&mut sim0, &mut st0, &p0);
            let nz_p0: Vec<(usize, u64)> = (512..626).filter(|&q| sim0.qubits[q] != 0).map(|q| (q, sim0.qubits[q])).collect();
            eprintln!("  Patch(0) exit: b768={:#x} nz_512={:?}", sim0.bits[768], nz_p0);

            // Feed exact (z_diff, m_val) with completely clean q512..626 = |0> into Patch(15)[1053..]!
            let mut xof15 = xof_seeded(b"p15-check");
            let mut sim15 = Simulator::new(626, 65536, &mut xof15);
            sim15.bits.copy_from_slice(&sim0.bits);
            pack_u256_to_lanes(&z_diff, &q0_256, &mut sim15.qubits);
            pack_u256_to_lanes(&m_val, &q256_512, &mut sim15.qubits);
            let mut st15 = SimExecState::new();
            sim_rows(&mut sim15, &mut st15, &[[15, 768, NONE, NONE]]);
            sim_rows(&mut sim15, &mut st15, &p15);
            let gx = unpack_u256_from_lanes(&rq0, &sim15.qubits);
            let gy = unpack_u256_from_lanes(&rq1, &sim15.qubits);
            let xok = (0..64).filter(|&s| gx[s] == rxs[s]).count();
            let yok = (0..64).filter(|&s| gy[s] == rys[s]).count();
            let nz15: Vec<usize> = (512..626).filter(|&q| sim15.qubits[q] != 0).collect();
            let nzb15 = (512..=9985).filter(|&b| sim15.bits[b] != 0).count();
            eprintln!("[M] Patch(15)[1053..] on Patch(0) regs (clean q512..626=0): rx_ok={xok}/64 ry_ok={yok}/64 phase={:#x} nz_anc={:?} nz_b512_9985={}",
                sim15.phase, nz15, nzb15);
            assert_eq!(xok, 64, "Patch(15)[1053..] rx_ok != 64!");
            assert_eq!(yok, 64, "Patch(15)[1053..] ry_ok != 64!");
            assert!(nz15.is_empty(), "Patch(15)[1053..] dirty ancillas: {:?}", nz15);
            assert_eq!(sim15.phase, 0, "Patch(15)[1053..] phase leak: {:#x}", sim15.phase);
            assert_eq!(nzb15, 0, "Patch(15)[1053..] dirty classical bits in 512..=9985: {nzb15}");
        }

        crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);
        eprintln!("VERIFY_GCAP0_EXACT_UNITARY_626_DONE");
    }

    #[allow(dead_code)]
    fn run_whole_circuit_626_3sim<S: BigScanF18E5Slots>(slots: &mut S, flip_q512: bool) {
        use quantum_ecc::eval_stream::generate_test_points;
        use crate::circuit::{BitId, OperationType, QubitId};
        use std::time::Instant;

        let t0 = Instant::now();
        let threads = std::env::var("POST_THREADS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(4);

        let mut xof_pts = xof_seeded(b"q626-whole-circuit-3sim-live-v1");
        let pts = generate_test_points(&mut xof_pts, 64, 4);
        assert!(pts.targets.len() >= 64);

        let mut xof_a = xof_seeded(b"q626-3sim-a");
        let mut sim_a = Simulator::new(TARGET_WIDTH_626, 65_535, &mut xof_a);
        let mut exec_a = SimExecState::new();

        let mut xof_b = xof_seeded(b"q626-3sim-b");
        let mut sim_b = Simulator::new(TARGET_WIDTH_626, 65_535, &mut xof_b);
        let mut exec_b = SimExecState::new();

        let mut xof_c = xof_seeded(b"q626-3sim-c");
        let mut sim_c = Simulator::new(TARGET_WIDTH_626, 65_535, &mut xof_c);
        let mut exec_c = SimExecState::new();

        let mut reg_q: [Vec<QubitId>; 2] = [Vec::new(), Vec::new()];
        let mut reg_c: [Vec<BitId>; 2] = [Vec::new(), Vec::new()];
        let mut initialized = false;
        let mut b768_injected = false;
        let mut sim_cond_depth = 0usize;
        let mut sim_rows_seen = 0usize;
        let mut snap_b_after_p0_q = vec![0u64; TARGET_WIDTH_626];
        let mut snap_b_after_p0_ph = 0u64;
        let mut snap_c_after_p0_q = vec![0u64; TARGET_WIDTH_626];
        let mut snap_c_after_p0_ph = 0u64;
        let mut b65532_touched = 0usize;

        let cfg = StreamPostConfig {
            max_width: TARGET_WIDTH_626,
            cut_lo: 10_000_000,
            cut_hi: 12_000_000,
            threads,
            run_pre_peephole: true,
            tight_chunk_width: true,
            log: std::env::var_os("POST_LOG").is_some(),
            ..StreamPostConfig::default()
        };

        let (report, alg_stats, row_a_stats, tail_stats, fold_stats) = {
            let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
        let mut flush_op_buf = |buf: &mut Vec<crate::circuit::Op>| {
            if buf.is_empty() { return; }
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
                        if pts.targets[s].0.bit(b) { sim_a.qubits[reg_q[0][b].0 as usize] |= mask; sim_b.qubits[reg_q[0][b].0 as usize] |= mask; sim_c.qubits[reg_q[0][b].0 as usize] |= mask; }
                        if pts.targets[s].1.bit(b) { sim_a.qubits[reg_q[1][b].0 as usize] |= mask; sim_b.qubits[reg_q[1][b].0 as usize] |= mask; sim_c.qubits[reg_q[1][b].0 as usize] |= mask; }
                        if pts.offsets[s].0.bit(b) { sim_a.bits[reg_c[0][b].0 as usize] |= mask; sim_b.bits[reg_c[0][b].0 as usize] |= mask; sim_c.bits[reg_c[0][b].0 as usize] |= mask; }
                        if pts.offsets[s].1.bit(b) { sim_a.bits[reg_c[1][b].0 as usize] |= mask; sim_b.bits[reg_c[1][b].0 as usize] |= mask; sim_c.bits[reg_c[1][b].0 as usize] |= mask; }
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
                    sim_a.apply_chunk(&mut exec_a, buf[..pos_push].iter());
                    sim_b.apply_chunk(&mut exec_b, buf[..pos_push].iter());
                    sim_c.apply_chunk(&mut exec_c, buf[..pos_push].iter());
                    assert_eq!(sim_a.bits[768], u64::MAX, "distinct EC inputs should set b768=all-1s");
                    snap_b_after_p0_q.copy_from_slice(&sim_b.qubits); snap_b_after_p0_ph = sim_b.phase;
                    snap_c_after_p0_q.copy_from_slice(&sim_c.qubits); snap_c_after_p0_ph = sim_c.phase;
                    sim_b.bits[768] = 0u64;
                    sim_c.bits[768] = 0xaaaa_aaaa_aaaa_aaaa_u64;
                    sim_a.apply_chunk(&mut exec_a, buf[pos_push..].iter());
                    sim_b.apply_chunk(&mut exec_b, buf[pos_push..].iter());
                    sim_c.apply_chunk(&mut exec_c, buf[pos_push..].iter());
                    b768_injected = true;
                } else {
                    sim_a.apply_chunk(&mut exec_a, buf.iter());
                    sim_b.apply_chunk(&mut exec_b, buf.iter());
                    sim_c.apply_chunk(&mut exec_c, buf.iter());
                }
            } else {
                sim_a.apply_chunk(&mut exec_a, buf.iter());
                sim_b.apply_chunk(&mut exec_b, buf.iter());
                sim_c.apply_chunk(&mut exec_c, buf.iter());
            }
            buf.clear();
        };
        crate::point_add::row_a_post::ROW_A_MBU_CAP.store(resolve_row_a_mbu_cap_626(), std::sync::atomic::Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(resolve_row_a_clears_first_626(), std::sync::atomic::Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(resolve_row_a_loan_cap_626(), std::sync::atomic::Ordering::Relaxed);
        crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!resolve_pp_join_merge_626(), std::sync::atomic::Ordering::Relaxed);
        let whole_cln_cap = resolve_whole_cln_cap_626();
        let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new(|op: &crate::circuit::Op| {
            op_buf.push(*op);
            if op_buf.len() >= 65_536 {
                flush_op_buf(&mut op_buf);
            }
        });
        let (report, alg_stats, row_a_stats, tail_stats, _wc_stats) = {
            let mut wc = post_pass::WholeCleanupSink::new(
                TARGET_WIDTH_626,
                post_pass::WHOLE_CLEANUP_SCRATCH,
                whole_cln_cap,
                |chunk: &[Row]| fold.push_rows(chunk),
            );
            let (report, alg_stats, row_a_stats, tail_stats) = {
                let mut tail_sink = TailSchnSwpSink::new_default(|chunk: &[Row]| {
                    wc.push_slice(chunk);
                });
                let (report, alg_stats, row_a_stats) = {
                    let mut chain = crate::point_add::row_a_post::RowAChainSink::new(
                        TARGET_WIDTH_626,
                        |rows: &[Row]| tail_sink.push_slice(rows),
                    );
                    let (report, alg_stats) = {
                        let mut alg = AlgebraSink::new(TARGET_WIDTH_626, |rows: &[Row]| {
                            chain.push_slice(rows);
                        });
                        let report = stream_circuit_626(slots, cfg, flip_q512, |chunk: &[Row]| {
                            for &r in chunk {
                                if r.contains(&65532) {
                                    b65532_touched += 1;
                                }
                            }
                            alg.push_slice(chunk);
                        });
                        let (alg_stats, _, _) = alg.finish();
                        (report, alg_stats)
                    };
                    let row_a_stats = chain.finish();
                    (report, alg_stats, row_a_stats)
                };
                let tail_stats = tail_sink.finish();
                (report, alg_stats, row_a_stats, tail_stats)
            };
            let wc_stats = wc.finish();
            (report, alg_stats, row_a_stats, tail_stats, wc_stats)
        };
        let fold_stats = fold.finish();
        flush_op_buf(&mut op_buf);
        crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, std::sync::atomic::Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, std::sync::atomic::Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, std::sync::atomic::Ordering::Relaxed);
        (report, alg_stats, row_a_stats, tail_stats, fold_stats)
        };
        assert!(b768_injected, "never observed Patch(0) open PushCondition(b768)!");

        let tail = post_pass::tail_rows();
        sim_rows(&mut sim_a, &mut exec_a, &tail);
        sim_rows(&mut sim_b, &mut exec_b, &tail);
        sim_rows(&mut sim_c, &mut exec_c, &tail);

        let mut is_out_q = [false; TARGET_WIDTH_626];
        for b in 0..256 {
            is_out_q[reg_q[0][b].0 as usize] = true;
            is_out_q[reg_q[1][b].0 as usize] = true;
        }
        let check_ec = |sim: &Simulator<'_, _>| -> u64 {
            let mut pm = 0u64;
            for s in 0..64 {
                let mut gx = U256::ZERO;
                let mut gy = U256::ZERO;
                for b in 0..256 {
                    if (sim.qubits[reg_q[0][b].0 as usize] >> s) & 1 != 0 {
                        gx.set_bit(b, true);
                    }
                    if (sim.qubits[reg_q[1][b].0 as usize] >> s) & 1 != 0 {
                        gy.set_bit(b, true);
                    }
                }
                if gx == pts.expected[s].0 && gy == pts.expected[s].1 {
                    pm |= 1u64 << s;
                }
            }
            pm
        };

        let pm_a = check_ec(&sim_a);
        let ph_err_a = (sim_a.phase & pm_a).count_ones();
        let anc_err_a: usize = (0..TARGET_WIDTH_626)
            .filter(|&q| !is_out_q[q] && (sim_a.qubits[q] & pm_a) != 0)
            .count();
        let dirty_a_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_a.bits[b]);
        let dirty_a_62550: u64 = sim_a.bits[62_550];
        let dirty_a_walk: u64 = (62_552..=63_188).fold(0u64, |a, b| a | sim_a.bits[b]);
        let dirty_a_63999: u64 = sim_a.bits[63_999] | sim_a.bits[63_997];
        let dirty_a_65532: u64 = sim_a.bits[65_532];

        let mut leak_b_q = 0u64;
        for q in 0..TARGET_WIDTH_626 {
            leak_b_q |= sim_b.qubits[q] ^ snap_b_after_p0_q[q];
        }
        let leak_b_ph = sim_b.phase ^ snap_b_after_p0_ph;
        let dirty_b_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_b.bits[b]);
        let dirty_b_62550: u64 = sim_b.bits[62_550];
        let dirty_b_walk: u64 = (62_552..=63_188).fold(0u64, |a, b| a | sim_b.bits[b]);
        let dirty_b_63999: u64 = sim_b.bits[63_999] | sim_b.bits[63_997];
        let dirty_b_65532: u64 = sim_b.bits[65_532];

        let en_c: u64 = 0xaaaa_aaaa_aaaa_aaaa;
        let dis_c: u64 = !en_c;
        let pm_c = check_ec(&sim_c) & en_c;
        let ph_err_c = (sim_c.phase & pm_c).count_ones();
        let anc_err_c: usize = (0..TARGET_WIDTH_626)
            .filter(|&q| !is_out_q[q] && (sim_c.qubits[q] & pm_c) != 0)
            .count();
        let mut leak_c_dis_q = 0u64;
        for q in 0..TARGET_WIDTH_626 {
            leak_c_dis_q |= (sim_c.qubits[q] ^ snap_c_after_p0_q[q]) & dis_c;
        }
        let leak_c_dis_ph = (sim_c.phase ^ snap_c_after_p0_ph) & dis_c;
        let dirty_c_b512: u64 = (512..=9_985).fold(0u64, |a, b| a | sim_c.bits[b]);
        let dirty_c_62550: u64 = sim_c.bits[62_550];
        let dirty_c_walk: u64 = (62_552..=63_188).fold(0u64, |a, b| a | sim_c.bits[b]);
        let dirty_c_63999: u64 = sim_c.bits[63_999] | sim_c.bits[63_997];
        let dirty_c_65532: u64 = sim_c.bits[65_532];

        let final_total = fold_stats.out_ops + tail.len() as u64;
        eprintln!("\n=== [M] Q=626 WHOLE-CIRCUIT 3-SIM LIVE VERIFICATION ({:.1}s) ===", t0.elapsed().as_secs_f64());
        for p in &report.pieces {
            eprintln!("  seg {:<26} raw_ops={:11} width_cap={}", p.name, p.raw_ops, p.width_cap);
        }
        eprintln!(
            "  PIPELINE: raw={} -> post={} -> alg={} -> rowA={} -> tail={} -> FINAL={} (+{} tail) | T={} (ccx={} ccz={}) | hmr={} | Q={} (max_q={}) | max_bit={} | depth={} | b65532_up={}",
            report.post.raw_ops,
            report.post.post_ops,
            alg_stats.out_rows,
            row_a_stats.out_rows,
            tail_stats.out_rows,
            final_total,
            tail.len(),
            fold_stats.out_ccx + fold_stats.out_ccz,
            fold_stats.out_ccx,
            fold_stats.out_ccz,
            fold_stats.out_hmr,
            fold_stats.max_q + 1,
            fold_stats.max_q,
            fold_stats.max_bit,
            fold_stats.depth,
            b65532_touched
        );
        let tail_stats = fold_stats;
        let dirty_a_65500: u64 = sim_a.bits[65_500] | sim_a.bits[65_501];
        let dirty_b_65500: u64 = sim_b.bits[65_500] | sim_b.bits[65_501];
        let dirty_c_65500: u64 = sim_c.bits[65_500] | sim_c.bits[65_501];
        assert_eq!(dirty_a_65500, 0, "Sim A dirty b65500/65501!");
        assert_eq!(dirty_b_65500, 0, "Sim B dirty b65500/65501!");
        assert_eq!(dirty_c_65500, 0, "Sim C dirty b65500/65501!");
        eprintln!(
            "  SIM A (b768=all-1s): PASS={}/64 ph_err={} anc_err={} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63188={:#x} cl_63999={:#x} cl_65532={:#x}",
            pm_a.count_ones(), ph_err_a, anc_err_a, dirty_a_b512, dirty_a_62550, dirty_a_walk, dirty_a_63999, dirty_a_65532
        );
        eprintln!(
            "  SIM B (b768=0x0000): q_leak={:#x} ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63188={:#x} cl_63999={:#x} cl_65532={:#x}",
            leak_b_q, leak_b_ph, dirty_b_b512, dirty_b_62550, dirty_b_walk, dirty_b_63999, dirty_b_65532
        );
        eprintln!(
            "  SIM C (b768=0xaaaa): PASS={}/32 ph_err={} anc_err={} | dis_q_leak={:#x} dis_ph_leak={:#x} | cl_512_9985={:#x} cl_62550={:#x} cl_62552_63188={:#x} cl_63999={:#x} cl_65532={:#x}",
            pm_c.count_ones(), ph_err_c, anc_err_c, leak_c_dis_q, leak_c_dis_ph, dirty_c_b512, dirty_c_62550, dirty_c_walk, dirty_c_63999, dirty_c_65532
        );

        assert_eq!(tail_stats.max_q, 625, "max_q must be exact 625 (626Q)!");
        assert!(tail_stats.max_bit <= 65534, "max_bit > 65534!");
        assert_eq!(tail_stats.depth, 0, "final depth != 0!");
        assert_eq!(b65532_touched, 0, "reserved bit 65532 touched upstream of RowAChainSink!");
        assert!(pm_a.count_ones() >= 62, "Sim A PASS too low: {}/64", pm_a.count_ones());
        assert_eq!(ph_err_a, 0, "Sim A phase error!");
        assert_eq!(anc_err_a, 0, "Sim A ancilla error!");
        assert_eq!(dirty_a_b512, 0, "Sim A dirty b512..=9985!");
        assert_eq!(dirty_a_62550, 0, "Sim A dirty b62550!");
        assert_eq!(dirty_a_walk, 0, "Sim A dirty b62552..=63188!");
        assert_eq!(dirty_a_63999, 0, "Sim A dirty b63999!");
        assert_eq!(dirty_a_65532, 0, "Sim A dirty b65532!");
        assert_eq!(leak_b_q, 0, "Sim B qubit leak!");
        assert_eq!(leak_b_ph, 0, "Sim B phase leak!");
        assert_eq!(dirty_b_b512, 0, "Sim B dirty b512..=9985!");
        assert_eq!(dirty_b_62550, 0, "Sim B dirty b62550!");
        assert_eq!(dirty_b_walk, 0, "Sim B dirty b62552..=63188!");
        assert_eq!(dirty_b_63999, 0, "Sim B dirty b63999!");
        assert_eq!(dirty_b_65532, 0, "Sim B dirty b65532!");
        assert!(pm_c.count_ones() >= 30, "Sim C enabled PASS too low: {}/32", pm_c.count_ones());
        assert_eq!(ph_err_c, 0, "Sim C phase error!");
        assert_eq!(anc_err_c, 0, "Sim C ancilla error!");
        assert_eq!(leak_c_dis_q, 0, "Sim C disabled qubit leak!");
        assert_eq!(leak_c_dis_ph, 0, "Sim C disabled phase leak!");
        assert_eq!(dirty_c_b512, 0, "Sim C dirty b512..=9985!");
        assert_eq!(dirty_c_62550, 0, "Sim C dirty b62550!");
        assert_eq!(dirty_c_walk, 0, "Sim C dirty b62552..=63188!");
        assert_eq!(dirty_c_63999, 0, "Sim C dirty b63999!");
        assert_eq!(dirty_c_65532, 0, "Sim C dirty b65532!");
        assert!(final_total <= HARD_OP_CAP_626, "final_total={} > 3.990B!", final_total);
        eprintln!("WHOLE_CIRCUIT_626_3SIM_PASS");
    }

    #[test]
    #[ignore]
    fn verify_whole_circuit_626_3sim() {
        let mut slots = Prod626Slots;
        run_whole_circuit_626_3sim(&mut slots, true);
    }

    /// Constructive all-16-bit-chunk boundary + all-6-witness + disabled-branch + 2-mutant hard-asserted
    /// regression test for BOTH `Q = 626` carry-seam fixes:
    /// 1. `Patch(15)[1053..]` clean-entry (`ALL q512..626 = |0>`, deleting `seg27` and legacy `p15[0..1053]`),
    /// 2. `Patch(0) -> W1_626` exact 15-wire carry uncompute `uncompute_patch0_carries_977` (`q532..=q546`).
    #[test]
    #[ignore]
    fn verify_patch0_and_patch15_all_boundaries_626() {
        use alloy_primitives::U256;
        use quantum_ecc::eval_stream::secp256k1;
        use sha3::{digest::{ExtendableOutput, Update, XofReader}, Shake256};

        let (mut p0, p15_raw) = decode_patch0_and_patch15_626();
        transform_patch0_628(&mut p0);
        let mut p15_clean = p15_raw.clone();
        prepare_patch15_626(&mut p15_clean);
        let mut p15_legacy = p15_raw;
        prepare_patch15_628(&mut p15_legacy);

        // Emit exact 15-wire Patch(0) carry uncomputer + old buggy 1-wire mutant.
        let mut uncomp15_rows = Vec::new();
        {
            let mut sink = |r: Row| uncomp15_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_626);
            let w256: Vec<u16> = (256..512).collect();
            let carries15: Vec<u16> = (532..547).collect();
            let tmp15: Vec<u16> = (516..531).collect();
            walkpair_k5::uncompute_patch0_carries_977(&mut e, &w256, &carries15, &tmp15);
        }
        let (u15_ops, u15_ccx, u15_hmr, u15_mq) = row_stats(&uncomp15_rows);
        eprintln!("[M] uncompute_patch0_carries_977: ops={u15_ops} ccx={u15_ccx} hmr={u15_hmr} max_q={u15_mq}");
        assert_eq!(u15_hmr, 0, "uncompute_patch0_carries_977 must have 0 Hmr!");
        assert!(u15_mq < 626, "uncompute_patch0_carries_977 max_q={} >= 626!", u15_mq);

        let mut mut_p0_old1_rows = Vec::new();
        {
            let mut sink = |r: Row| mut_p0_old1_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_626);
            let w16: Vec<u16> = (256..272).collect();
            let anc16: Vec<u16> = (512..528).collect();
            let dp16: Vec<u16> = (533..565).collect();
            walkpair_k5::toggle_carry16_977(&mut e, &w16, 532, &anc16, &dp16);
        }

        let mut mut_seg27_old_rows = Vec::new();
        mut_seg27_old_rows.push([6, 512, NONE, NONE]);
        {
            let mut sink = |r: Row| mut_seg27_old_rows.push(r);
            let mut e = walkpair_k5::Emit::streaming(&mut sink, TARGET_WIDTH_626);
            let z16: [u16; 16] = std::array::from_fn(|i| i as u16);
            let anc16: [u16; 16] = std::array::from_fn(|i| 513 + i as u16);
            let dp16: [u16; 32] = std::array::from_fn(|i| 533 + i as u16);
            walkpair_k5::toggle_carry16_977(&mut e, &z16, 532, &anc16, &dp16);
        }

        // Parse register maps from Patch(0).
        let mut rq0 = Vec::new();
        let mut rq1 = Vec::new();
        let mut rc0 = Vec::new();
        let mut rc1 = Vec::new();
        for &r in p0.iter().take(2000) {
            if r[0] == 2 {
                if r[1] == 0 { rq0.push(r[2]); } else if r[1] == 1 { rq1.push(r[2]); }
            } else if r[0] == 18 {
                if r[1] == 2 { rc0.push(r[2]); } else if r[1] == 3 { rc1.push(r[2]); }
            }
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let curve = secp256k1();
        let p_secp = curve.modulus;

        // ------------------------------------------------------------------
        // A. Exact 6 Panel D anc_only witnesses (W1..W6)
        // ------------------------------------------------------------------
        let w_specs = [
            (82787565164191u64, 318usize),
            (82787565164272, 2514),
            (82787565164194, 5824),
            (82787565164165, 6528),
            (82787565164222, 7014),
            (82787565164210, 8561),
        ];
        let mut witnesses: Vec<(String, U256, U256, U256, U256, U256, U256)> = Vec::new();
        for (i, &(sd, sh)) in w_specs.iter().enumerate() {
            let mut h = Shake256::default();
            h.update(b"quantum_ecc-fiat-shamir-v2");
            h.update(b"fe-seed:");
            h.update(format!("s{}", sd).as_bytes());
            let mut xof = h.finalize_xof();
            let mut r0 = [0u8; 32];
            let mut r1 = [0u8; 32];
            for _ in 0..=sh {
                xof.read(&mut r0);
                xof.read(&mut r1);
            }
            let t = curve.mul(curve.gx, curve.gy, U256::from_le_bytes(r0));
            let o = curve.mul(curve.gx, curve.gy, U256::from_le_bytes(r1));
            let e = curve.add(t.0, t.1, o.0, o.1);
            witnesses.push((format!("W{}", i + 1), t.0, t.1, o.0, o.1, e.0, e.1));
        }

        // ------------------------------------------------------------------
        // B. Constructive Patch(15)[1053..] corner suite:
        //    - All 6 Panel D witnesses (W1..W6)
        //    - EVERY 16-bit chunk k = 0..15 ON / BELOW / ABOVE + full cascades from chunk 0 & chunk 2,
        //      with BOTH rx < ox (wrap=1) AND rx >= ox (wrap=0)
        //    - Varying ox (0, 1, mid, all-FF) + extreme z = 1, p-1, p-2, p-ox-1, p-ox, p-ox+1
        // ------------------------------------------------------------------
        let base_oy = witnesses[0].4;
        let base_ry = witnesses[0].6;
        let ox_mid = U256::from_limbs([
            0x7c94_d597_e6a4_e553,
            0x1111_2222_3333_4444,
            0x5555_6666_7777_8888,
            0x8000_0000_0000_0000,
        ]);
        let mut p15_cases: Vec<(String, U256, U256, U256, U256)> = Vec::new();
        for (nm, _, _, ox, oy, rx, ry) in &witnesses {
            p15_cases.push((nm.clone(), *rx, *ry, *ox, *oy));
        }
        for k in 0..16usize {
            for &wrap in &[0u64, 1u64] {
                let hi = if wrap == 0 { 0x1000_0000_0000_0000u64 } else { 0xc000_0000_0000_0000u64 };
                // Chunk 0 boundary (0xFC2E / 0xFC2F / 0xFC30 / 0x0000 / 0xFFFF) + cascade through chunk k
                for &(tag, lo0) in &[("fc2e", 0xfc2eu64), ("fc2f", 0xfc2f), ("fc30", 0xfc30), ("0000", 0x0000), ("ffff", 0xffff)] {
                    let mut l = [0x1234_5678_9abc_0000u64 | lo0, 0x2222_3333_4444_5555, 0x6666_7777_8888_9999, hi];
                    for j in 1..=k.min(14) {
                        l[j / 4] |= 0xffffu64 << ((j % 4) * 16);
                    }
                    let z = U256::from_limbs(l);
                    if z >= p_secp || z.is_zero() { continue; }
                    let sum = z.overflowing_add(ox_mid);
                    let rx = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                    p15_cases.push((format!("p15_c0_{}_k{}_w{}", tag, k, wrap), rx, base_ry, ox_mid, base_oy));
                }
                // Isolated chunk k ON/BELOW/ABOVE (0xFFFE / 0xFFFF / 0x0000) + cascade from chunk 2 through k
                if k >= 1 && k <= 14 {
                    for &(tag, ck) in &[("fffe", 0xfffeu64), ("ffff", 0xffff), ("0000", 0x0000)] {
                        let mut l = [0x1234_5678_9abc_1234u64, 0x2222_3333_4444_5555, 0x6666_7777_8888_9999, hi];
                        l[k / 4] = (l[k / 4] & !(0xffffu64 << ((k % 4) * 16))) | (ck << ((k % 4) * 16));
                        let z = U256::from_limbs(l);
                        if z >= p_secp || z.is_zero() { continue; }
                        let sum = z.overflowing_add(ox_mid);
                        let rx = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                        p15_cases.push((format!("p15_iso_{}_k{}_w{}", tag, k, wrap), rx, base_ry, ox_mid, base_oy));
                    }
                }
                if k >= 2 {
                    for &(tag, c2) in &[("fffe", 0xfffeu64), ("ffff", 0xffff), ("0000", 0x0000)] {
                        let mut l = [0x1234_0000_9abc_1234u64 | (c2 << 32), 0x2222_3333_4444_5555, 0x6666_7777_8888_9999, hi];
                        for j in 3..=k.min(14) {
                            l[j / 4] |= 0xffffu64 << ((j % 4) * 16);
                        }
                        let z = U256::from_limbs(l);
                        if z >= p_secp || z.is_zero() { continue; }
                        let sum = z.overflowing_add(ox_mid);
                        let rx = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                        p15_cases.push((format!("p15_c2_{}_k{}_w{}", tag, k, wrap), rx, base_ry, ox_mid, base_oy));
                    }
                }
            }
        }
        for ox_v in [
            U256::from_limbs([0, 0, 0, 0x8000_0000_0000_0000]),
            U256::from_limbs([1, 0, 0, 0x8000_0000_0000_0000]),
            ox_mid,
            U256::from_limbs([u64::MAX, u64::MAX, u64::MAX, 0x7fff_ffff_ffff_ffff]),
        ] {
            for z_v in [
                U256::from(1u64),
                p_secp - U256::from(1u64),
                p_secp - U256::from(2u64),
                p_secp - ox_v,
                p_secp - ox_v - U256::from(1u64),
                p_secp - ox_v + U256::from(1u64),
                U256::from_limbs([0xffff_ffff_ffff_fc2f, u64::MAX, u64::MAX, 0x1000_0000_0000_0000]),
                U256::from_limbs([0xffff_ffff_ffff_fc30, u64::MAX, u64::MAX, 0x1000_0000_0000_0000]),
                U256::from_limbs([0xffff_ffff_ffff_fc2f, u64::MAX, u64::MAX, 0xd000_0000_0000_0000]),
                U256::from_limbs([0xffff_ffff_ffff_fc30, u64::MAX, u64::MAX, 0xd000_0000_0000_0000]),
            ] {
                if z_v >= p_secp || z_v.is_zero() { continue; }
                let sum = z_v.overflowing_add(ox_v);
                let rx = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                p15_cases.push((format!("p15_ext_{:04x}", z_v.as_limbs()[0] & 0xffff), rx, base_ry, ox_v, base_oy));
            }
        }

        // Run FIXED Patch(15)[1053..] across ALL p15_cases (enabled b768=ALL1 AND disabled b768=0)!
        let mut p15_pass = 0usize;
        let mut p15_dis_pass = 0usize;
        for chunk in p15_cases.chunks(64) {
            let mut sz = [U256::ZERO; 64];
            let mut sm = [U256::ZERO; 64];
            let mut sox = [ox_mid; 64];
            let mut soy = [base_oy; 64];
            for (i, (_, rx, ry, ox, oy)) in chunk.iter().enumerate() {
                sox[i] = *ox;
                soy[i] = *oy;
                sz[i] = if *rx >= *ox { *rx - *ox } else { *rx + (p_secp - *ox) };
                let sum_m = ry.overflowing_add(*oy);
                sm[i] = if sum_m.1 || sum_m.0 >= p_secp { sum_m.0.wrapping_sub(p_secp) } else { sum_m.0 };
            }
            // Enabled b768 = ALL1
            let mut xof_f = xof_seeded(b"p15-fix-en");
            let mut sim = Simulator::new(626, 65536, &mut xof_f);
            pack_u256_to_lanes(&sox, &rc0, &mut sim.bits);
            pack_u256_to_lanes(&soy, &rc1, &mut sim.bits);
            sim.bits[768] = u64::MAX;
            pack_u256_to_lanes(&sz, &q0_256, &mut sim.qubits);
            pack_u256_to_lanes(&sm, &q256_512, &mut sim.qubits);
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
            sim_rows(&mut sim, &mut st, &p15_clean);
            let gx = unpack_u256_from_lanes(&rq0, &sim.qubits);
            let gy = unpack_u256_from_lanes(&rq1, &sim.qubits);
            for (i, (name, rx, ry, _, _)) in chunk.iter().enumerate() {
                let nz: Vec<usize> = (512..626).filter(|&q| ((sim.qubits[q] >> i) & 1) != 0).collect();
                let ph = (sim.phase >> i) & 1;
                let nzb = (512..=9985).filter(|&b| ((sim.bits[b] >> i) & 1) != 0).count();
                assert_eq!(gx[i], *rx, "Patch(15)[1053..] rx mismatch on {name}");
                assert_eq!(gy[i], *ry, "Patch(15)[1053..] ry mismatch on {name}");
                assert!(nz.is_empty(), "Patch(15)[1053..] dirty ancillas {:?} on {name}", nz);
                assert_eq!(ph, 0, "Patch(15)[1053..] phase leak on {name}");
                assert_eq!(nzb, 0, "Patch(15)[1053..] dirty b512..=9985 ({nzb}) on {name}");
                p15_pass += 1;
            }
            // Disabled b768 = 0: must be exact identity on qubits & phase!
            let mut xof_d = xof_seeded(b"p15-fix-dis");
            let mut sim_d = Simulator::new(626, 65536, &mut xof_d);
            pack_u256_to_lanes(&sox, &rc0, &mut sim_d.bits);
            pack_u256_to_lanes(&soy, &rc1, &mut sim_d.bits);
            pack_u256_to_lanes(&sz, &q0_256, &mut sim_d.qubits);
            pack_u256_to_lanes(&sm, &q256_512, &mut sim_d.qubits);
            let mut st_d = SimExecState::new();
            sim_rows(&mut sim_d, &mut st_d, &[[15, 768, NONE, NONE]]);
            sim_rows(&mut sim_d, &mut st_d, &p15_clean);
            let dgx = unpack_u256_from_lanes(&q0_256, &sim_d.qubits);
            let dgy = unpack_u256_from_lanes(&q256_512, &sim_d.qubits);
            for (i, (name, _, _, _, _)) in chunk.iter().enumerate() {
                let nz: Vec<usize> = (512..626).filter(|&q| ((sim_d.qubits[q] >> i) & 1) != 0).collect();
                assert_eq!(dgx[i], sz[i], "Patch(15)[1053..] b768=0 q0..256 leak on {name}");
                assert_eq!(dgy[i], sm[i], "Patch(15)[1053..] b768=0 q256..512 leak on {name}");
                assert!(nz.is_empty(), "Patch(15)[1053..] b768=0 anc leak {:?} on {name}", nz);
                assert_eq!((sim_d.phase >> i) & 1, 0, "Patch(15)[1053..] b768=0 phase leak on {name}");
                p15_dis_pass += 1;
            }
        }
        eprintln!(
            "[M] FIXED Patch(15)[1053..] PASS: enabled={}/{} disabled={}/{} (0 anc/phase/cls/bit errors!)",
            p15_pass, p15_cases.len(), p15_dis_pass, p15_cases.len()
        );

        // ------------------------------------------------------------------
        // C. MUTANT #1 (old seg27 X(512)+toggle_carry16_977 + legacy p15[0..]):
        //    MUST be caught on ALL 6 Panel D witnesses (4x q532, 2x q534) AND on rx>=ox cls fail!
        // ------------------------------------------------------------------
        {
            let mut sz = [U256::ZERO; 64];
            let mut sm = [U256::ZERO; 64];
            let mut sox = [ox_mid; 64];
            let mut soy = [base_oy; 64];
            let mut srx = [witnesses[0].5; 64];
            let mut sry = [witnesses[0].6; 64];
            // Shots 0..6 = W1..W6, Shot 6 = rx>=ox (wrap=0) with z[0..16]==0xFC2F, Shot 7 = rx>=ox with z[32..48]==0xFFFF
            for (i, (_, _, _, ox, oy, rx, ry)) in witnesses.iter().enumerate() {
                sox[i] = *ox; soy[i] = *oy; srx[i] = *rx; sry[i] = *ry;
                sz[i] = if *rx >= *ox { *rx - *ox } else { *rx + (p_secp - *ox) };
                let sum_m = ry.overflowing_add(*oy);
                sm[i] = if sum_m.1 || sum_m.0 >= p_secp { sum_m.0.wrapping_sub(p_secp) } else { sum_m.0 };
            }
            let z_fc2f_w0 = U256::from_limbs([0x1234_5678_9abc_fc2f, 0x2222, 0x3333, 0x1000_0000_0000_0000]);
            let z_c2ff_w0 = U256::from_limbs([0x1234_ffff_9abc_1234, 0x2222, 0x3333, 0x1000_0000_0000_0000]);
            for (idx, zv) in [(6usize, z_fc2f_w0), (7usize, z_c2ff_w0)] {
                sox[idx] = ox_mid; soy[idx] = base_oy; sz[idx] = zv;
                srx[idx] = zv + ox_mid; // wrap=0 (rx >= ox)
                sry[idx] = base_ry;
                let sum_m = base_ry.overflowing_add(base_oy);
                sm[idx] = if sum_m.1 || sum_m.0 >= p_secp { sum_m.0.wrapping_sub(p_secp) } else { sum_m.0 };
            }
            let mut xof_m1 = xof_seeded(b"mut1-p15");
            let mut sim_m1 = Simulator::new(626, 65536, &mut xof_m1);
            pack_u256_to_lanes(&sox, &rc0, &mut sim_m1.bits);
            pack_u256_to_lanes(&soy, &rc1, &mut sim_m1.bits);
            sim_m1.bits[768] = u64::MAX;
            pack_u256_to_lanes(&sz, &q0_256, &mut sim_m1.qubits);
            pack_u256_to_lanes(&sm, &q256_512, &mut sim_m1.qubits);
            let mut st_m1 = SimExecState::new();
            sim_rows(&mut sim_m1, &mut st_m1, &[[15, 768, NONE, NONE]]);
            sim_rows(&mut sim_m1, &mut st_m1, &mut_seg27_old_rows);
            sim_rows(&mut sim_m1, &mut st_m1, &p15_legacy);
            let gx = unpack_u256_from_lanes(&rq0, &sim_m1.qubits);
            let expected_dirty = [vec![532usize], vec![532], vec![532], vec![534], vec![534], vec![532]];
            for i in 0..6 {
                let nz: Vec<usize> = (512..626).filter(|&q| ((sim_m1.qubits[q] >> i) & 1) != 0).collect();
                assert_eq!(gx[i], srx[i], "Mutant 1 W{} should reproduce cls=0!", i + 1);
                assert_eq!(nz, expected_dirty[i], "Mutant 1 W{} dirty wire mismatch!", i + 1);
            }
            assert_ne!(gx[6], srx[6], "Mutant 1 shot 6 (fc2f wrap=0) must corrupt rx!");
            assert_ne!(gx[7], srx[7], "Mutant 1 shot 7 (c2=ffff wrap=0) must corrupt rx!");
            eprintln!("[M] MUTANT #1 CAUGHT: old seg27+p15[0..] reproduced exact 4x q532 + 2x q534 on W1..W6 AND 2/2 rx>=ox cls fails!");
        }

        // ------------------------------------------------------------------
        // D. Constructive Patch(0) -> uncompute_patch0_carries_977 corner suite:
        //    - All 6 Panel D witnesses
        //    - EVERY 16-bit chunk k = 0..15 of w = (ty - oy) mod p ON/BELOW/ABOVE + cascades,
        //      with BOTH ty < oy and ty >= oy
        // ------------------------------------------------------------------
        let base_tx = witnesses[0].1;
        let mut p0_cases: Vec<(String, U256, U256, U256, U256, U256)> = Vec::new();
        for (nm, tx, ty, ox, oy, _, _) in &witnesses {
            let w = if *ty >= *oy { *ty - *oy } else { *ty + (p_secp - *oy) };
            p0_cases.push((nm.clone(), *tx, *ty, *ox, *oy, w));
        }
        for k in 0..16usize {
            for &wrap_y in &[0u64, 1u64] {
                let hi = if wrap_y == 0 { 0x1000_0000_0000_0000u64 } else { 0xc000_0000_0000_0000u64 };
                // Chunk 0 (fc2e / fc2f / fc30 / 1234) + cascade through chunk k
                for &(tag, lo0) in &[("fc2e", 0xfc2eu64), ("fc2f", 0xfc2f), ("fc30", 0xfc30), ("1234", 0x1234)] {
                    let mut l = [0x1234_5678_9abc_0000u64 | lo0, 0x2222_3333_4444_5555, 0x6666_7777_8888_9999, hi];
                    for j in 1..=k.min(14) {
                        l[j / 4] |= 0xffffu64 << ((j % 4) * 16);
                    }
                    let w = U256::from_limbs(l);
                    if w >= p_secp || w.is_zero() { continue; }
                    let sy = w.overflowing_add(base_oy);
                    let ty = if sy.1 || sy.0 >= p_secp { sy.0.wrapping_sub(p_secp) } else { sy.0 };
                    p0_cases.push((format!("p0_c0_{}_k{}_wy{}", tag, k, wrap_y), base_tx, ty, ox_mid, base_oy, w));
                }
                // Chunk 2 (fffe / ffff / 0000) + cascade through chunk k
                if k >= 2 {
                    for &(tag, c2) in &[("fffe", 0xfffeu64), ("ffff", 0xffff), ("0000", 0x0000)] {
                        let mut l = [0x1234_0000_9abc_1234u64 | (c2 << 32), 0x2222_3333_4444_5555, 0x6666_7777_8888_9999, hi];
                        for j in 3..=k.min(14) {
                            l[j / 4] |= 0xffffu64 << ((j % 4) * 16);
                        }
                        let w = U256::from_limbs(l);
                        if w >= p_secp || w.is_zero() { continue; }
                        let sy = w.overflowing_add(base_oy);
                        let ty = if sy.1 || sy.0 >= p_secp { sy.0.wrapping_sub(p_secp) } else { sy.0 };
                        p0_cases.push((format!("p0_c2_{}_k{}_wy{}", tag, k, wrap_y), base_tx, ty, ox_mid, base_oy, w));
                    }
                }
            }
        }
        // Extreme w = 1, p-1, all-ones chunks 0..14 (ripple all the way to q546!)
        for (nm, w) in [
            ("p0_w_1", U256::from(1u64)),
            ("p0_w_p_m1", p_secp - U256::from(1u64)),
            ("p0_w_all15_ripple", U256::from_limbs([0xffff_ffff_ffff_fc2f, u64::MAX, u64::MAX, 0x0000_ffff_ffff_ffff])),
        ] {
            let sy = w.overflowing_add(base_oy);
            let ty = if sy.1 || sy.0 >= p_secp { sy.0.wrapping_sub(p_secp) } else { sy.0 };
            p0_cases.push((nm.into(), base_tx, ty, ox_mid, base_oy, w));
        }

        let mut p0_pass = 0usize;
        let mut mut2_caught_q533 = 0usize;
        let mut mut2_caught_q534 = 0usize;
        let mut mut2_caught_q546 = 0usize;
        for chunk in p0_cases.chunks(64) {
            let mut stx = [base_tx; 64];
            let mut sty = [witnesses[0].2; 64];
            let mut sox = [ox_mid; 64];
            let mut soy = [base_oy; 64];
            for (i, (_, tx, ty, ox, oy, _)) in chunk.iter().enumerate() {
                stx[i] = *tx; sty[i] = *ty; sox[i] = *ox; soy[i] = *oy;
            }
            let mut xof_p = xof_seeded(b"p0-fix");
            let mut sim = Simulator::new(626, 65536, &mut xof_p);
            pack_u256_to_lanes(&stx, &rq0, &mut sim.qubits);
            pack_u256_to_lanes(&sty, &rq1, &mut sim.qubits);
            pack_u256_to_lanes(&sox, &rc0, &mut sim.bits);
            pack_u256_to_lanes(&soy, &rc1, &mut sim.bits);
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &p0);

            // Clone Patch(0) exit for Mutant #2 (old 1-wire toggle_carry16_977)!
            let mut xof_m2 = xof_seeded(b"mut2-p0");
            let mut sim_m2 = Simulator::new(626, 65536, &mut xof_m2);
            sim_m2.qubits.copy_from_slice(&sim.qubits);
            sim_m2.bits.copy_from_slice(&sim.bits);
            let mut st_m2 = SimExecState::new();
            sim_rows(&mut sim_m2, &mut st_m2, &[[15, 768, NONE, NONE]]);
            sim_rows(&mut sim_m2, &mut st_m2, &mut_p0_old1_rows);

            // Apply FIXED 15-wire uncompute_patch0_carries_977!
            sim_rows(&mut sim, &mut st, &uncomp15_rows);
            let gw = unpack_u256_from_lanes(&q256_512, &sim.qubits);

            for (i, (name, _, _, _, _, want_w)) in chunk.iter().enumerate() {
                let nz: Vec<usize> = (512..626).filter(|&q| ((sim.qubits[q] >> i) & 1) != 0).collect();
                assert_eq!(gw[i], *want_w, "Patch(0)+uncomp15 w corrupted on {name}");
                assert!(nz.is_empty(), "Patch(0)+uncomp15 dirty ancillas {:?} on {name}", nz);
                assert_eq!((sim.phase >> i) & 1, 0, "Patch(0)+uncomp15 phase leak on {name}");
                p0_pass += 1;
                if ((sim_m2.qubits[533] >> i) & 1) != 0 { mut2_caught_q533 += 1; }
                if ((sim_m2.qubits[534] >> i) & 1) != 0 { mut2_caught_q534 += 1; }
                if ((sim_m2.qubits[546] >> i) & 1) != 0 { mut2_caught_q546 += 1; }
            }
        }
        assert!(mut2_caught_q533 > 0, "Mutant #2 must leak q533!");
        assert!(mut2_caught_q534 > 0, "Mutant #2 must leak q534!");
        assert!(mut2_caught_q546 > 0, "Mutant #2 must leak q546!");
        eprintln!(
            "[M] FIXED Patch(0)->W1 uncompute_patch0_carries_977 PASS: {}/{} (ALL q512..625 = 0, phase = 0!)",
            p0_pass, p0_cases.len()
        );
        eprintln!(
            "[M] MUTANT #2 CAUGHT: old 1-wire toggle_carry16_977 leaked q533 ({}x), q534 ({}x), q546 ({}x)!",
            mut2_caught_q533, mut2_caught_q534, mut2_caught_q546
        );
        eprintln!("VERIFY_PATCH0_AND_PATCH15_ALL_BOUNDARIES_626_PASS");
    }

    /// Fast streaming `POST626` helper (`StreamPostPass(threads)` -> optional `AlgebraSink + RowAChainSink` ->
    /// `TailSchnSwpSink` -> `OpFoldSink`), feeding `crate::circuit::Op` directly into `on_op` (ZERO 3GB Vec allocation!).
    /// Note: set `with_row_a = true` ONLY when `q512..626 == |0>` at segment entry (exact on `ScanI(q532 clean)` & `ScanIp`),
    /// or when pricing `ROW_A_MBU_CAP` clears-first vs legacy loans-first deltas.
    fn run_post626_streaming<E, S>(
        threads: usize,
        with_row_a: bool,
        row_a_cap: u64,
        clears_first: bool,
        loan_cap: u64,
        emit_fn: E,
        mut on_op: S,
    ) -> (u64, u64, u64, u64, u64, u64, u64, u16, u16, u64, u64, u64, u64)
    where
        E: FnOnce(&mut dyn FnMut(Row)),
        S: FnMut(&crate::circuit::Op),
    {
        use std::sync::atomic::Ordering;
        post_pass::set_pp_ops_clean(true);
        crate::point_add::row_a_post::ROW_A_MBU_CAP.store(row_a_cap, Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(clears_first, Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(loan_cap, Ordering::Relaxed);

        let mut raw_ops = 0u64;
        let mut raw_ccx = 0u64;
        let mut raw_hmr = 0u64;
        let mut out_ops = 0u64;
        let mut out_ccx = 0u64;
        let mut out_ccz = 0u64;
        let mut out_hmr = 0u64;
        let mut max_q = 0u16;
        let mut max_bit = 0u16;
        let (mut s1_cl, mut s1_ln, mut s3_cl, mut s3_ln) = (0u64, 0u64, 0u64, 0u64);

        let cfg = StreamPostConfig {
            max_width: TARGET_WIDTH_626,
            cut_lo: 10_000_000,
            cut_hi: 12_000_000,
            threads,
            run_pre_peephole: true,
            tight_chunk_width: true,
            log: false,
            ..StreamPostConfig::default()
        };

        let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new(|op: &crate::circuit::Op| {
            if op.kind == crate::circuit::OperationType::AppendToRegister {
                return;
            }
            out_ops += 1;
            match op.kind {
                crate::circuit::OperationType::CCX => out_ccx += 1,
                crate::circuit::OperationType::CCZ => out_ccz += 1,
                crate::circuit::OperationType::Hmr => out_hmr += 1,
                _ => {}
            }
            for q in [op.q_target, op.q_control1, op.q_control2] {
                if q != crate::circuit::NO_QUBIT {
                    let qu = q.0 as u16;
                    assert!(qu < 626, "post626_stream: q={qu} >= 626");
                    if qu > max_q { max_q = qu; }
                }
            }
            for b in [op.c_target, op.c_condition] {
                if b != crate::circuit::NO_BIT {
                    let bu = b.0 as u16;
                    assert!(bu <= 65534, "post626_stream: bit={bu} > 65534");
                    if bu > max_bit { max_bit = bu; }
                }
            }
            on_op(op);
        });

        if with_row_a {
            let mut decls: Vec<Row> = Vec::with_capacity(512);
            for q in 0..256u16 { decls.push([2, 0, q, NONE]); }
            for q in 256..512u16 { decls.push([2, 1, q, NONE]); }
            let mut tail_sink = post_pass::TailSchnSwpSink::new_default(|sl: &[Row]| {
                fold.push_rows(sl);
            });
            let mut chain = crate::point_add::row_a_post::RowAChainSink::new(626, |sl: &[Row]| {
                tail_sink.push_slice(sl);
            });
            let mut alg = AlgebraSink::new(626, |sl: &[Row]| {
                chain.push_slice(sl);
            });
            alg.push_slice(&decls);
            let mut sp = StreamPostPass::new(cfg, |sl: &[Row]| {
                alg.push_slice(sl);
            });
            sp.set_piece_width_cap(TARGET_WIDTH_626);
            emit_fn(&mut |r: Row| {
                raw_ops += 1;
                if r[0] == 13 { raw_ccx += 1; } else if r[0] == 12 { raw_hmr += 1; }
                sp.push_row(r);
            });
            let _ = sp.finish();
            let _ = alg.finish();
            let rst = chain.finish();
            s1_cl = rst.s1_clears; s1_ln = rst.s1_loans;
            s3_cl = rst.s3_clears; s3_ln = rst.s3_loans;
            let _ = tail_sink.finish();
        } else {
            let mut tail_sink = post_pass::TailSchnSwpSink::new_default(|sl: &[Row]| {
                fold.push_rows(sl);
            });
            let mut alm = crate::point_add::row_a_post::almond_post::AlmondPost::new_stage_a();
            let mut sp = StreamPostPass::new(cfg, |sl: &[Row]| {
                alm.push_slice(sl, |out_sl: &[Row]| tail_sink.push_slice(out_sl));
            });
            sp.set_piece_width_cap(TARGET_WIDTH_626);
            emit_fn(&mut |r: Row| {
                raw_ops += 1;
                if r[0] == 13 { raw_ccx += 1; } else if r[0] == 12 { raw_hmr += 1; }
                sp.push_row(r);
            });
            let _ = sp.finish();
            let _ = alm.finish(|out_sl: &[Row]| tail_sink.push_slice(out_sl));
            let _ = tail_sink.finish();
        }
        let _ = fold.finish();

        crate::point_add::row_a_post::ROW_A_MBU_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
        crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(0, Ordering::Relaxed);
        post_pass::set_pp_ops_clean(false);
        (raw_ops, raw_ccx, raw_hmr, out_ops, out_ccx, out_ccz, out_hmr, max_q, max_bit, s1_cl, s1_ln, s3_cl, s3_ln)
    }

    /// Exchange-ladder fast streaming `[M]` measurement & `64/64` real-Sim proof for Walk Scans (`ScanI`, `ScanBp`, `ScanIp`).
    #[test]
    #[ignore]
    fn bench_scan_ex_0lam_and_exchange_ws_626() {
        use std::sync::atomic::Ordering;
        use cuts_walkscans_e19::WsExchangeCfg;
        let threads: usize = std::env::var("EXCHANGE_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(2);
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, rys) = gen_64_secp256k1();
        let mut u1 = [U256::ZERO; 64];
        let mut w = [U256::ZERO; 64];
        let mut lam = [U256::ZERO; 64];
        let mut z_diff = [U256::ZERO; 64];
        let mut m_val = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64];
        let mut v3 = [U256::ZERO; 64];
        let mut sig3 = [false; 64];
        for s in 0..64 {
            u1[s] = mod_sub(xs[s], a_s[s], p);
            w[s] = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w[s], mod_inv(u1[s], p), p);
            z_diff[s] = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff[s], p);
            r3[s] = rr3; v3[s] = vv3; sig3[s] = ss3;
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();

        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_CTRL_MSB_1CCX.store(true, Ordering::Relaxed);

        eprintln!("=== SCAN-EX WALK-SCAN [M] STREAMING POST626 (threads={threads}) & 64/64 SIM ===");

        // 1. Scan I'_626 FIRST (biggest immediate arbitrage vs 9145f8e0! q512..626 == |0>, exact with RowA!)
        {
            let cases: Vec<(&str, usize, usize, WsExchangeCfg, bool, u64, bool, u64)> = vec![
                ("ScanIp_9145_BASE_G16",     40, 33, WsExchangeCfg { mcx_mbu_cap: 16, mcx_mbu_slices: 8192, add_gidney_levels: 17, add_mbu_slices: 8192, use_extra_clean: false }, false, 0, true, 0),
                ("ScanIp_G0_TTKLo_old",      40, 33, WsExchangeCfg::PURE_NCT, false, 0, true, 0),
                ("ScanIp_G0_TTKLo_w8_512_532",40, 33, WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, false, 0, true, 0),
                ("ScanIp_ARBIT_TTKLo+mcx16", 40, 33, WsExchangeCfg { mcx_mbu_cap: 16, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0, use_extra_clean: true }, false, 0, true, 0),
                ("ScanIp_KNOB_t32_TTK+mcx16",40, 32, WsExchangeCfg { mcx_mbu_cap: 16, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0, use_extra_clean: true }, false, 0, true, 0),
                ("ScanIp_TIGHT_br41t34_mcx16",41, 34, WsExchangeCfg { mcx_mbu_cap: 16, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0, use_extra_clean: true }, false, 0, true, 0),
                ("ScanIp_ROWA_cap0",         40, 33, WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, true, 0, true, 0),
                ("ScanIp_ROWA_clears_2M",    40, 33, WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, true, 2_000_000, true, 0),
                ("ScanIp_ROWA_clears_ALL",   40, 33, WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, true, 50_000_000, true, 0),
                ("ScanIp_ROWA_legacy_2M",    40, 33, WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, true, 2_000_000, false, u64::MAX),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            let mut rowa0_o = 0i64; let mut rowa0_t = 0i64;
            for (tag, br_in, top_w, ex, with_ra, rcap, cfirst, lcap) in cases {
                let mut xof = xof_seeded(b"scan-ex-sip-64");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&z_diff, &q0_256, &mut sim.qubits);
                pack_u256_to_lanes(&m_val, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let mut prep = Vec::new();
                for (j, &b) in cuts_walkscans_e19::IP_REPAY_627.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if m_val[s].bit(237 + j) { m |= 1u64 << s; } }
                    sim.qubits[513 + j] = m;
                    prep.push([12, 513 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &prep);
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, s1c, s1l, s3c, s3l) = run_post626_streaming(
                    threads, with_ra, rcap, cfirst, lcap,
                    |cb| cuts_walkscans_e19::emit_ip_626_ex(cb, br_in, br_in, top_w, ex),
                    |op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            sim.apply_chunk(&mut st, op_buf.iter());
                            op_buf.clear();
                        }
                    },
                );
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                let gz = unpack_u256_from_lanes(&q0_256, &sim.qubits);
                let gm = unpack_u256_from_lanes(&q256_512, &sim.qubits);
                let mut ok = 0usize;
                for s in 0..64 {
                    assert_eq!(gz[s], z_diff[s], "{tag}: z_diff shot {s}");
                    if gm[s] == m_val[s] { ok += 1; }
                }
                for q in 512..626 { assert_eq!(sim.qubits[q], 0, "{tag}: clean q{q} dirty"); }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                for &b in &cuts_walkscans_e19::IP_REPAY_627 { assert_eq!(sim.bits[b as usize], 0, "{tag}: repay {b}"); }
                for b in [62_550usize, 65_500, 65_501, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b} dirty"); }
                if !tag.contains("KNOB") { assert_eq!(ok, 64, "{tag}: expected 64/64"); }
                let pt = pc + pcz;
                if tag == "ScanIp_9145_BASE_G16" { base_o = po as i64; base_t = pt as i64; }
                if tag == "ScanIp_ROWA_cap0" { rowa0_o = po as i64; rowa0_t = pt as i64; }
                let (ref_o, ref_t) = if with_ra { (rowa0_o, rowa0_t) } else { (base_o, base_t) };
                let do_p = po as i64 - ref_o; let dt_p = pt as i64 - ref_t;
                let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
                eprintln!("[M] {:<26} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} (c/l={}/{}+{}/{}) {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, s1c, s1l, s3c, s3l, ok);
            }
        }

        // 2. Scan I_626 (q532 clean -> exact with RowA too!)
        {
            let cases: Vec<(&str, WsExchangeCfg, bool, u64, bool, u64)> = vec![
                ("ScanI_BASE_G0",           WsExchangeCfg::PURE_NCT, false, 0, true, 0),
                ("ScanI_w8_q532",           WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, false, 0, true, 0),
                ("ScanI_q532_T0_bit0",      WsExchangeCfg { add_gidney_levels: 1, add_mbu_slices: 8192, use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, false, 0, true, 0),
                ("ScanI_q532_T0+T1_half",   WsExchangeCfg { mcx_mbu_cap: 15, mcx_mbu_slices: 4096, add_gidney_levels: 1, add_mbu_slices: 8192, use_extra_clean: true }, false, 0, true, 0),
                ("ScanI_q532_T0+T1_full",   WsExchangeCfg { mcx_mbu_cap: 15, mcx_mbu_slices: 8192, add_gidney_levels: 1, add_mbu_slices: 8192, use_extra_clean: true }, false, 0, true, 0),
                ("ScanI_q532_T3_gid_half",  WsExchangeCfg { mcx_mbu_cap: 15, mcx_mbu_slices: 8192, add_gidney_levels: 16, add_mbu_slices: 4096, use_extra_clean: true }, false, 0, true, 0),
                ("ScanI_ROWA_cap0",         WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, true, 0, true, 0),
                ("ScanI_ROWA_clears_2M",    WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, true, 2_000_000, true, 0),
                ("ScanI_ROWA_clears_ALL",   WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, true, 50_000_000, true, 0),
                ("ScanI_ROWA_legacy_2M",    WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }, true, 2_000_000, false, u64::MAX),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            let mut rowa0_o = 0i64; let mut rowa0_t = 0i64;
            for (tag, ex, with_ra, rcap, cfirst, lcap) in cases {
                let mut xof = xof_seeded(b"scan-ex-si-64");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&u1, &q0_256, &mut sim.qubits);
                pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let mut prep = Vec::new();
                for (j, &b) in cuts_walkscans_e19::I_REPAY_627.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if lam[s].bit(237 + j) { m |= 1u64 << s; } }
                    sim.qubits[512 + j] = m;
                    prep.push([12, 512 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &prep);
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, s1c, s1l, s3c, s3l) = run_post626_streaming(
                    threads, with_ra, rcap, cfirst, lcap,
                    |cb| cuts_walkscans_e19::emit_i_626_ex(cb, 39, 58, 43, 33, ex),
                    |op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            sim.apply_chunk(&mut st, op_buf.iter());
                            op_buf.clear();
                        }
                    },
                );
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                let gu = unpack_u256_from_lanes(&q0_256, &sim.qubits);
                let gl = unpack_u256_from_lanes(&q256_512, &sim.qubits);
                for s in 0..64 {
                    assert_eq!(gu[s], u1[s], "{tag}: u1 shot {s}");
                    assert_eq!(gl[s], lam[s], "{tag}: lam shot {s}");
                }
                for q in 512..626 { assert_eq!(sim.qubits[q], 0, "{tag}: clean q{q} dirty"); }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                for &b in &cuts_walkscans_e19::I_REPAY_627 { assert_eq!(sim.bits[b as usize], 0, "{tag}: repay {b}"); }
                for b in [62_550usize, 65_500, 65_501, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b} dirty"); }
                let pt = pc + pcz;
                if tag == "ScanI_BASE_G0" { base_o = po as i64; base_t = pt as i64; }
                if tag == "ScanI_ROWA_cap0" { rowa0_o = po as i64; rowa0_t = pt as i64; }
                let (ref_o, ref_t) = if with_ra { (rowa0_o, rowa0_t) } else { (base_o, base_t) };
                let do_p = po as i64 - ref_o; let dt_p = pt as i64 - ref_t;
                let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
                eprintln!("[M] {:<26} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} (c/l={}/{}+{}/{}) 64/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, s1c, s1l, s3c, s3l);
            }
        }

        // 3. Scan B'_626 (Tier 0/1/3 + partial half-slice + B42/t32 & B41/t31 knobs)
        {
            let cases: Vec<(&str, usize, usize, WsExchangeCfg)> = vec![
                ("ScanBp_BASE_G0_B44t33", 44, 33, WsExchangeCfg::PURE_NCT),
                ("ScanBp_T0_bit0",        44, 33, WsExchangeCfg { add_gidney_levels: 1, add_mbu_slices: 8192, ..WsExchangeCfg::PURE_NCT }),
                ("ScanBp_T0+T1_half",     44, 33, WsExchangeCfg { mcx_mbu_cap: 22, mcx_mbu_slices: 4096, add_gidney_levels: 1, add_mbu_slices: 8192, use_extra_clean: false }),
                ("ScanBp_T0+T1_full",     44, 33, WsExchangeCfg { mcx_mbu_cap: 22, mcx_mbu_slices: 8192, add_gidney_levels: 1, add_mbu_slices: 8192, use_extra_clean: false }),
                ("ScanBp_T3_gid_half",    44, 33, WsExchangeCfg { mcx_mbu_cap: 22, mcx_mbu_slices: 8192, add_gidney_levels: 23, add_mbu_slices: 4096, use_extra_clean: false }),
                ("ScanBp_KNOB_B43t32_G0", 43, 32, WsExchangeCfg::PURE_NCT),
                ("ScanBp_KNOB_B42t32_G0", 42, 32, WsExchangeCfg::PURE_NCT),
                ("ScanBp_KNOB_B41t31_G0", 41, 31, WsExchangeCfg::PURE_NCT),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            for (tag, b_in, top_w, ex) in cases {
                let mut xof = xof_seeded(b"scan-ex-sbp-64");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&r3, &(0..128u16).collect::<Vec<_>>(), &mut sim.qubits);
                pack_u256_to_lanes(&v3, &walkpair_k5::V_LANES_E19_626, &mut sim.qubits);
                let mut sm = 0u64;
                for s in 0..64 { if sig3[s] { sm |= 1u64 << s; } }
                sim.qubits[walkpair_k5::SIG_LANE_626 as usize] = sm;
                pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let mut prep = Vec::new();
                for (j, &b) in cuts_walkscans_e19::BP_REPAY_627.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if lam[s].bit(237 + j) { m |= 1u64 << s; } }
                    sim.qubits[128 + j] = m;
                    prep.push([12, 128 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &prep);
                let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
                let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, _, _, _, _) = run_post626_streaming(
                    threads, false, 0, true, 0,
                    |cb| cuts_walkscans_e19::emit_bp_626_sym128_ex(cb, 40, 62, b_in, top_w, ex),
                    |op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            sim.apply_chunk(&mut st, op_buf.iter());
                            op_buf.clear();
                        }
                    },
                );
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                let mut got_k = [0u32; 64];
                for (j, &q) in cuts_walkscans_e19::BP_OUT_LANES_626.iter().enumerate() {
                    for s in 0..64 { if ((sim.qubits[q as usize] >> s) & 1) != 0 { got_k[s] |= 1u32 << j; } }
                }
                let mut ok = 0usize;
                for s in 0..64 {
                    let want = ((lam[s] >> 237usize) & U256::from((1u64 << 19) - 1)).to::<u32>();
                    if got_k[s] == want { ok += 1; }
                }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                for &b in &cuts_walkscans_e19::BP_REPAY_627 { assert_eq!(sim.bits[b as usize], 0, "{tag}: repay {b}"); }
                for b in [62_550usize, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b} dirty"); }
                if !tag.contains("KNOB") { assert_eq!(ok, 64, "{tag}: expected 64/64"); }
                let pt = pc + pcz;
                if tag == "ScanBp_BASE_G0_B44t33" { base_o = po as i64; base_t = pt as i64; }
                let do_p = po as i64 - base_o; let dt_p = pt as i64 - base_t;
                let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
                eprintln!("[M] {:<26} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, ok);
            }
        }
        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
        eprintln!("BENCH_SCAN_EX_0LAM_AND_EXCHANGE_WS_626_DONE");
    }

    /// Exchange-ladder fast streaming `[M]` measurement & `64/64` real-Sim proof for Big Scans (`E1ScanD`, `Fp17`, `F18`, `E5ScanDp`).
    #[test]
    #[ignore]
    fn bench_scan_ex_bigscans_and_knobs_626() {
        use std::sync::atomic::Ordering;
        let threads: usize = std::env::var("EXCHANGE_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(4);
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, rys) = gen_64_secp256k1();
        let mut r1 = [U256::ZERO; 64]; let mut v1 = [U256::ZERO; 64]; let mut sig1 = [false; 64]; let mut y_e1 = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64]; let mut v3 = [U256::ZERO; 64]; let mut sig3 = [false; 64];
        let mut lam = [U256::ZERO; 64]; let mut m_val = [U256::ZERO; 64]; let mut y10 = [U256::ZERO; 64];
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w, mod_inv(u1, p), p);
            let (rr1, vv1, ss1) = half_gcd_128(u1, p);
            r1[s] = rr1; v1[s] = vv1; sig1[s] = ss1;
            let v1_s = if ss1 { mod_sub(U256::ZERO, vv1, p) } else { vv1 };
            y_e1[s] = mod_mul(v1_s, w, p);
            let zd = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(zd, p);
            r3[s] = rr3; v3[s] = vv3; sig3[s] = ss3;
            y10[s] = mod_mul(lam[s], rr3, p);
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let lay = layout_canonical_626();

        eprintln!("=== SCAN-EX BIG-SCAN [M] STREAMING POST626 (threads={threads}) & 64/64 SIM ===");

        let run_bs = |tag: &str,
                      emit_fn: &dyn Fn(&mut dyn FnMut(Row)),
                      r_in: &[U256; 64],
                      y_in: &[U256; 64],
                      p_val: &[U256; 64],
                      sig_in: &[bool; 64],
                      ebits: &[u16; 18],
                      do_sim: bool| -> (u64, u64, u64, u64, u64, u64, u16, u16, usize) {
            let mut xof = xof_seeded(b"scan-ex-bs-64");
            let mut sim = Simulator::new(626, 65536, &mut xof);
            let mut st = SimExecState::new();
            if do_sim {
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(r_in, &lay.r, &mut sim.qubits);
                pack_u256_to_lanes(y_in, &lay.y, &mut sim.qubits);
                pack_u256_to_lanes(p_val, &lay.pass, &mut sim.qubits);
                let mut sm = 0u64;
                for s in 0..64 { if sig_in[s] { sm |= 1u64 << s; } }
                sim.qubits[Q626_BIG4_SIGMA as usize] = sm;
                let mut prep = Vec::new();
                for (j, &b) in ebits.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if p_val[s].bit(110 + j) { m |= 1u64 << s; } }
                    sim.qubits[128 + j] = m;
                    prep.push([12, 128 + j as u16, b, NONE]);
                }
                sim_rows(&mut sim, &mut st, &prep);
            }
            let mut op_buf: Vec<crate::circuit::Op> = Vec::with_capacity(65_536);
            let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, _, _, _, _) = run_post626_streaming(
                threads, false, 0, true, 0,
                |cb| emit_fn(cb),
                |op| {
                    if do_sim {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 {
                            sim.apply_chunk(&mut st, op_buf.iter());
                            op_buf.clear();
                        }
                    }
                },
            );
            let mut ok = 0usize;
            if do_sim {
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                for s in 0..64 {
                    let mut got = 0u32;
                    for j in 0..18 { if ((sim.qubits[128 + j] >> s) & 1) != 0 { got |= 1u32 << j; } }
                    let want = ((p_val[s] >> 110usize) & U256::from((1u64 << 18) - 1)).to::<u32>();
                    if got == want { ok += 1; }
                }
                for &q in &lay.clean[18..] { assert_eq!(sim.qubits[q as usize], 0, "{tag}: clean q{q} dirty"); }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                for &b in ebits { assert_eq!(sim.bits[b as usize], 0, "{tag}: repay {b}"); }
                for b in [62_551usize, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b} dirty"); }
            }
            (ro, rc, rh, po, pc + pcz, ph, pmq, pmb, ok)
        };

        // 1. F18_626 (FIRST: exact cuccaro_zero_slice A/B! + T0 + T0+T1 + B41/t33 + B40/t32 + M64)
        {
            let cases: Vec<(&str, bool, usize, usize, usize, usize, usize, usize, usize)> = vec![
                ("F18_OLD_NO_ZSLICE",   false, 32, 42, 34, 0, 0, 0, 0),
                ("F18_FIX_ZSLICE",      true,  32, 42, 34, 0, 0, 0, 0),
                ("F18_T0_bit0",         true,  32, 42, 34, 0, 0, 1, 8192),
                ("F18_T0+T1_mcx24",     true,  32, 42, 34, 24, 8192, 1, 8192),
                ("F18_KNOB_B41M32t33",  true,  32, 41, 33, 0, 0, 0, 0),
                ("F18_KNOB_B40M32t32",  true,  32, 40, 32, 0, 0, 0, 0),
                ("F18_KNOB_B42M64t32",  true,  64, 42, 32, 0, 0, 0, 0),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            for (tag, zsl, m_in, b_in, top_w, mc, ms, al, as_) in cases {
                crate::point_add::bigscan_f18_626::F18_USE_ZSLICE.store(zsl, Ordering::Relaxed);
                let (ro, rc, rh, po, pt, ph, pmq, pmb, ok) = run_bs(
                    tag,
                    &|cb| crate::point_add::bigscan_f18_626::emit_f18_626_ex(
                        cb, crate::point_add::bigscan_f18_626::F18_Y_CL, crate::point_add::bigscan_f18_626::F18_V_CL,
                        crate::point_add::bigscan_f18_626::F18_G_DIAG, m_in, b_in, top_w, mc, ms, al, as_,
                    ),
                    &r1, &lam, &v1, &sig1, &crate::point_add::bigscan_f18_626::F18_ERASE_BITS_626, true,
                );
                if !tag.contains("KNOB") { assert_eq!(ok, 64, "{tag}: expected 64/64"); }
                if tag == "F18_OLD_NO_ZSLICE" { base_o = po as i64; base_t = pt as i64; }
                let do_p = po as i64 - base_o; let dt_p = pt as i64 - base_t;
                let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
                eprintln!("[M] {:<20} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, ok);
            }
            crate::point_add::bigscan_f18_626::F18_USE_ZSLICE.store(true, Ordering::Relaxed);
        }

        // 2. E1ScanD_626 (from_cl0 POST pricing + standalone 64/64 Sim on BASE, T0+T1, B41/t33, B40/t32)
        {
            let cases: Vec<(&str, usize, usize, usize, usize, usize, usize)> = vec![
                ("E1_BASE_B42t34",  42, 34, 0, 0, 0, 0),
                ("E1_T0_bit0",      42, 34, 0, 0, 1, 8192),
                ("E1_T0+T1_mcx23",  42, 34, 23, 8192, 1, 8192),
                ("E1_KNOB_B41t33",  41, 33, 0, 0, 0, 0),
                ("E1_KNOB_B40t32",  40, 32, 0, 0, 0, 0),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            for (tag, b_in, top_w, mc, ms, al, as_) in cases {
                let (ro, rc, rh, po, pt, ph, pmq, pmb, _) = run_bs(
                    tag,
                    &|cb| crate::point_add::bigscan_e1_fp17_626::emit_e1_scan_d_626_ex(cb, true, b_in, top_w, mc, ms, al, as_),
                    &v1, &y_e1, &r1, &sig1, &E1_ERASE_BITS_626, false,
                );
                // Standalone 64/64 Sim check (raw stream, ~5s!):
                let mut xof = xof_seeded(b"scan-ex-e1-sim");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&v1, &lay.r, &mut sim.qubits);
                pack_u256_to_lanes(&y_e1, &lay.y, &mut sim.qubits);
                pack_u256_to_lanes(&r1, &lay.pass, &mut sim.qubits);
                let mut sm = 0u64; for s in 0..64 { if sig1[s] { sm |= 1u64 << s; } }
                sim.qubits[Q626_BIG4_SIGMA as usize] = sm;
                let mut prep = Vec::new();
                for (j, &b) in E1_ERASE_BITS_626.iter().enumerate() {
                    let mut m = 0u64; for s in 0..64 { if r1[s].bit(110 + j) { m |= 1u64 << s; } }
                    sim.qubits[128 + j] = m; prep.push([12, 128 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &prep);
                let mut op_buf = Vec::with_capacity(65_536);
                crate::point_add::bigscan_e1_fp17_626::emit_e1_scan_d_626_ex(&mut |r| {
                    op_buf.push(row_to_op(r));
                    if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                }, false, b_in, top_w, mc, ms, al, as_);
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                let mut ok = 0usize;
                for s in 0..64 {
                    let mut got = 0u32;
                    for j in 0..18 { if ((sim.qubits[128 + j] >> s) & 1) != 0 { got |= 1u32 << j; } }
                    let want = ((r1[s] >> 110usize) & U256::from((1u64 << 18) - 1)).to::<u32>();
                    if got == want { ok += 1; }
                }
                for &q in &lay.clean[18..] { assert_eq!(sim.qubits[q as usize], 0, "{tag}: clean q{q} dirty"); }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                if !tag.contains("KNOB") { assert_eq!(ok, 64, "{tag}: expected 64/64"); }
                if tag == "E1_BASE_B42t34" { base_o = po as i64; base_t = pt as i64; }
                let do_p = po as i64 - base_o; let dt_p = pt as i64 - base_t;
                let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
                eprintln!("[M] {:<20} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, ok);
            }
        }

        // 3. Fp17_626 (from_cl0 POST pricing + standalone 64/64 Sim check on T0+T1)
        {
            let cases: Vec<(&str, usize, usize, usize, usize, usize, usize)> = vec![
                ("Fp17_BASE_B42t34", 42, 34, 0, 0, 0, 0),
                ("Fp17_T0_bit0",     42, 34, 0, 0, 1, 8192),
                ("Fp17_T0+T1_mcx23", 42, 34, 23, 8192, 1, 8192),
                ("Fp17_KNOB_B41t33", 41, 33, 0, 0, 0, 0),
                ("Fp17_KNOB_B40t32", 40, 32, 0, 0, 0, 0),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            for (tag, b_in, top_w, mc, ms, al, as_) in cases {
                let (ro, rc, rh, po, pt, ph, pmq, pmb, _) = run_bs(
                    tag,
                    &|cb| crate::point_add::bigscan_e1_fp17_626::emit_fp17_626_ex(cb, true, b_in, top_w, mc, ms, al, as_),
                    &v3, &m_val, &r3, &sig3, &FP17_ERASE_BITS_626, false,
                );
                // Standalone 64/64 Sim check (raw stream, ~5s!):
                let mut xof = xof_seeded(b"scan-ex-fp17-sim");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&v3, &lay.r, &mut sim.qubits);
                pack_u256_to_lanes(&m_val, &lay.y, &mut sim.qubits);
                pack_u256_to_lanes(&r3, &lay.pass, &mut sim.qubits);
                let mut sm = 0u64; for s in 0..64 { if sig3[s] { sm |= 1u64 << s; } }
                sim.qubits[Q626_BIG4_SIGMA as usize] = sm;
                let mut prep = Vec::new();
                for (j, &b) in FP17_ERASE_BITS_626.iter().enumerate() {
                    let mut m = 0u64; for s in 0..64 { if r3[s].bit(110 + j) { m |= 1u64 << s; } }
                    sim.qubits[128 + j] = m; prep.push([12, 128 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &prep);
                let mut op_buf = Vec::with_capacity(65_536);
                crate::point_add::bigscan_e1_fp17_626::emit_fp17_626_ex(&mut |r| {
                    op_buf.push(row_to_op(r));
                    if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                }, false, b_in, top_w, mc, ms, al, as_);
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                let mut ok = 0usize;
                for s in 0..64 {
                    let mut got = 0u32;
                    for j in 0..18 { if ((sim.qubits[128 + j] >> s) & 1) != 0 { got |= 1u32 << j; } }
                    let want = ((r3[s] >> 110usize) & U256::from((1u64 << 18) - 1)).to::<u32>();
                    if got == want { ok += 1; }
                }
                for &q in &lay.clean[18..] { assert_eq!(sim.qubits[q as usize], 0, "{tag}: clean q{q} dirty"); }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                if !tag.contains("KNOB") { assert_eq!(ok, 64, "{tag}: expected 64/64"); }
                if tag == "Fp17_BASE_B42t34" { base_o = po as i64; base_t = pt as i64; }
                let do_p = po as i64 - base_o; let dt_p = pt as i64 - base_t;
                let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
                eprintln!("[M] {:<20} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, ok);
            }
        }

        // 4. E5ScanDp_626 (BASE + T0 + T0+T1 + M64/B42/t32 + B41/t33 + B40/t32)
        {
            let cases: Vec<(&str, usize, usize, usize, usize, usize, usize, usize)> = vec![
                ("E5_BASE_B42M32t34",  32, 42, 34, 0, 0, 0, 0),
                ("E5_T0_bit0",         32, 42, 34, 0, 0, 1, 8192),
                ("E5_T0+T1_mcx18",     32, 42, 34, 18, 8192, 1, 8192),
                ("E5_KNOB_B42M64t32",  64, 42, 32, 0, 0, 0, 0),
                ("E5_KNOB_B41M32t33",  32, 41, 33, 0, 0, 0, 0),
                ("E5_KNOB_B40M32t32",  32, 40, 32, 0, 0, 0, 0),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            for (tag, m_in, b_in, top_w, mc, ms, al, as_) in cases {
                let (ro, rc, rh, po, pt, ph, pmq, pmb, ok) = run_bs(
                    tag,
                    &|cb| crate::point_add::bigscan_e5_626::emit_e5_scan_dp_626_ex(cb, m_in, b_in, top_w, mc, ms, al, as_),
                    &r3, &y10, &v3, &sig3, &crate::point_add::bigscan_e5_626::E5_ERASE_BITS_626, true,
                );
                if !tag.contains("KNOB") { assert_eq!(ok, 64, "{tag}: expected 64/64"); }
                if tag == "E5_BASE_B42M32t34" { base_o = po as i64; base_t = pt as i64; }
                let do_p = po as i64 - base_o; let dt_p = pt as i64 - base_t;
                let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
                eprintln!("[M] {:<20} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, ok);
            }
        }
        eprintln!("BENCH_SCAN_EX_BIGSCANS_AND_KNOBS_626_DONE");
    }

    /// Exchange-ladder Batch 2: exact `[M]` pricing & `64/64` Sim for:
    /// (1) `ScanIp` SAFE `M=32` knobs (`br40/B38/M32/t32` +0.207 lam `0` FN w/ `mcx16` & `mcx18`; `br40/B39/M64/t32`),
    /// (2) `ScanB` SAFE/TIGHT knobs (`B41M32`, `B40M32` +0.069 lam, `B41M64` +0.344 lam, `B40M64`),
    /// (3) `W3_626` (`Walk` standalone, `q512..626==0` exact!) `ROW_A` clears-first (`1.0 op/T`) vs legacy (`3.0 ops/T`)!
    #[test]
    #[ignore]
    fn bench_scan_ex_extra_knobs_and_rowa_walks_626() {
        use std::sync::atomic::Ordering;
        use cuts_walkscans_e19::WsExchangeCfg;
        let threads: usize = std::env::var("EXCHANGE_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(6);
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, rys) = gen_64_secp256k1();
        let mut r1 = [U256::ZERO; 64]; let mut v1 = [U256::ZERO; 64]; let mut sig1 = [false; 64];
        let mut w = [U256::ZERO; 64]; let mut lam = [U256::ZERO; 64];
        let mut z_diff = [U256::ZERO; 64]; let mut m_val = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64]; let mut v3 = [U256::ZERO; 64]; let mut sig3 = [false; 64];
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            w[s] = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w[s], mod_inv(u1, p), p);
            let (rr1, vv1, ss1) = half_gcd_128(u1, p);
            r1[s] = rr1; v1[s] = vv1; sig1[s] = ss1;
            z_diff[s] = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff[s], p);
            r3[s] = rr3; v3[s] = vv3; sig3[s] = ss3;
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();

        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(true, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_CTRL_MSB_1CCX.store(true, Ordering::Relaxed);

        eprintln!("=== SCAN-EX BATCH-2 [M] STREAMING POST626 (threads={threads}) & 64/64 SIM ===");

        // 1. ScanIp SAFE M=32 & B39 knobs (referenced against ScanIp_9145_BASE_G16 = 227,207,794 / 62,199,939)
        {
            const BASE_IP_O: i64 = 227_207_794;
            const BASE_IP_T: i64 = 62_199_939;
            let cases: Vec<(&str, usize, usize, usize, usize, WsExchangeCfg)> = vec![
                ("ScanIp_B38M32t32_G0",    40, 38, 32, 32, WsExchangeCfg { use_extra_clean: true, ..WsExchangeCfg::PURE_NCT }),
                ("ScanIp_B38M32t32_mcx16", 40, 38, 32, 32, WsExchangeCfg { mcx_mbu_cap: 16, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0, use_extra_clean: true }),
                ("ScanIp_B38M32t32_mcx18", 40, 38, 32, 32, WsExchangeCfg { mcx_mbu_cap: 18, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0, use_extra_clean: true }),
                ("ScanIp_B39M64t32_mcx17", 40, 39, 64, 32, WsExchangeCfg { mcx_mbu_cap: 17, mcx_mbu_slices: 8192, add_gidney_levels: 0, add_mbu_slices: 0, use_extra_clean: true }),
            ];
            for (tag, br, b_in, m_blk, top_w, ex) in cases {
                let mut xof = xof_seeded(b"scan-ex-sip-b2");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&z_diff, &q0_256, &mut sim.qubits);
                pack_u256_to_lanes(&m_val, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let mut prep = Vec::new();
                for (j, &b) in cuts_walkscans_e19::IP_REPAY_627.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if m_val[s].bit(237 + j) { m |= 1u64 << s; } }
                    sim.qubits[513 + j] = m;
                    prep.push([12, 513 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &prep);
                let mut op_buf = Vec::with_capacity(65_536);
                let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, _, _, _, _) = run_post626_streaming(
                    threads, false, 0, true, 0,
                    |cb| cuts_walkscans_e19::emit_ip_626_ex_mb(cb, br, b_in, m_blk, top_w, ex),
                    |op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                    },
                );
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                let gz = unpack_u256_from_lanes(&q0_256, &sim.qubits);
                let gm = unpack_u256_from_lanes(&q256_512, &sim.qubits);
                let mut ok = 0usize;
                for s in 0..64 {
                    assert_eq!(gz[s], z_diff[s], "{tag}: z_diff shot {s}");
                    if gm[s] == m_val[s] { ok += 1; }
                }
                for q in 512..626 { assert_eq!(sim.qubits[q], 0, "{tag}: clean q{q} dirty"); }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                for &b in &cuts_walkscans_e19::IP_REPAY_627 { assert_eq!(sim.bits[b as usize], 0, "{tag}: repay {b}"); }
                for b in [62_550usize, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b}"); }
                let pt = pc + pcz;
                eprintln!("[M] {:<24} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | d9145_Ops={:>+10} d9145_T={:>+10} {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, po as i64 - BASE_IP_O, pt as i64 - BASE_IP_T, ok);
            }
        }

        // 2. ScanB_626 SAFE/TIGHT knobs (`B41M32`, `B40M32` +0.069 lam, `B41M64` +0.344 lam, `B40M64`)
        {
            let cases: Vec<(&str, usize, usize)> = vec![
                ("ScanB_BASE_B41M32t30", 32, 41),
                ("ScanB_KNOB_B40M32t30", 32, 40),
                ("ScanB_KNOB_B41M64t30", 64, 41),
                ("ScanB_KNOB_B40M64t30", 64, 40),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            for (tag, m_in, b_in) in cases {
                let mut xof = xof_seeded(b"scan-ex-sb-b2");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&r1, &(0..128u16).collect::<Vec<_>>(), &mut sim.qubits);
                pack_u256_to_lanes(&v1, &walkpair_k5::V_LANES_E19_626, &mut sim.qubits);
                let mut sm = 0u64;
                for s in 0..64 { if sig1[s] { sm |= 1u64 << s; } }
                sim.qubits[walkpair_k5::SIG_LANE_626 as usize] = sm;
                pack_u256_to_lanes(&w, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let mut prep = Vec::new();
                for (j, &b) in cuts_walkscans_e19::B_REPAY_626.iter().enumerate() {
                    let mut m = 0u64;
                    for s in 0..64 { if w[s].bit(237 + j) { m |= 1u64 << s; } }
                    sim.qubits[128 + j] = m;
                    prep.push([12, 128 + j as u16, b, NONE]);
                }
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &prep);
                let mut op_buf = Vec::with_capacity(65_536);
                let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, _, _, _, _) = run_post626_streaming(
                    threads, false, 0, true, 0,
                    |cb| cuts_walkscans_e19::emit_b_626_sym128_cfg(cb, m_in, b_in, 44, 7),
                    |op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                    },
                );
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                let mut ok = 0usize;
                for s in 0..64 {
                    let mut got = 0u32;
                    for (j, &q) in cuts_walkscans_e19::B_OUT_LANES_626.iter().enumerate() {
                        if ((sim.qubits[q as usize] >> s) & 1) != 0 { got |= 1u32 << j; }
                    }
                    let want = ((w[s] >> 237usize) & U256::from((1u64 << 19) - 1)).to::<u32>();
                    if got == want { ok += 1; }
                }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                for &b in &cuts_walkscans_e19::B_REPAY_626 { assert_eq!(sim.bits[b as usize], 0, "{tag}: repay {b}"); }
                for b in [62_550usize, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b}"); }
                let pt = pc + pcz;
                if tag == "ScanB_BASE_B41M32t30" { base_o = po as i64; base_t = pt as i64; }
                eprintln!("[M] {:<24} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, po as i64 - base_o, pt as i64 - base_t, ok);
            }
        }

        // 3. W3_626 (exact clean q512..626 == |0> Walk!) ROW_A clears-first (`1.0 op/T`) vs legacy (`3.0 ops/T`)!
        {
            let wcfg = walkpair_k5::WalkConfig::n256_q626_c20_k123();
            let cases: Vec<(&str, u64, bool, u64)> = vec![
                ("W3_ROWA_cap0",         0,          true,  0),
                ("W3_ROWA_clears_2M",    2_000_000,  true,  0),
                ("W3_ROWA_clears_ALL",   50_000_000, true,  0),
                ("W3_ROWA_legacy_2M",    2_000_000,  false, u64::MAX),
                ("W3_ROWA_legacy_ALL",   50_000_000, false, u64::MAX),
            ];
            let mut base_o = 0i64; let mut base_t = 0i64;
            for (tag, rcap, cfirst, lcap) in cases {
                let mut xof = xof_seeded(b"scan-ex-w3-rowa");
                let mut sim = Simulator::new(626, 65536, &mut xof);
                pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
                pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
                pack_u256_to_lanes(&z_diff, &q0_256, &mut sim.qubits);
                pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
                let mut st = SimExecState::new();
                let mut op_buf = Vec::with_capacity(65_536);
                let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, s1c, s1l, s3c, s3l) = run_post626_streaming(
                    threads, true, rcap, cfirst, lcap,
                    |cb| {
                        let mut e = walkpair_k5::Emit::streaming(cb, TARGET_WIDTH_626);
                        emit_w3_k5_e19_626_from_erased(&mut e, wcfg);
                    },
                    |op| {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                    },
                );
                if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
                let gr = unpack_u256_from_lanes(&(0..128u16).collect::<Vec<_>>(), &sim.qubits);
                let gv = unpack_u256_from_lanes(&walkpair_k5::V_LANES_E19_626, &sim.qubits);
                let mut ok = 0usize;
                for s in 0..64 {
                    let sgot = ((sim.qubits[walkpair_k5::SIG_LANE_626 as usize] >> s) & 1) != 0;
                    if gr[s] == r3[s] && gv[s] == v3[s] && sgot == sig3[s] { ok += 1; }
                }
                assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
                for b in [65_500usize, 65_501, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b}"); }
                assert_eq!(ok, 64, "{tag}: expected 64/64");
                let pt = pc + pcz;
                if tag == "W3_ROWA_cap0" { base_o = po as i64; base_t = pt as i64; }
                let do_p = po as i64 - base_o; let dt_p = pt as i64 - base_t;
                let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
                eprintln!("[M] {:<24} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} (c/l={}/{}+{}/{}) {}/64 PASS",
                    tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, s1c, s1l, s3c, s3l, ok);
            }
        }
        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_IP_HYBRID_TTKLO.store(false, Ordering::Relaxed);
        eprintln!("BENCH_SCAN_EX_BATCH2_DONE");
    }

    /// Exchange-ladder focused `ScanBp_626` Tier 0/1/3 + half-slice linearity + knob `[M]` & `64/64` Sim certification.
    #[test]
    #[ignore]
    fn bench_scan_ex_scanbp_626() {
        use std::sync::atomic::Ordering;
        use cuts_walkscans_e19::WsExchangeCfg;
        let threads: usize = std::env::var("EXCHANGE_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(6);
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, _rys) = gen_64_secp256k1();
        let mut lam = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64]; let mut v3 = [U256::ZERO; 64]; let mut sig3 = [false; 64];
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w, mod_inv(u1, p), p);
            let z_diff = mod_sub(rxs[s], a_s[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(z_diff, p);
            r3[s] = rr3; v3[s] = vv3; sig3[s] = ss3;
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(true, Ordering::Relaxed);
        crate::point_add::walkscan_vm::WS_CTRL_MSB_1CCX.store(true, Ordering::Relaxed);
        eprintln!("=== SCAN-EX SCANBP [M] STREAMING POST626 (threads={threads}) & 64/64 SIM ===");
        let cases: Vec<(&str, usize, usize, WsExchangeCfg)> = vec![
            ("ScanBp_BASE_G0_B44t33", 44, 33, WsExchangeCfg::PURE_NCT),
            ("ScanBp_T0_bit0",        44, 33, WsExchangeCfg { add_gidney_levels: 1, add_mbu_slices: 8192, ..WsExchangeCfg::PURE_NCT }),
            ("ScanBp_T0+T1_half",     44, 33, WsExchangeCfg { mcx_mbu_cap: 22, mcx_mbu_slices: 4096, add_gidney_levels: 1, add_mbu_slices: 8192, use_extra_clean: false }),
            ("ScanBp_T0+T1_full",     44, 33, WsExchangeCfg { mcx_mbu_cap: 22, mcx_mbu_slices: 8192, add_gidney_levels: 1, add_mbu_slices: 8192, use_extra_clean: false }),
            ("ScanBp_T3_gid_half",    44, 33, WsExchangeCfg { mcx_mbu_cap: 22, mcx_mbu_slices: 8192, add_gidney_levels: 23, add_mbu_slices: 4096, use_extra_clean: false }),
            ("ScanBp_KNOB_B43t32_G0", 43, 32, WsExchangeCfg::PURE_NCT),
            ("ScanBp_KNOB_B42t32_G0", 42, 32, WsExchangeCfg::PURE_NCT),
            ("ScanBp_KNOB_B41t31_G0", 41, 31, WsExchangeCfg::PURE_NCT),
        ];
        let mut base_o = 0i64; let mut base_t = 0i64;
        for (tag, b_in, top_w, ex) in cases {
            let mut xof = xof_seeded(b"scan-ex-sbp-64");
            let mut sim = Simulator::new(626, 65536, &mut xof);
            pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
            pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
            pack_u256_to_lanes(&r3, &(0..128u16).collect::<Vec<_>>(), &mut sim.qubits);
            pack_u256_to_lanes(&v3, &walkpair_k5::V_LANES_E19_626, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 { if sig3[s] { sm |= 1u64 << s; } }
            sim.qubits[walkpair_k5::SIG_LANE_626 as usize] = sm;
            pack_u256_to_lanes(&lam, &(256..493u16).collect::<Vec<_>>(), &mut sim.qubits);
            let mut prep = Vec::new();
            for (j, &b) in cuts_walkscans_e19::BP_REPAY_627.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if lam[s].bit(237 + j) { m |= 1u64 << s; } }
                sim.qubits[128 + j] = m;
                prep.push([12, 128 + j as u16, b, NONE]);
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &prep);
            let mut op_buf = Vec::with_capacity(65_536);
            let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, _, _, _, _) = run_post626_streaming(
                threads, false, 0, true, 0,
                |cb| cuts_walkscans_e19::emit_bp_626_sym128_ex(cb, 40, 62, b_in, top_w, ex),
                |op| {
                    op_buf.push(*op);
                    if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                },
            );
            if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
            let mut got_k = [0u32; 64];
            for (j, &q) in cuts_walkscans_e19::BP_OUT_LANES_626.iter().enumerate() {
                for s in 0..64 { if ((sim.qubits[q as usize] >> s) & 1) != 0 { got_k[s] |= 1u32 << j; } }
            }
            let mut ok = 0usize;
            for s in 0..64 {
                let want = ((lam[s] >> 237usize) & U256::from((1u64 << 19) - 1)).to::<u32>();
                if got_k[s] == want { ok += 1; }
            }
            assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
            for &b in &cuts_walkscans_e19::BP_REPAY_627 { assert_eq!(sim.bits[b as usize], 0, "{tag}: repay {b}"); }
            for b in [62_550usize, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b} dirty"); }
            if !tag.contains("KNOB") { assert_eq!(ok, 64, "{tag}: expected 64/64"); }
            let pt = pc + pcz;
            if tag == "ScanBp_BASE_G0_B44t33" { base_o = po as i64; base_t = pt as i64; }
            let do_p = po as i64 - base_o; let dt_p = pt as i64 - base_t;
            let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
            eprintln!("[M] {:<24} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} {}/64 PASS",
                tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, ok);
        }
        crate::point_add::walkscan_vm::WS_ZERO_MAJ_RELOAD.store(false, Ordering::Relaxed);
        eprintln!("BENCH_SCAN_EX_SCANBP_626_DONE");
    }

    /// Exchange-ladder focused `W3+W4` (2 Walks = exact 1/2 of all 4 Walks, self-inverse `phase=0`!) `ROW_A`
    /// clears-first (`1.0 op/T`) vs legacy loans-first (`3.0 ops/T`) `[M]` & `64/64` Sim certification.
    #[test]
    #[ignore]
    fn bench_scan_ex_w34_rowa_626() {
        let threads: usize = std::env::var("EXCHANGE_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(4);
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, _rys) = gen_64_secp256k1();
        let mut lam = [U256::ZERO; 64]; let mut z_diff = [U256::ZERO; 64];
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w, mod_inv(u1, p), p);
            z_diff[s] = mod_sub(rxs[s], a_s[s], p);
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_493: Vec<u16> = (256..493).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let wcfg = walkpair_k5::WalkConfig::n256_q626_c20_k123();
        eprintln!("=== SCAN-EX W3+W4 (2 WALKS, PHASE=0) ROW_A CLEARS-FIRST VS LEGACY [M] (threads={threads}) ===");
        let cases: Vec<(&str, u64, bool, u64)> = vec![
            ("W34_ROWA_cap0",         0,          true,  0),
            ("W34_ROWA_clears_2M",    2_000_000,  true,  0),
            ("W34_ROWA_clears_ALL",   50_000_000, true,  0),
            ("W34_ROWA_legacy_2M",    2_000_000,  false, u64::MAX),
            ("W34_ROWA_legacy_ALL",   50_000_000, false, u64::MAX),
        ];
        let mut base_o = 0i64; let mut base_t = 0i64;
        for (tag, rcap, cfirst, lcap) in cases {
            let mut xof = xof_seeded(b"scan-ex-w34-rowa");
            let mut sim = Simulator::new(626, 65536, &mut xof);
            pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
            pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
            pack_u256_to_lanes(&z_diff, &q0_256, &mut sim.qubits);
            pack_u256_to_lanes(&lam, &q256_493, &mut sim.qubits);
            let mut st = SimExecState::new();
            let mut op_buf = Vec::with_capacity(65_536);
            let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, s1c, s1l, s3c, s3l) = run_post626_streaming(
                threads, true, rcap, cfirst, lcap,
                |cb| {
                    let mut e = walkpair_k5::Emit::streaming(cb, TARGET_WIDTH_626);
                    emit_w3_k5_e19_626_from_erased(&mut e, wcfg);
                    emit_w4_k5_e19_626_from_erased(&mut e, wcfg);
                },
                |op| {
                    op_buf.push(*op);
                    if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                },
            );
            if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
            let gz = unpack_u256_from_lanes(&q0_256, &sim.qubits);
            let gl = unpack_u256_from_lanes(&q256_493, &sim.qubits);
            let mask237 = (U256::from(1u64) << 237usize) - U256::from(1u64);
            let mut ok = 0usize;
            for s in 0..64 {
                if gz[s] == z_diff[s] && gl[s] == (lam[s] & mask237) { ok += 1; }
            }
            for q in 493..626 { assert_eq!(sim.qubits[q], 0, "{tag}: clean q{q} dirty"); }
            assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
            for b in [65_500usize, 65_501, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b}"); }
            assert_eq!(ok, 64, "{tag}: expected 64/64");
            let pt = pc + pcz;
            if tag == "W34_ROWA_cap0" { base_o = po as i64; base_t = pt as i64; }
            let do_p = po as i64 - base_o; let dt_p = pt as i64 - base_t;
            let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
            eprintln!("[M] {:<24} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dOps={:>+10} dT={:>+10} ops/T={:>6} (c/l={}/{}+{}/{}) {}/64 PASS",
                tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio, s1c, s1l, s3c, s3l, ok);
        }
        eprintln!("BENCH_SCAN_EX_W34_ROWA_626_DONE");
    }

    /// Exchange-ladder Big-Scan Tier 3 (`add_mbu_gidney` full) + `0`-Hmr `cuccaro_zero_slice_add(1,1)` `[M]` & `64/64` Sim cert.
    #[test]
    #[ignore]
    fn bench_scan_ex_bigscan_t3_626() {
        let threads: usize = std::env::var("EXCHANGE_THREADS").ok().and_then(|s| s.parse().ok()).unwrap_or(2);
        let p = secp256k1_p();
        let (xs, ys, a_s, ds, rxs, rys) = gen_64_secp256k1();
        let mut r1 = [U256::ZERO; 64]; let mut v1 = [U256::ZERO; 64]; let mut sig1 = [false; 64]; let mut y_e1 = [U256::ZERO; 64];
        let mut r3 = [U256::ZERO; 64]; let mut v3 = [U256::ZERO; 64]; let mut sig3 = [false; 64];
        let mut lam = [U256::ZERO; 64]; let mut m_val = [U256::ZERO; 64]; let mut y10 = [U256::ZERO; 64];
        for s in 0..64 {
            let u1 = mod_sub(xs[s], a_s[s], p);
            let w = mod_sub(ys[s], ds[s], p);
            lam[s] = mod_mul(w, mod_inv(u1, p), p);
            let (rr1, vv1, ss1) = half_gcd_128(u1, p);
            r1[s] = rr1; v1[s] = vv1; sig1[s] = ss1;
            let v1_s = if ss1 { mod_sub(U256::ZERO, vv1, p) } else { vv1 };
            y_e1[s] = mod_mul(v1_s, w, p);
            let zd = mod_sub(rxs[s], a_s[s], p);
            m_val[s] = mod_add(rys[s], ds[s], p);
            let (rr3, vv3, ss3) = half_gcd_128(zd, p);
            r3[s] = rr3; v3[s] = vv3; sig3[s] = ss3;
            y10[s] = mod_mul(lam[s], rr3, p);
        }
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let lay = layout_canonical_626();
        eprintln!("=== SCAN-EX BIG-SCAN TIER 3 & ZSLICE-11 [M] (threads={threads}) & 64/64 SIM ===");

        let check_one = |tag: &str,
                         ref_o: i64,
                         ref_t: i64,
                         emit_post: &dyn Fn(&mut dyn FnMut(Row)),
                         emit_sim_opt: Option<&dyn Fn(&mut dyn FnMut(Row))>,
                         r_in: &[U256; 64],
                         y_in: &[U256; 64],
                         p_val: &[U256; 64],
                         sig_in: &[bool; 64],
                         ebits: &[u16; 18]| {
            let mut xof = xof_seeded(b"scan-ex-bst3-64");
            let mut sim = Simulator::new(626, 65536, &mut xof);
            let mut st = SimExecState::new();
            pack_u256_to_lanes(&a_s, &q0_256, &mut sim.bits);
            pack_u256_to_lanes(&ds, &q256_512, &mut sim.bits);
            pack_u256_to_lanes(r_in, &lay.r, &mut sim.qubits);
            pack_u256_to_lanes(y_in, &lay.y, &mut sim.qubits);
            pack_u256_to_lanes(p_val, &lay.pass, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 { if sig_in[s] { sm |= 1u64 << s; } }
            sim.qubits[Q626_BIG4_SIGMA as usize] = sm;
            let mut prep = Vec::new();
            for (j, &b) in ebits.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if p_val[s].bit(110 + j) { m |= 1u64 << s; } }
                sim.qubits[128 + j] = m;
                prep.push([12, 128 + j as u16, b, NONE]);
            }
            sim_rows(&mut sim, &mut st, &prep);
            let inline_sim = emit_sim_opt.is_none();
            let mut op_buf = Vec::with_capacity(65_536);
            let (ro, rc, rh, po, pc, pcz, ph, pmq, pmb, _, _, _, _) = run_post626_streaming(
                threads, false, 0, true, 0,
                |cb| emit_post(cb),
                |op| {
                    if inline_sim {
                        op_buf.push(*op);
                        if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                    }
                },
            );
            if let Some(es) = emit_sim_opt {
                es(&mut |r| {
                    op_buf.push(row_to_op(r));
                    if op_buf.len() >= 65_536 { sim.apply_chunk(&mut st, op_buf.iter()); op_buf.clear(); }
                });
            }
            if !op_buf.is_empty() { sim.apply_chunk(&mut st, op_buf.iter()); }
            let mut ok = 0usize;
            for s in 0..64 {
                let mut got = 0u32;
                for j in 0..18 { if ((sim.qubits[128 + j] >> s) & 1) != 0 { got |= 1u32 << j; } }
                let want = ((p_val[s] >> 110usize) & U256::from((1u64 << 18) - 1)).to::<u32>();
                if got == want { ok += 1; }
            }
            for &q in &lay.clean[18..] { assert_eq!(sim.qubits[q as usize], 0, "{tag}: clean q{q} dirty"); }
            assert_eq!(sim.phase, 0, "{tag}: phase={:#x}", sim.phase);
            for &b in ebits { assert_eq!(sim.bits[b as usize], 0, "{tag}: repay {b}"); }
            for b in [62_551usize, 65_532] { assert_eq!(sim.bits[b], 0, "{tag}: scratch b{b} dirty"); }
            assert_eq!(ok, 64, "{tag}: expected 64/64");
            let pt = pc + pcz;
            let do_p = po as i64 - ref_o; let dt_p = pt as i64 - ref_t;
            let ratio = if dt_p < 0 { format!("{:.3}", do_p as f64 / (-dt_p) as f64) } else { "n/a".into() };
            eprintln!("[M] {:<20} raw={:>11}/{:>10}/{:>8} | POST={:>11} T={:>10} hmr={:>8} mq={} mb={} | dT1_Ops={:>+10} dT1_T={:>+10} marg={:>6} 64/64 PASS",
                tag, ro, rc, rh, po, pt, ph, pmq, pmb, do_p, dt_p, ratio);
        };

        // Compare vs sealed T0+T1 POST numbers from bench_bs.log!
        check_one("F18_ZSL11_0HMR",  255_106_651, 86_896_269,
            &|cb| crate::point_add::bigscan_f18_626::emit_f18_626_ex(cb, crate::point_add::bigscan_f18_626::F18_Y_CL, crate::point_add::bigscan_f18_626::F18_V_CL, crate::point_add::bigscan_f18_626::F18_G_DIAG, 32, 42, 34, 0, 0, 0, 0),
            None, &r1, &lam, &v1, &sig1, &crate::point_add::bigscan_f18_626::F18_ERASE_BITS_626);
        check_one("F18_T3_gid_full", 258_470_886, 80_063_438,
            &|cb| crate::point_add::bigscan_f18_626::emit_f18_626_ex(cb, crate::point_add::bigscan_f18_626::F18_Y_CL, crate::point_add::bigscan_f18_626::F18_V_CL, crate::point_add::bigscan_f18_626::F18_G_DIAG, 32, 42, 34, 24, 8192, 25, 8192),
            None, &r1, &lam, &v1, &sig1, &crate::point_add::bigscan_f18_626::F18_ERASE_BITS_626);
        check_one("E1_ZSL11_0HMR",   244_155_425, 80_128_417,
            &|cb| crate::point_add::bigscan_e1_fp17_626::emit_e1_scan_d_626_ex(cb, true, 42, 34, 0, 0, 0, 0),
            Some(&|cb| crate::point_add::bigscan_e1_fp17_626::emit_e1_scan_d_626_ex(cb, false, 42, 34, 0, 0, 0, 0)),
            &v1, &y_e1, &r1, &sig1, &E1_ERASE_BITS_626);
        check_one("E1_T3_gid_full",  249_119_782, 73_574_815,
            &|cb| crate::point_add::bigscan_e1_fp17_626::emit_e1_scan_d_626_ex(cb, true, 42, 34, 23, 8192, 24, 8192),
            Some(&|cb| crate::point_add::bigscan_e1_fp17_626::emit_e1_scan_d_626_ex(cb, false, 42, 34, 23, 8192, 24, 8192)),
            &v1, &y_e1, &r1, &sig1, &E1_ERASE_BITS_626);
        check_one("Fp17_T3_gid_full",246_258_734, 72_581_268,
            &|cb| crate::point_add::bigscan_e1_fp17_626::emit_fp17_626_ex(cb, true, 42, 34, 23, 8192, 24, 8192),
            Some(&|cb| crate::point_add::bigscan_e1_fp17_626::emit_fp17_626_ex(cb, false, 42, 34, 23, 8192, 24, 8192)),
            &v3, &m_val, &r3, &sig3, &FP17_ERASE_BITS_626);
        check_one("E5_T3_gid_full",  251_181_781, 77_933_714,
            &|cb| crate::point_add::bigscan_e5_626::emit_e5_scan_dp_626_ex(cb, 32, 42, 34, 18, 8192, 19, 8192),
            None, &r3, &y10, &v3, &sig3, &crate::point_add::bigscan_e5_626::E5_ERASE_BITS_626);
        eprintln!("BENCH_SCAN_EX_BIGSCAN_T3_626_DONE");
    }
}
