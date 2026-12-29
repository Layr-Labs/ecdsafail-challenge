//! Standalone Scan-Inner-Loop Compression Lab (`Q <= 620` / `Q = 618` profile & kernel bench).
//! Read-only against all existing scan emitters; measures exact RAW and exact production FINAL
//! (`StreamPostPass -> AlgebraSink -> row_a_post -> TailSchnSwpSink -> WholeCleanupSink -> OpFoldSink`)
//! op counts per step and per component across `ScanB`, `F18`, `E5`, `ScanI`, `ScanBp`, `Fp17`, `E1`.

#![allow(unused_imports, dead_code)]
use std::sync::atomic::Ordering;
use std::sync::mpsc;
use std::time::Instant;

use super::bigscan_e1_fp17_626::set_m6b_tls_overrides;
use super::bigscan_e5_626;
use super::bigscan_f18_626::{self, set_m6_f18_ctr_tls};
use super::cuts_620_wire::{Prod620ScansSlots, Scans620Slots, TARGET_WIDTH_620};
use super::cuts_623_wire::Q623PostCfg;
use super::cuts_628_wire::AlgebraSink;
use super::post_pass::{self, StreamPostConfig, StreamPostPass, TailSchnSwpSink};
use super::walkscan_vm::Vm;
use super::Row;

#[derive(Default, Clone, Copy)]
struct RawStats {
    total: u64,
    ccx: u64,
    cx: u64,
    x: u64,
    hmr: u64,
    other: u64,
    max_q: u16,
}

impl RawStats {
    #[inline]
    fn push(&mut self, r: Row) {
        self.total += 1;
        match r[0] {
            13 => self.ccx += 1,
            8 => self.cx += 1,
            6 => self.x += 1,
            12 => self.hmr += 1,
            _ => self.other += 1,
        }
        let nq = match r[0] {
            13 | 14 => 3,
            8 | 9 | 10 => 2,
            6 | 7 | 12 => 1,
            _ => 0,
        };
        for i in 0..nq {
            if r[1 + i] > self.max_q {
                self.max_q = r[1 + i];
            }
        }
    }
}

#[derive(Default, Clone, Copy)]
struct FinalStats {
    raw_ops: u64,
    raw_ccx: u64,
    post_ops: u64,
    final_ops: u64,
    final_ccx: u64,
    final_cx: u64,
    final_x: u64,
    final_hmr: u64,
    final_other: u64,
}

/// Run an arbitrary row slice through the EXACT `Q = 620` production post-pass pipeline
/// (`StreamPostPass -> AlgebraSink -> row_a_post -> TailSchnSwpSink -> WholeCleanupSink -> OpFoldSink::new_q622_ops_first`).
fn run_exact_final_pipeline(rows: &[Row]) -> FinalStats {
    let pp = Q623PostCfg::PURE_NCT;
    post_pass::set_pp_ops_flags(true, true, true, !pp.peep_expand, true, !pp.join_merge, false);
    post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);

    let mut raw_ccx = 0u64;
    for &r in rows {
        if r[0] == 13 {
            raw_ccx += 1;
        }
    }

    let cfg = StreamPostConfig {
        max_width: TARGET_WIDTH_620,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads: 2,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: false,
        ..StreamPostConfig::default()
    };

    let (post_ops, final_ops, final_ccx, final_cx, final_x, final_hmr, final_other) = std::thread::scope(|sc| {
        let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(8);
        let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(8);

        let h_alg = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let mut alg = AlgebraSink::new(TARGET_WIDTH_620, |rs: &[Row]| {
                    if !rs.is_empty() {
                        tx_rowa.send(rs.to_vec()).unwrap();
                    }
                });
                while let Ok(chunk) = rx_alg.recv() {
                    alg.push_slice(&chunk);
                }
                let _ = alg.finish();
                drop(tx_rowa);
            })
            .unwrap();

        let h_rowa = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let _ = crate::point_add::row_a_post::run_pipelined(rx_rowa, TARGET_WIDTH_620, |rs: &[Row]| {
                    if !rs.is_empty() {
                        tx_tail.send(rs.to_vec()).unwrap();
                    }
                });
                drop(tx_tail);
            })
            .unwrap();

        let h_tail = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(sc, move || {
                let (mut f_ops, mut f_ccx, mut f_cx, mut f_x, mut f_hmr, mut f_oth) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
                {
                    let hmr_kind = crate::point_add::row_to_op([12, 0, 0, super::NONE]).kind;
                    let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q622_ops_first(
                        |op: &crate::circuit::Op| {
                            use crate::circuit::OperationType::*;
                            f_ops += 1;
                            if op.kind == hmr_kind {
                                f_hmr += 1;
                            } else {
                                match op.kind {
                                    CCX | CCZ => f_ccx += 1,
                                    CX | CZ => f_cx += 1,
                                    X | Z => f_x += 1,
                                    _ => f_oth += 1,
                                }
                            }
                        },
                    );
                    {
                        let mut wc = post_pass::WholeCleanupSink::new(
                            TARGET_WIDTH_620,
                            post_pass::WHOLE_CLEANUP_SCRATCH,
                            pp.whole_cln_cap,
                            |rs: &[Row]| fold.push_rows(rs),
                        );
                        let mut tail_sink = TailSchnSwpSink::new_default(|rs: &[Row]| wc.push_slice(rs));
                        while let Ok(chunk) = rx_tail.recv() {
                            tail_sink.push_slice(&chunk);
                        }
                        let _ = tail_sink.finish();
                        let _ = wc.finish();
                    }
                    let _ = fold.finish();
                }
                (f_ops, f_ccx, f_cx, f_x, f_hmr, f_oth)
            })
            .unwrap();

        let mut sp = StreamPostPass::new(cfg, |chunk: &[Row]| {
            if !chunk.is_empty() {
                tx_alg.send(chunk.to_vec()).unwrap();
            }
        });
        sp.set_piece_width_cap(TARGET_WIDTH_620);
        for q in 0..512u16 {
            sp.push_row([2, 0, q, super::NONE]);
        }
        sp.push_row([15, 768, super::NONE, super::NONE]);
        sp.enter_body_scope();
        sp.push_slice(rows);
        sp.enter_finish_scope();
        sp.push_row([16, super::NONE, super::NONE, super::NONE]);
        let st = sp.finish();
        drop(tx_alg);

        h_alg.join().unwrap();
        h_rowa.join().unwrap();
        let (f_ops, f_ccx, f_cx, f_x, f_hmr, f_oth) = h_tail.join().unwrap();
        let ovh = 514u64;
        (
            (st.post_ops as u64).saturating_sub(ovh),
            f_ops.saturating_sub(ovh),
            f_ccx,
            f_cx,
            f_x,
            f_hmr,
            f_oth.saturating_sub(ovh),
        )
    });

    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);

    FinalStats {
        raw_ops: rows.len() as u64,
        raw_ccx,
        post_ops,
        final_ops,
        final_ccx,
        final_cx,
        final_x,
        final_hmr,
        final_other,
    }
}

fn report_bench(label: &str, steps: usize, rows: &[Row]) {
    let st = run_exact_final_pipeline(rows);
    let s = steps as f64;
    eprintln!(
        "  {:<36} | raw/st={:7.2} (ccx={:6.2}) | post/st={:7.2} | FINAL/st={:7.2} (ccx={:6.2} cx={:6.2} x={:5.2} hmr={:5.2} oth={:4.2}) | ratio={:.3}x",
        label,
        st.raw_ops as f64 / s,
        st.raw_ccx as f64 / s,
        st.post_ops as f64 / s,
        st.final_ops as f64 / s,
        st.final_ccx as f64 / s,
        st.final_cx as f64 / s,
        st.final_x as f64 / s,
        st.final_hmr as f64 / s,
        st.final_other as f64 / s,
        st.final_ops as f64 / st.raw_ops.max(1) as f64,
    );
}

#[test]
fn test_scan_lab_step2_profile() {
    let t0 = Instant::now();
    // Part 1 already measured in v2 & v5 (all 12 full scans); jump straight to Part 2 & Part 3 FINAL-pipeline bench!
    eprintln!("\n================ PART 2: EXACT FINAL-PIPELINE INNER-LOOP BENCH (256 STEPS) ================");
    // Build disjoint dummy wire map inside 0..620 matching real ScanB / F18 / E5 / ScanBp layouts:
    let y_reg: Vec<u16> = (0..80).collect();
    let v_reg: Vec<u16> = (80..160).collect();
    let a_reg: Vec<u16> = (160..240).collect();
    let pad_d: Vec<u16> = (240..340).collect();
    let ctr_lo5: Vec<u16> = (340..345).collect();
    let ctr_lo4: Vec<u16> = (340..344).collect();
    let z: u16 = 512;
    let hit: u16 = 513;
    let clean24: Vec<u16> = (514..538).collect();
    let clean23: &[u16] = &clean24[..23];
    let clean22: &[u16] = &clean24[..22];
    let clean19: &[u16] = &clean24[..19];
    let clean18: &[u16] = &clean24[..18];
    let clean17: &[u16] = &clean24[..17];
    let sb_bit: u16 = 62_550;

    let y_hi42 = &y_reg[38..80];
    let v_hi42 = &v_reg[38..80];
    let a_hi42 = &a_reg[38..80];
    let v_lo38 = &v_reg[0..38];
    let a_lo38 = &a_reg[0..38];
    let top32 = &y_reg[48..80];
    let y_top15 = &y_reg[65..80];

    // 2A. ScanB inner loop (`b_in=41`, `top=30`, `m_in=64`, 4 sub-blocks = 256 steps)
    {
        let y_b = &y_reg[0..72];
        let v_b = &v_reg[0..72];
        let a_clean_b = &a_reg[0..45];
        let a_mid_b = &a_clean_b[0..4]; // a_cl=45, b_in=41 -> a_mid=4
        let a_in_b = &a_clean_b[4..45];
        let y_hi_b = &y_b[31..72];
        let v_hi_b = &v_b[31..72];
        let top30_b = &y_b[42..72];
        let mut keys30_b = top30_b.to_vec();
        keys30_b.rotate_right(4);
        let y_c4_b = &y_b[68..72];
        let y_c18_b = &y_b[54..72];
        let d18_b = &pad_d[..18];

        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _sb in 0..4usize {
                for j in 0..64usize {
                    if (j & 15) != 15 {
                        vm.kg_hold(&keys30_b, hit, z, 2);
                        vm.held_inc(y_c4_b, hit, z);
                    } else {
                        vm.mcx_kg(top30_b, hit, z);
                        vm.pair_bias(y_c18_b, d18_b, hit, z, true);
                    }
                    if j + 2 >= 64 {
                        vm.scan_b_finish(y_hi_b, v_hi_b, a_in_b, z, j, 64);
                    } else {
                        vm.scan_pair_b(y_hi_b, v_hi_b, a_in_b, z, j, 64);
                    }
                }
                vm.scan_split_end(&y_b[6..], &v_b[..31], v_hi_b, 6, z, false);
                vm.add(a_in_b, v_hi_b, z, -1, -1);
                // approximate add_signed_shifted(v_reg, a_mid, 33):
                vm.add(a_mid_b, &v_b[33..37], z, -1, -1);
            }
        }
        report_bench("ScanB_inner_full(b41,t30,m64)", 256, &rows);

        // Component split of ScanB inner loop:
        let mut r_hit = Vec::new();
        {
            let mut cb = |r| r_hit.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _sb in 0..4usize {
                for j in 0..64usize {
                    if (j & 15) != 15 {
                        vm.kg_hold(&keys30_b, hit, z, 2);
                        vm.held_inc(y_c4_b, hit, z);
                    } else {
                        vm.mcx_kg(top30_b, hit, z);
                        vm.pair_bias(y_c18_b, d18_b, hit, z, true);
                    }
                }
            }
        }
        report_bench("  ScanB_hit+ctr(kg_hold+held_inc)", 256, &r_hit);

        let mut r_step = Vec::new();
        {
            let mut cb = |r| r_step.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _sb in 0..4usize {
                for j in 0..64usize {
                    if j + 2 >= 64 {
                        vm.scan_b_finish(y_hi_b, v_hi_b, a_in_b, z, j, 64);
                    } else {
                        vm.scan_pair_b(y_hi_b, v_hi_b, a_in_b, z, j, 64);
                    }
                }
            }
        }
        report_bench("  ScanB_step(scan_pair_b,b41)", 256, &r_step);
    }

    // 2B. F18 inner loop variants (256 steps)
    let bench_f18 = |label: &str, c_anc_all: &[u16], m_in: usize, force_joint: bool, force_stable: bool, use_qsp: bool| {
        let n_blk = 256 / m_in;
        let sh_m = if m_in == 32 { 5 } else { 6 };
        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            if force_stable {
                vm.stable_start(v_lo38, a_lo38, c_anc_all[0], false);
            }
            let c_anc = if force_stable { &c_anc_all[1..] } else { c_anc_all };
            for g in 0..n_blk {
                for j in 0..m_in {
                    let k = g * m_in + j;
                    let used = if use_qsp { 2 } else if force_joint && j != 0 {
                        if (j & 15) == 15 { 19 } else { 22 }
                    } else { 16 };
                    let mcx_pad = if j != 0 && c_anc.len() >= used {
                        &c_anc[..c_anc.len() - used]
                    } else {
                        c_anc
                    };
                    let count = (k & 31) == 31;
                    if count && mcx_pad.len() >= 4 {
                        vm.hit_dec(top32, 15, hit, z, mcx_pad, sb_bit);
                    } else {
                        vm.mcx_clean_hybrid(top32, hit, z, &[], mcx_pad, sb_bit);
                        if count {
                            if mcx_pad.len() < 14 {
                                vm.quad_dec2(hit, y_top15, mcx_pad, z);
                            } else {
                                vm.cdec_clean(hit, y_top15, &c_anc_all[..14]);
                            }
                        }
                    }
                    vm.ctr_xor_step(hit, &ctr_lo4, k);
                    if use_qsp {
                        let p = c_anc[c_anc.len() - 2];
                        let e = c_anc[c_anc.len() - 1];
                        if j == 0 {
                            vm.ccx(a_hi42[0], v_hi42[0], p);
                            vm.ccx(y_hi42[0], v_hi42[0], e);
                            vm.cx(e, v_hi42[0]);
                            vm.cx(p, v_hi42[0]);
                            vm.ccx(a_hi42[0], y_hi42[0], v_hi42[0]);
                            vm.cx(p, a_hi42[0]);
                        }
                        let (cy, cv) = if j & 1 == 0 { (e, p) } else { (v_hi42[0], a_hi42[0]) };
                        vm.scan_pair_top(&y_hi42[1..], &v_hi42[1..], &a_hi42[1..], cy, cv, false, j, m_in);
                        vm.cx(cv, cy);
                        if j + 1 == m_in {
                            vm.cx(p, a_hi42[0]);
                            vm.ccx(a_hi42[0], y_hi42[0], v_hi42[0]);
                            vm.cx(p, v_hi42[0]);
                            vm.cx(e, v_hi42[0]);
                            vm.ccx(y_hi42[0], v_hi42[0], e);
                            vm.ccx(a_hi42[0], v_hi42[0], p);
                        }
                    } else {
                        vm.rolling_v4(y_hi42, v_hi42, a_hi42, c_anc, j, m_in, force_joint);
                    }
                }
                if force_stable {
                    vm.stable_end(&y_reg, &v_reg, a_lo38, a_hi42, c_anc_all, z);
                } else if force_joint {
                    vm.scan_joint_end(&y_reg, &v_reg, a_lo38, a_hi42, sh_m, 4, c_anc_all, z);
                } else {
                    vm.reload_y_pair(&y_reg, v_lo38, a_lo38, sh_m, c_anc_all, &pad_d, z);
                    vm.add(a_lo38, &v_reg[sh_m..sh_m + 38], z, -1, -1);
                }
            }
            if force_stable {
                vm.stable_start(v_lo38, a_lo38, c_anc_all[0], true);
            }
        }
        report_bench(label, 256, &rows);
    };

    bench_f18("F18_m64_c23_nojoint(prodQ620)", clean23, 64, false, false, false);
    bench_f18("F18_m64_c22_nojoint(Q618)", clean22, 64, false, false, false);
    bench_f18("F18_m32_c24_joint+stable", &clean24, 32, true, true, false);
    bench_f18("F18_m64_c23_JOINT_v4", clean23, 64, true, false, false);
    bench_f18("F18_m64_c22_quad_step_pair", clean22, 64, false, false, true);

    // 2C. E5 inner loop variants (256 steps)
    let bench_e5 = |label: &str, c_anc_all: &[u16], m_in: usize, force_joint: bool| {
        let n_blk = 256 / m_in;
        let sh_m = if m_in == 32 { 5 } else { 6 };
        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for g in 0..n_blk {
                for j in 0..m_in {
                    let k = g * m_in + j;
                    let used = if force_joint && j > 0 && j + 1 < m_in { c_anc_all.len() } else { 11 };
                    let mcx_pad = if j != 0 { &c_anc_all[..c_anc_all.len() - used] } else { c_anc_all };
                    let count = (k & 31) == 31;
                    if count && mcx_pad.len() >= 4 {
                        vm.hit_dec(top32, 15, hit, z, mcx_pad, sb_bit);
                    } else {
                        vm.mcx_clean_hybrid(top32, hit, z, &[], mcx_pad, sb_bit);
                        if count {
                            if mcx_pad.len() >= 11 {
                                vm.quad_dec2(hit, y_top15, mcx_pad, z);
                            } else {
                                vm.quad_dec2(hit, &y_top15[..6], &c_anc_all[..4], z);
                            }
                        }
                    }
                    vm.ctr_xor_step(hit, &ctr_lo5, k);
                    vm.rolling_v3(y_hi42, v_hi42, a_hi42, c_anc_all, j, m_in, force_joint, z);
                }
                if force_joint {
                    vm.scan_joint_end(&y_reg, &v_reg, a_lo38, a_hi42, sh_m, 3, c_anc_all, z);
                } else {
                    vm.reload_y_pair(&y_reg, v_lo38, a_lo38, sh_m, c_anc_all, &pad_d, z);
                    vm.add(a_lo38, &v_reg[sh_m..sh_m + 38], z, -1, -1);
                }
            }
        }
        report_bench(label, 256, &rows);
    };

    bench_e5("E5_m64_c19_nojoint(prodQ620)", clean19, 64, false);
    bench_e5("E5_m64_c18_nojoint(Q618)", clean18, 64, false);
    bench_e5("E5_m64_c17_nojoint", clean17, 64, false);
    bench_e5("E5_m32_c19_joint", clean19, 32, true);
    bench_e5("E5_m64_c19_JOINT_v3", clean19, 64, true);

    eprintln!("\n================ PART 3: ATOMIC PRIMITIVE FINAL COSTS (256 REPS) ================");
    for &s_ccx in &[0usize, 8, 16, 20, 24, 30] {
        let mut rows = Vec::new();
        let anc: Vec<u16> = (540..540 + s_ccx as u16).collect();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _ in 0..256 {
                vm.mcx_clean_hybrid(top32, hit, z, &[], &anc, sb_bit);
                // Prevent identical adjacent MCX cancellation across reps by toggling one dummy wire on hit
                vm.cx(hit, ctr_lo5[0]);
            }
        }
        report_bench(&format!("mcx_clean_ccx(k=32, s={s_ccx})"), 256, &rows);
    }
    for &s_hmr in &[8usize, 16, 24, 30] {
        let mut rows = Vec::new();
        let anc: Vec<u16> = (540..540 + s_hmr as u16).collect();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _ in 0..256 {
                vm.mcx_clean_hybrid(top32, hit, z, &anc, &[], sb_bit);
                vm.cx(hit, ctr_lo5[0]);
            }
        }
        report_bench(&format!("mcx_clean_hmr(k=32, s={s_hmr})"), 256, &rows);
    }
    // Isolated rolling_v4(42, m=64) vs scan_pair_top(38) vs Cuccaro add(38)x2
    {
        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _g in 0..4 {
                for j in 0..64 {
                    vm.rolling_v4(y_hi42, v_hi42, a_hi42, clean23, j, 64, false);
                }
            }
        }
        report_bench("rolling_v4_only(b42,m64,nojoint)", 256, &rows);
    }
    {
        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _g in 0..4 {
                for j in 0..64 {
                    vm.rolling_v4(y_hi42, v_hi42, a_hi42, clean23, j, 64, true);
                }
            }
        }
        report_bench("rolling_v4_only(b42,m64,JOINT)", 256, &rows);
    }
    {
        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _g in 0..4 {
                for j in 0..64 {
                    vm.rolling_v3(y_hi42, v_hi42, a_hi42, clean19, j, 64, false, z);
                }
            }
        }
        report_bench("rolling_v3_only(b42,m64,nojoint)", 256, &rows);
    }
    {
        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _g in 0..4 {
                for j in 0..64 {
                    vm.scan_pair_top(&y_hi42[4..], &v_hi42[4..], &a_hi42[4..], z, clean23[0], false, j, 64);
                }
            }
        }
        report_bench("scan_pair_top_only(n=38,m64)", 256, &rows);
    }
    {
        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            for _ in 0..256 {
                vm.add(&v_hi42[4..], &y_hi42[4..], z, -1, -1);
                vm.add(&a_hi42[4..], &v_hi42[4..], z, -1, -1);
            }
        }
        report_bench("cuccaro_add_x2_only(n=38)", 256, &rows);
    }

    eprintln!("\n[DONE] scan_lab_step2_profile total elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_scan_lab_part4_new_levers_final() {
    use super::scan_compress_lab::{
        emit_scanb_fold125_df1_core, reload_block_asym_dv2, scan_step_asym, LabVm,
    };
    let t0 = Instant::now();
    eprintln!("\n================ PART 4: NEW CERTIFIED LEVERS THROUGH EXACT FINAL PIPELINE ================");

    // 4A. LEVER_SCANB_FOLD125 (`nv = 125`, 1 outer block `d_add_df1`, w_dg in {46, 44})
    for &out_w in &[46usize, 44usize] {
        let nv = 125usize;
        let s_w = 127 + out_w;
        let v_lanes: Vec<u16> = (0..nv as u16).collect();
        let s_dg: Vec<u16> = (nv as u16..(nv + s_w) as u16).collect();
        let d_reg: Vec<u16> = ((nv + s_w) as u16..(nv + s_w + out_w) as u16).collect();
        let sig: u16 = (nv + s_w + out_w) as u16;
        let mut pad_s: Vec<u16> = Vec::with_capacity(s_w + 1);
        for &q in &d_reg { pad_s.push(q); }
        let mut next_q = sig + 1;
        while pad_s.len() < s_w + 1 {
            pad_s.push(next_q);
            next_q += 1;
        }
        let pad_d: Vec<u16> = (0..72).map(|i| pad_s[out_w + i]).collect();
        let z: u16 = 520;
        assert!(next_q <= 512, "dirty regs fit in 0..512 (next_q={next_q})");
        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = LabVm::new(&mut cb);
            emit_scanb_fold125_df1_core(&mut vm, &d_reg, &s_dg, &v_lanes, sig, &pad_s, &pad_d, z, false);
        }
        let st = run_exact_final_pipeline(&rows);
        eprintln!(
            "  SCANB_FOLD125(w_dg={out_w},1blk)     | raw={:6} (ccx={:5}) | post={:6} | FINAL={:6} (ccx={:5} cx={:5} x={:4}) | 1152blk={:.2}M FINAL (ratio={:.3}x)",
            st.raw_ops, st.raw_ccx, st.post_ops, st.final_ops, st.final_ccx, st.final_cx, st.final_x,
            st.final_ops as f64 * 1152.0 / 1e6,
            st.final_ops as f64 / st.raw_ops.max(1) as f64,
        );
    }

    // 4B. LEVER_SCAN_ASYM_BY_BV (`256` steps, EXACT production `mcx_clean_hybrid` + `hit_dec` + `ctr_xor_step` + `reload_block_asym_dv2` under Q=618 wire budgets!)
    let y_reg: Vec<u16> = (0..80).collect();
    let v_reg: Vec<u16> = (80..160).collect();
    let a_reg: Vec<u16> = (160..240).collect();
    let pad_d: Vec<u16> = (240..340).collect();
    let ctr_lo4: Vec<u16> = (340..344).collect();
    let ctr_lo5: Vec<u16> = (340..345).collect();
    let z: u16 = 512;
    let hit: u16 = 513;
    let clean22: Vec<u16> = (514..536).collect();
    let clean18: Vec<u16> = (514..532).collect();
    let sb_bit: u16 = 62_550;
    let top32 = &y_reg[48..80];
    let top30 = &y_reg[50..80];
    let y_top15 = &y_reg[65..80];

    let bench_asym = |label: &str, c_anc: &[u16], ctr: &[u16], top: &[u16], m_in: usize, by: usize, bv: usize, signed: bool| {
        let n_blk = 256 / m_in;
        let sh_m = m_in.trailing_zeros() as usize;
        let sh_y = 80 - by;
        let sh_v = 80 - bv;
        let y_hi = &y_reg[sh_y..80];
        let v_hi = &v_reg[sh_v..80];
        let a_hi = &a_reg[sh_v..80];
        let p = c_anc[c_anc.len() - 1];
        let mcx_pad = &c_anc[..c_anc.len() - 1];
        let mut rows = Vec::new();
        for g in 0..n_blk {
            for j in 0..m_in {
                let k = g * m_in + j;
                {
                    let mut cb = |r| rows.push(r);
                    let mut vm = Vm::new(&mut cb, 0);
                    let count = (k & 31) == 31;
                    if count && top.len() == 32 && mcx_pad.len() >= 4 {
                        vm.hit_dec(top, 15, hit, z, mcx_pad, sb_bit);
                    } else {
                        vm.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, sb_bit);
                        if count {
                            if mcx_pad.len() < 14 {
                                vm.quad_dec2(hit, y_top15, mcx_pad, z);
                            } else {
                                vm.cdec_clean(hit, y_top15, &c_anc[..14]);
                            }
                        }
                    }
                    vm.ctr_xor_step(hit, ctr, k);
                }
                {
                    let mut cb = |r| rows.push(r);
                    let mut lvm = LabVm::new(&mut cb);
                    scan_step_asym(&mut lvm, y_hi, v_hi, a_hi, z, p, j, m_in);
                }
            }
            {
                let mut cb = |r| rows.push(r);
                let mut lvm = LabVm::new(&mut cb);
                reload_block_asym_dv2(&mut lvm, &y_reg, &v_reg, &a_reg, bv, sh_m, c_anc, &pad_d, z, signed);
            }
        }
        report_bench(label, 256, &rows);
    };

    bench_asym("ASYM_F18_m64_By39_Bv41_c22_unsgn", &clean22, &ctr_lo4, top32, 64, 39, 41, false);
    bench_asym("ASYM_F18_m64_By39_Bv41_c22_SGN", &clean22, &ctr_lo4, top32, 64, 39, 41, true);
    bench_asym("ASYM_F18_m32_By38_Bv40_c22_unsgn", &clean22, &ctr_lo4, top32, 32, 38, 40, false);
    bench_asym("ASYM_F18_m32_By38_Bv40_c22_SGN", &clean22, &ctr_lo4, top32, 32, 38, 40, true);
    bench_asym("ASYM_E5_m64_By39_Bv41_c18_unsgn", &clean18, &ctr_lo5, top32, 64, 39, 41, false);
    bench_asym("ASYM_E5_m64_By39_Bv41_c18_SGN", &clean18, &ctr_lo5, top32, 64, 39, 41, true);
    bench_asym("ASYM_ScanB_m64_By38_Bv40_t30_c22", &clean22, &ctr_lo4, top30, 64, 38, 40, false);

    eprintln!("\n[DONE] scan_lab_part4_new_levers_final elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

// ============================================================================
// PART 5 (OPTION A): FULL END-TO-END REAL-SECP256K1 4,096-SHOT CERT + FINAL RECEIPTS
//   - ScanB_620 LEVER_SCANB_FOLD125 (`w_dg=46` & `w_dg=44`, 630blk & 1152blk)
//   - F18_620   LEVER_SCAN_ASYM_BY_BV (`By=40 Bv=42 unsgn+Yctr` & `By=39 Bv=41 SGN+Yctr` vs Stock & Pillar A3 QSP)
//   - E5_620    LEVER_SCAN_ASYM_BY_BV (`By=40 Bv=42 unsgn+Yctr` & `By=39 Bv=41 SGN+Yctr` vs Stock & Pillar A3 QSP)
// ============================================================================

fn run_exact_final_pipeline_stream(emit: impl FnOnce(&mut dyn FnMut(Row))) -> FinalStats {
    run_exact_final_pipeline_stream_w(TARGET_WIDTH_620, emit)
}

fn run_exact_final_pipeline_stream_w(width: usize, emit: impl FnOnce(&mut dyn FnMut(Row))) -> FinalStats {
    let pp = Q623PostCfg::PURE_NCT;
    post_pass::set_pp_ops_flags(true, true, true, !pp.peep_expand, true, !pp.join_merge, false);
    post_pass::ENABLE_CLEAN_STAGE.store(3, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_MBU_CAP.store(pp.row_a_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_CLEARS_FIRST.store(true, Ordering::Relaxed);
    crate::point_add::row_a_post::ROW_A_LOAN_CAP.store(pp.row_a_loan_cap, Ordering::Relaxed);
    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(!pp.join_merge, Ordering::Relaxed);

    let cfg = StreamPostConfig {
        max_width: width,
        cut_lo: 10_000_000,
        cut_hi: 12_000_000,
        threads: 3,
        run_pre_peephole: true,
        tight_chunk_width: true,
        log: false,
        ..StreamPostConfig::default()
    };

    let (raw_ops, raw_ccx, post_ops, final_ops, final_ccx, final_cx, final_x, final_hmr, final_other) =
        std::thread::scope(|sc| {
            let (tx_alg, rx_alg) = mpsc::sync_channel::<Vec<Row>>(8);
            let (tx_rowa, rx_rowa) = mpsc::sync_channel::<Vec<Row>>(8);
            let (tx_tail, rx_tail) = mpsc::sync_channel::<Vec<Row>>(8);

            let h_alg = std::thread::Builder::new()
                .stack_size(16 << 20)
                .spawn_scoped(sc, move || {
                    let mut alg = AlgebraSink::new(width, |rs: &[Row]| {
                        if !rs.is_empty() {
                            tx_rowa.send(rs.to_vec()).unwrap();
                        }
                    });
                    while let Ok(chunk) = rx_alg.recv() {
                        alg.push_slice(&chunk);
                    }
                    let _ = alg.finish();
                    drop(tx_rowa);
                })
                .unwrap();

            let h_rowa = std::thread::Builder::new()
                .stack_size(16 << 20)
                .spawn_scoped(sc, move || {
                    let _ = crate::point_add::row_a_post::run_pipelined(rx_rowa, width, |rs: &[Row]| {
                        if !rs.is_empty() {
                            tx_tail.send(rs.to_vec()).unwrap();
                        }
                    });
                    drop(tx_tail);
                })
                .unwrap();

            let h_tail = std::thread::Builder::new()
                .stack_size(16 << 20)
                .spawn_scoped(sc, move || {
                    let (mut f_ops, mut f_ccx, mut f_cx, mut f_x, mut f_hmr, mut f_oth) =
                        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
                    {
                        let hmr_kind = crate::point_add::row_to_op([12, 0, 0, super::NONE]).kind;
                        let mut fold = crate::point_add::row_a_post::almond_post::OpFoldSink::new_q622_ops_first(
                            |op: &crate::circuit::Op| {
                                use crate::circuit::OperationType::*;
                                f_ops += 1;
                                if op.kind == hmr_kind {
                                    f_hmr += 1;
                                } else {
                                    match op.kind {
                                        CCX | CCZ => f_ccx += 1,
                                        CX | CZ => f_cx += 1,
                                        X | Z => f_x += 1,
                                        _ => f_oth += 1,
                                    }
                                }
                            },
                        );
                        {
                            let mut wc = post_pass::WholeCleanupSink::new(
                                width,
                                post_pass::WHOLE_CLEANUP_SCRATCH,
                                pp.whole_cln_cap,
                                |rs: &[Row]| fold.push_rows(rs),
                            );
                            let mut tail_sink = TailSchnSwpSink::new_default(|rs: &[Row]| wc.push_slice(rs));
                            while let Ok(chunk) = rx_tail.recv() {
                                tail_sink.push_slice(&chunk);
                            }
                            let _ = tail_sink.finish();
                            let _ = wc.finish();
                        }
                        let _ = fold.finish();
                    }
                    (f_ops, f_ccx, f_cx, f_x, f_hmr, f_oth)
                })
                .unwrap();

            let mut sp = StreamPostPass::new(cfg, |chunk: &[Row]| {
                if !chunk.is_empty() {
                    tx_alg.send(chunk.to_vec()).unwrap();
                }
            });
            sp.set_piece_width_cap(width);
            for q in 0..512u16 {
                sp.push_row([2, 0, q, super::NONE]);
            }
            sp.push_row([15, 768, super::NONE, super::NONE]);
            sp.enter_body_scope();
            let mut r_ops = 0u64;
            let mut r_ccx = 0u64;
            emit(&mut |r: Row| {
                r_ops += 1;
                if r[0] == 13 {
                    r_ccx += 1;
                }
                sp.push_row(r);
            });
            sp.enter_finish_scope();
            sp.push_row([16, super::NONE, super::NONE, super::NONE]);
            let st = sp.finish();
            drop(tx_alg);

            h_alg.join().unwrap();
            h_rowa.join().unwrap();
            let (f_ops, f_ccx, f_cx, f_x, f_hmr, f_oth) = h_tail.join().unwrap();
            let ovh = 514u64;
            (
                r_ops,
                r_ccx,
                (st.post_ops as u64).saturating_sub(ovh),
                f_ops.saturating_sub(ovh),
                f_ccx,
                f_cx,
                f_x,
                f_hmr,
                f_oth.saturating_sub(ovh),
            )
        });

    crate::point_add::row_a_post::cleanup::OPS_NO_JOIN_MERGE.store(false, Ordering::Relaxed);
    post_pass::set_pp_ops_clean(false);
    post_pass::ENABLE_CLEAN_STAGE.store(1, Ordering::Relaxed);

    FinalStats {
        raw_ops,
        raw_ccx,
        post_ops,
        final_ops,
        final_ccx,
        final_cx,
        final_x,
        final_hmr,
        final_other,
    }
}

mod opta_helpers {
    use super::super::{row_to_op, Row};
    use crate::sim::{SimExecState, Simulator};
    use crate::weierstrass_elliptic_curve::WeierstrassEllipticCurve;
    use alloy_primitives::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };

    pub fn secp_curve() -> WeierstrassEllipticCurve {
        WeierstrassEllipticCurve {
            modulus: U256::from_str_radix(
                "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F",
                16,
            )
            .unwrap(),
            a: U256::ZERO,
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

    pub fn mod_sub(a: U256, b: U256, p: U256) -> U256 {
        a.add_mod(p - b, p)
    }

    pub fn mod_inv(a: U256, p: U256) -> U256 {
        let mut r = U256::from(1);
        let mut base = a;
        let mut e = p - U256::from(2);
        while !e.is_zero() {
            if e.bit(0) {
                r = r.mul_mod(base, p);
            }
            base = base.mul_mod(base, p);
            e >>= 1;
        }
        r
    }

    /// Asym-(124, 132) half-GCD for `Q = 618`: returns `(r, |v|, sig)` with `r < 2^132`, `|v| < 2^124`,
    /// `(-1)^sig * v * x == r (mod p)`.
    pub fn half_gcd_asym124(x: U256, p: U256) -> Option<(U256, U256, bool)> {
        let lim_r = U256::from(1) << 132;
        let lim_v = U256::from(1) << 124;
        let (mut r0, mut r1) = (p, x % p);
        let (mut t0, mut t0n) = (U256::ZERO, false);
        let (mut t1, mut t1n) = (U256::from(1), false);
        while r1 >= lim_r {
            let q = r0 / r1;
            let r2 = r0 - q * r1;
            let (nt, ntn) = if t0n == t1n {
                let qt = q * t1;
                if t0 >= qt { (t0 - qt, t0n) } else { (qt - t0, !t0n) }
            } else {
                (t0 + q * t1, t0n)
            };
            r0 = r1; r1 = r2; t0 = t1; t0n = t1n; t1 = nt; t1n = ntn;
        }
        if t1 >= lim_v || r1 >= lim_r { None } else { Some((r1, t1, t1n)) }
    }

    pub fn gen_real_batches_asym124(n_batches: usize, seed: &[u8]) -> Vec<RealEcBatch> {
        let curve = secp_curve();
        let p = curve.modulus;
        let mut xof = xof_seeded(seed);
        let rand_pt = |xof: &mut sha3::Shake256Reader| -> (U256, U256) {
            loop {
                let mut buf = [0u8; 32];
                xof.read(&mut buf);
                let k = U256::from_le_bytes(buf) % curve.order;
                if !k.is_zero() {
                    return curve.mul(curve.gx, curve.gy, k);
                }
            }
        };
        let mut p1 = rand_pt(&mut xof);
        let mut p2 = rand_pt(&mut xof);
        let step1 = rand_pt(&mut xof);
        let step2 = rand_pt(&mut xof);
        let mut out = Vec::with_capacity(n_batches);
        for _ in 0..n_batches {
            let mut bt = RealEcBatch {
                a: [U256::ZERO; 64], b: [U256::ZERO; 64],
                x1: [U256::ZERO; 64], y1: [U256::ZERO; 64],
                r1: [U256::ZERO; 64], v1: [U256::ZERO; 64], sig1: [false; 64],
                r3: [U256::ZERO; 64], v3: [U256::ZERO; 64], sig3: [false; 64],
                lam: [U256::ZERO; 64], y10: [U256::ZERO; 64],
            };
            let mut s = 0usize;
            while s < 64 {
                p1 = curve.add(p1.0, p1.1, step1.0, step1.1);
                p2 = curve.add(p2.0, p2.1, step2.0, step2.1);
                if p1.0 == p2.0 { continue; }
                let u1 = mod_sub(p1.0, p2.0, p);
                let Some((r1, v1, sig1)) = half_gcd_asym124(u1, p) else { continue; };
                bt.x1[s] = p1.0; bt.y1[s] = p1.1;
                bt.a[s] = p2.0;  bt.b[s] = p2.1;
                bt.r1[s] = r1;   bt.v1[s] = v1;   bt.sig1[s] = sig1;
                s += 1;
            }
            out.push(bt);
        }
        out
    }

    /// Asym-(125, 131) half-GCD: returns `(r, |v|, sig)` with `r < 2^131`, `(-1)^sig * v * x == r (mod p)`.
    pub fn half_gcd_asym125(x: U256, p: U256) -> Option<(U256, U256, bool)> {
        let lim_r = U256::from(1) << 131;
        let lim_v = U256::from(1) << 125;
        let (mut r0, mut r1) = (p, x % p);
        let (mut t0, mut t0n) = (U256::ZERO, false);
        let (mut t1, mut t1n) = (U256::from(1), false);
        while r1 >= lim_r {
            let q = r0 / r1;
            let r2 = r0 - q * r1;
            let (nt, ntn) = if t0n == t1n {
                let qt = q * t1;
                if t0 >= qt {
                    (t0 - qt, t0n)
                } else {
                    (qt - t0, !t0n)
                }
            } else {
                (t0 + q * t1, t0n)
            };
            r0 = r1;
            r1 = r2;
            t0 = t1;
            t0n = t1n;
            t1 = nt;
            t1n = ntn;
        }
        if t1 >= lim_v || r1 >= lim_r {
            None
        } else {
            Some((r1, t1, t1n))
        }
    }

    pub fn xof_seeded(tag: &[u8]) -> sha3::Shake256Reader {
        let mut h = Shake256::default();
        h.update(tag);
        h.finalize_xof()
    }

    pub fn sim_rows<R: XofReader>(s: &mut Simulator<'_, R>, st: &mut SimExecState, rows: &[Row]) {
        let mut buf = Vec::with_capacity(65_536);
        for chunk in rows.chunks(65_536) {
            buf.clear();
            for &r in chunk {
                buf.push(row_to_op(r));
            }
            s.apply_chunk(st, buf.iter());
        }
    }

    pub fn pack_u256(vals: &[U256; 64], lanes: &[u16], dst: &mut [u64]) {
        for (bi, &q) in lanes.iter().enumerate() {
            let mut w = 0u64;
            for s in 0..64 {
                if vals[s].bit(bi) {
                    w |= 1u64 << s;
                }
            }
            dst[q as usize] = w;
        }
    }

    pub fn unpack_u256(lanes: &[u16], src: &[u64]) -> [U256; 64] {
        let mut out = [U256::ZERO; 64];
        for s in 0..64 {
            let mut v = U256::ZERO;
            for (bi, &q) in lanes.iter().enumerate() {
                if (src[q as usize] >> s) & 1 != 0 {
                    v.set_bit(bi, true);
                }
            }
            out[s] = v;
        }
        out
    }

    #[derive(Clone)]
    pub struct RealEcBatch {
        pub x1: [U256; 64],
        pub y1: [U256; 64],
        pub a: [U256; 64],
        pub b: [U256; 64],
        pub lam: [U256; 64],
        pub r1: [U256; 64],
        pub v1: [U256; 64],
        pub sig1: [bool; 64],
        pub r3: [U256; 64],
        pub v3: [U256; 64],
        pub sig3: [bool; 64],
        pub y10: [U256; 64],
    }

    pub fn gen_real_batches(n_batches: usize, seed: &[u8]) -> Vec<RealEcBatch> {
        let curve = secp_curve();
        let p = curve.modulus;
        let mut xof = xof_seeded(seed);
        let rand_pt = |xof: &mut sha3::Shake256Reader| -> (U256, U256) {
            loop {
                let mut buf = [0u8; 32];
                xof.read(&mut buf);
                let k = U256::from_le_bytes(buf) % curve.order;
                if !k.is_zero() {
                    return curve.mul(curve.gx, curve.gy, k);
                }
            }
        };
        let mut p1 = rand_pt(&mut xof);
        let mut p2 = rand_pt(&mut xof);
        let step1 = rand_pt(&mut xof);
        let step2 = rand_pt(&mut xof);

        let mut batches = Vec::with_capacity(n_batches);
        for _ in 0..n_batches {
            let mut bt = RealEcBatch {
                x1: [U256::ZERO; 64],
                y1: [U256::ZERO; 64],
                a: [U256::ZERO; 64],
                b: [U256::ZERO; 64],
                lam: [U256::ZERO; 64],
                r1: [U256::ZERO; 64],
                v1: [U256::ZERO; 64],
                sig1: [false; 64],
                r3: [U256::ZERO; 64],
                v3: [U256::ZERO; 64],
                sig3: [false; 64],
                y10: [U256::ZERO; 64],
            };
            let mut s = 0usize;
            while s < 64 {
                p1 = curve.add(p1.0, p1.1, step1.0, step1.1);
                p2 = curve.add(p2.0, p2.1, step2.0, step2.1);
                if p1.0 == p2.0 {
                    continue;
                }
                let p3 = curve.add(p1.0, p1.1, p2.0, p2.1);
                let u1 = mod_sub(p1.0, p2.0, p);
                let dy = mod_sub(p1.1, p2.1, p);
                let lam = dy.mul_mod(mod_inv(u1, p), p);
                let u3 = mod_sub(p3.0, p2.0, p);
                let (Some((r1, v1, sig1)), Some((r3, v3, sig3))) =
                    (half_gcd_asym125(u1, p), half_gcd_asym125(u3, p))
                else {
                    continue;
                };
                bt.x1[s] = p1.0;
                bt.y1[s] = p1.1;
                bt.a[s] = p2.0;
                bt.b[s] = p2.1;
                bt.lam[s] = lam;
                bt.r1[s] = r1;
                bt.v1[s] = v1;
                bt.sig1[s] = sig1;
                bt.r3[s] = r3;
                bt.v3[s] = v3;
                bt.sig3[s] = sig3;
                bt.y10[s] = lam.mul_mod(r3, p);
                s += 1;
            }
            batches.push(bt);
        }
        batches
    }
}

#[test]
fn test_opta_scanb_620_fold125_4096_and_final() {
    use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
    use super::cuts_walkscans_e19::{emit_b_620_630blk, emit_b_620_hybrid, DEV_SCANB_FOLD125_MODE};
    use super::scan_compress_lab::DEV_SCANB_FOLD125_BREAK;
    use super::walkpair_k5::W1_ENTRY_HMR_E18_620;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    eprintln!("\n================ OPTION A1: ScanB_620 LEVER_SCANB_FOLD125 (FULL FINAL + 4,096-SHOT REAL EC) ================");
    const Z_1152: [(usize, usize); 6] = [(256, 200), (256, 176), (192, 100), (192, 100), (128, 0), (128, 0)];
    // Exact 1,152-block schedule summing to 2^17 = 131,072 half-steps:
    // 512*128 = 65536? No: 1152/2 = 576 half-blocks summing to 131,072:
    // 256 * 448 = 114,688; 128 * 128 = 16,384 -> 448 + 128 = 576 half-blocks = 1,152 blocks, sum = 131,072!
    let _ = Z_1152;
    const Z_1152_EXACT: [(usize, usize); 2] = [(256, 448), (128, 128)];

    // 1. Exact streaming RAW + FINAL counts across Stock (0), FOLD125 w_dg=46 (1), FOLD125 w_dg=44 (2)
    if std::env::var("OPTA_SKIP_SCANB_FINAL").ok().as_deref() != Some("1") {
        for &(label, mode, is_1152) in &[
            ("ScanB_620_630blk_STOCK(unfolded)", 0u8, false),
            ("ScanB_620_630blk_FOLD125(wdg=46)", 1u8, false),
            ("ScanB_620_630blk_FOLD125(wdg=44)", 2u8, false),
            ("ScanB_620_1152blk_STOCK(unfolded)", 0u8, true),
            ("ScanB_620_1152blk_FOLD125(wdg=46)", 1u8, true),
            ("ScanB_620_1152blk_FOLD125(wdg=44)", 2u8, true),
        ] {
            DEV_SCANB_FOLD125_MODE.store(mode, Ordering::Relaxed);
            DEV_SCANB_FOLD125_BREAK.store(0, Ordering::Relaxed);
            let st = run_exact_final_pipeline_stream(|out| {
                if is_1152 {
                    emit_b_620_hybrid(out, &Z_1152_EXACT, 64, 41, 576);
                } else {
                    emit_b_620_630blk(out);
                }
            });
            eprintln!(
                "  [M] {:<35} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M hmr={:4.2}M) | ratio={:.3}x",
                label,
                st.raw_ops as f64 / 1e6,
                st.raw_ccx as f64 / 1e6,
                st.post_ops as f64 / 1e6,
                st.final_ops as f64 / 1e6,
                st.final_ccx as f64 / 1e6,
                st.final_cx as f64 / 1e6,
                st.final_x as f64 / 1e6,
                st.final_hmr as f64 / 1e6,
                st.final_ops as f64 / st.raw_ops.max(1) as f64,
            );
        }
    }

    // 2. Real secp256k1 4,096-shot end-to-end cert (64 batches x 64 shots, 8 threads!)
    let batches = gen_real_batches(64, b"opta-scanb-620-4096-v1");
    let (mut p0_raw, _) = decode_patch0_and_patch15_626();
    transform_patch0_628(&mut p0_raw);
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let q0_131: Vec<u16> = (0..131).collect();
    let q494_619: Vec<u16> = (494..619).collect();
    let b_out: Vec<u16> = (238..256).collect();

    // Precompute exact Patch0 shifted `dy_s` for all 64 batches:
    let dy_s_batches: Vec<[alloy_primitives::U256; 64]> = batches
        .iter()
        .enumerate()
        .map(|(bi, bt)| {
            let mut sx = xof_seeded(format!("p0-{bi}").as_bytes());
            let mut sim = Simulator::new(620, 65536, &mut sx);
            pack_u256(&bt.a, &q0_256, &mut sim.bits);
            pack_u256(&bt.b, &q256_512, &mut sim.bits);
            pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
            pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &p0_raw);
            unpack_u256(&q256_512, &sim.qubits)
        })
        .collect();

    let eval_scanb_mode = |tag: &str, mode: u8, brk: u8, n_batches: usize, drop_zc: bool| -> (usize, usize, usize, usize) {
        DEV_SCANB_FOLD125_MODE.store(mode, Ordering::Relaxed);
        DEV_SCANB_FOLD125_BREAK.store(brk, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_b_620_630blk(&mut |r| rows.push(r));
        if drop_zc {
            let b0 = W1_ENTRY_HMR_E18_620[0].1;
            let pos = rows.iter().rposition(|&r| r == [7, 238, b0, NONE]).expect("Z_c row");
            rows.remove(pos);
        }
        let max_q = rows
            .iter()
            .filter_map(|&r| super::cuts::row_max_qubit(r))
            .max()
            .unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");

        let rows_ref = &rows[..];
        let b_ref = &batches[..n_batches];
        let dy_ref = &dy_s_batches[..n_batches];
        let n_thr = 4usize.min(n_batches).max(1);
        let chunk_sz = (n_batches + n_thr - 1) / n_thr;
        let totals = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(n_batches);
                if lo >= hi {
                    continue;
                }
                let q0_256 = &q0_256;
                let q256_512 = &q256_512;
                let q0_131 = &q0_131;
                let q494_619 = &q494_619;
                let b_out = &b_out;
                handles.push(sc.spawn(move || {
                    let (mut val_bad, mut anc_bad, mut ph_bad, mut cl_bad) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let dy_s = &dy_ref[bi];
                        let mut sx = xof_seeded(format!("scanb-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                        pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                        pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 {
                            if bt.sig1[s] {
                                sm |= 1u64 << s;
                            }
                        }
                        sim.qubits[619] = sm;
                        let mut hmr_prep = Vec::with_capacity(18);
                        for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 {
                                if dy_s[s].bit(238 + j) {
                                    m |= 1u64 << s;
                                }
                            }
                            sim.qubits[238 + j] = m;
                            hmr_prep.push([12, 238 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr_prep);
                        let snap_r = sim.qubits[0..131].to_vec();
                        let snap_y = sim.qubits[256..494].to_vec();
                        let snap_v = sim.qubits[494..620].to_vec();
                        sim_rows(&mut sim, &mut st, rows_ref);

                        let got_hi = unpack_u256(b_out, &sim.qubits);
                        let mut hit_mask = u64::MAX;
                        for s in 0..64 {
                            let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                            if got_hi[s] != exp_hi {
                                val_bad += 1;
                                hit_mask &= !(1u64 << s);
                            }
                        }
                        for (idx, q) in (0..131).enumerate() {
                            if ((sim.qubits[q] ^ snap_r[idx]) & hit_mask) != 0 { anc_bad += 1; }
                        }
                        for (idx, q) in (256..494).enumerate() {
                            if ((sim.qubits[q] ^ snap_y[idx]) & hit_mask) != 0 { anc_bad += 1; }
                        }
                        for (idx, q) in (494..620).enumerate() {
                            if ((sim.qubits[q] ^ snap_v[idx]) & hit_mask) != 0 { anc_bad += 1; }
                        }
                        for q in 131..238 {
                            if (sim.qubits[q] & hit_mask) != 0 {
                                anc_bad += 1;
                            }
                        }
                        ph_bad += (sim.phase & hit_mask).count_ones() as usize;
                        for b_id in 512..65536 {
                            if (14400..=17059).contains(&b_id) {
                                continue;
                            }
                            if (sim.bits[b_id] & hit_mask) != 0 {
                                cl_bad += 1;
                            }
                        }
                    }
                    (val_bad, anc_bad, ph_bad, cl_bad)
                }));
            }
            let mut tot = (0usize, 0usize, 0usize, 0usize);
            for h in handles {
                let r = h.join().unwrap();
                tot.0 += r.0;
                tot.1 += r.1;
                tot.2 += r.2;
                tot.3 += r.3;
            }
            tot
        });
        DEV_SCANB_FOLD125_BREAK.store(0, Ordering::Relaxed);
        eprintln!(
            "  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={:>3} cl_bad={} | max_q={}",
            tag, n_batches * 64, totals.0, totals.1, totals.2, totals.3, max_q
        );
        totals
    };

    let (v0, a0, p0, c0) = eval_scanb_mode("ScanB_620_STOCK(unfolded)", 0, 0, 64, false);
    let (v1, a1, p1, c1) = eval_scanb_mode("ScanB_620_FOLD125(wdg=46)", 1, 0, 64, false);
    let (v2, a2, p2, c2) = eval_scanb_mode("ScanB_620_FOLD125(wdg=44)", 2, 0, 64, false);
    assert_eq!((a0, p0, c0, a1, p1, c1, a2, p2, c2), (0, 0, 0, 0, 0, 0, 0, 0, 0), "ScanB hit-shot anc/ph/cl dirt!");
    assert!(v1 <= v0 + 2, "FOLD125 w_dg=46 val_bad ({v1}) regressed vs stock ({v0})!");
    eprintln!("  [CMP] ScanB_620 4096-shot LAM delta: stock={v0} -> wdg46={v1} ({:+}) | wdg44={v2} ({:+}) [0 anc/ph/cl dirt on all hit shots!]", v1 as isize - v0 as isize, v2 as isize - v0 as isize);

    let (vb, _, _, _) = eval_scanb_mode("NEG_CTRL_FOLD125_BREAK2", 1, 2, 1, false);
    assert!(vb > 0, "NEG_CTRL_FOLD125_BREAK2 was NOT caught!");
    let (_, _, pz, _) = eval_scanb_mode("NEG_CTRL_DROP_ZC_PHASE", 1, 0, 1, true);
    assert!(pz > 0, "NEG_CTRL_DROP_ZC_PHASE was NOT caught!");

    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    eprintln!("[DONE] test_opta_scanb_620_fold125_4096_and_final elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_opta_f18_620_asym_4096_and_final() {
    use super::bigscan_e1_fp17_626::set_m6b_tls_overrides;
    use super::bigscan_f18_626::{emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE};
    use super::scan_compress_lab::DEV_SCAN_ASYM_BREAK;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    eprintln!("\n================ OPTION A2: F18_620 LEVER_SCAN_ASYM_BY_BV (FULL FINAL + 4,096-SHOT REAL EC) ================");

    let emit_f18_mode = |mode: u8, m_in: usize, out: &mut dyn FnMut(Row)| {
        DEV_F18_ASYM_MODE.store(mode, Ordering::Relaxed);
        set_m6b_tls_overrides(131, 20);
        set_m6_f18_ctr_tls(4);
        emit_f18_620_ex(out, 40, 58, 13, m_in, 42, 32, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
        set_m6_f18_ctr_tls(0);
    };

    // 1. Exact full-scan streaming RAW + FINAL counts (`e = 20`, all 1,048,576 steps + RNS!)
    for &(label, mode, m_in) in &[
        ("F18_620_STOCK(rolling_v4,m64)", 0u8, 64usize),
        ("F18_620_QSP(PillarA3,B42,m64)", 4u8, 64usize),
        ("F18_620_ASYM(By40_Bv42_unsgn,m64)", 1u8, 64usize),
        ("F18_620_ASYM(By39_Bv41_SGN,m64)", 2u8, 64usize),
    ] {
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        let st = run_exact_final_pipeline_stream(|out| emit_f18_mode(mode, m_in, out));
        eprintln!(
            "  [M] {:<35} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M) | ratio={:.3}x",
            label,
            st.raw_ops as f64 / 1e6,
            st.raw_ccx as f64 / 1e6,
            st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6,
            st.final_ccx as f64 / 1e6,
            st.final_cx as f64 / 1e6,
            st.final_x as f64 / 1e6,
            st.final_ops as f64 / st.raw_ops.max(1) as f64,
        );
    }

    // 2. Full 4,096-shot real secp256k1 end-to-end simulation (`Mode 1`: By40 Bv42 unsgn AND `Mode 2`: By39 Bv41 SGN)
    let batches = gen_real_batches(64, b"opta-f18-620-4096-v1");
    let q0_131: Vec<u16> = (0..131).collect();
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let y_full: Vec<u16> = (258..514).collect();
    let p_lo: Vec<u16> = (514..619).collect(); // n_lo = 105
    let erase_bits = m6_erase_bits_f18(20);

    let eval_f18_mode = |tag: &str, mode: u8, brk: u8, n_batches: usize, drop_zc: bool| -> (usize, usize, usize, usize) {
        DEV_SCAN_ASYM_BREAK.store(brk, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_f18_mode(mode, 64, &mut |r| rows.push(r));
        if drop_zc {
            let b0 = erase_bits[0];
            let pos = rows.iter().rposition(|&r| r == [7, 131, b0, NONE]).expect("Z_c row");
            rows.remove(pos);
        }
        let max_q = rows
            .iter()
            .filter_map(|&r| super::cuts::row_max_qubit(r))
            .max()
            .unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");

        let rows_ref = &rows[..];
        let b_ref = &batches[..n_batches];
        let n_thr = 4usize.min(n_batches).max(1);
        let chunk_sz = (n_batches + n_thr - 1) / n_thr;
        let totals = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(n_batches);
                if lo >= hi {
                    continue;
                }
                let q0_131 = &q0_131;
                let q0_256 = &q0_256;
                let q256_512 = &q256_512;
                let y_full = &y_full;
                let p_lo = &p_lo;
                let erase_bits = &erase_bits;
                handles.push(sc.spawn(move || {
                    let (mut val_bad, mut anc_bad, mut ph_bad, mut cl_bad) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("f18-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                        pack_u256(&bt.lam, y_full, &mut sim.qubits);
                        pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 {
                            if bt.sig1[s] {
                                sm |= 1u64 << s;
                            }
                        }
                        sim.qubits[619] = sm;
                        let mut hmr_prep = Vec::with_capacity(20);
                        for (j, &b_id) in erase_bits.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 {
                                if bt.v1[s].bit(105 + j) {
                                    m |= 1u64 << s;
                                }
                            }
                            sim.qubits[131 + j] = m;
                            hmr_prep.push([12, 131 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr_prep);
                        sim_rows(&mut sim, &mut st, rows_ref);

                        let mut v_all = p_lo.clone();
                        v_all.extend(131..151u16);
                        let gv = unpack_u256(&v_all, &sim.qubits);
                        let gr = unpack_u256(q0_131, &sim.qubits);
                        let gl = unpack_u256(y_full, &sim.qubits);
                        let mut hit_mask = u64::MAX;
                        for s in 0..64 {
                            if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gl[s] != bt.lam[s] {
                                val_bad += 1;
                                hit_mask &= !(1u64 << s);
                            }
                        }
                        if ((sim.qubits[619] ^ sm) & hit_mask) != 0 {
                            anc_bad += 1;
                        }
                        for q in 151..258 {
                            if (sim.qubits[q] & hit_mask) != 0 {
                                anc_bad += 1;
                            }
                        }
                        ph_bad += (sim.phase & hit_mask).count_ones() as usize;
                        for b_id in 512..65536 {
                            if (sim.bits[b_id] & hit_mask) != 0 {
                                cl_bad += 1;
                            }
                        }
                    }
                    (val_bad, anc_bad, ph_bad, cl_bad)
                }));
            }
            let mut tot = (0usize, 0usize, 0usize, 0usize);
            for h in handles {
                let r = h.join().unwrap();
                tot.0 += r.0;
                tot.1 += r.1;
                tot.2 += r.2;
                tot.3 += r.3;
            }
            tot
        });
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        eprintln!(
            "  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={:>3} cl_bad={} | max_q={}",
            tag, n_batches * 64, totals.0, totals.1, totals.2, totals.3, max_q
        );
        totals
    };

    let (v1, a1, p1, c1) = eval_f18_mode("F18_620_ASYM(By40_Bv42_unsgn)", 1, 0, 64, false);
    assert_eq!((v1, a1, p1, c1), (0, 0, 0, 0), "F18 Mode 1 By40 Bv42 unsgn MUST be 0/4096!");

    let (v2, a2, p2, c2) = eval_f18_mode("F18_620_ASYM(By39_Bv41_SGN)", 2, 0, 64, false);
    assert_eq!((a2, p2, c2), (0, 0, 0), "F18 Mode 2 hit-shot anc/ph/cl dirt!");
    assert!(v2 <= 4, "F18 Mode 2 By39 Bv41 SGN unexpected tail v2={v2}!");

    let (vb, _, _, _) = eval_f18_mode("NEG_CTRL_F18_ASYM_BREAK1", 1, 1, 1, false);
    assert!(vb > 0, "NEG_CTRL_F18_ASYM_BREAK1 was NOT caught!");
    let (_, _, pz, _) = eval_f18_mode("NEG_CTRL_F18_DROP_ZC", 1, 0, 1, true);
    assert!(pz > 0, "NEG_CTRL_F18_DROP_ZC was NOT caught!");

    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    eprintln!("[DONE] test_opta_f18_620_asym_4096_and_final elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_opta_e5_620_asym_4096_and_final() {
    use super::bigscan_e1_fp17_626::set_m6b_tls_overrides;
    use super::bigscan_e5_626::{emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE};
    use super::scan_compress_lab::DEV_SCAN_ASYM_BREAK;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    eprintln!("\n================ OPTION A3: E5_620 LEVER_SCAN_ASYM_BY_BV (FULL FINAL + 4,096-SHOT REAL EC) ================");

    let emit_e5_mode = |mode: u8, m_in: usize, out: &mut dyn FnMut(Row)| {
        DEV_E5_ASYM_MODE.store(mode, Ordering::Relaxed);
        set_m6b_tls_overrides(131, 20);
        emit_e5_scan_dp_620_cfg(out, 40, 62, m_in, 42, 32, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
    };

    // 1. Exact full-scan streaming RAW + FINAL counts (`e = 20`, all 1,048,576 steps + RNS!)
    if std::env::var("OPTA_SKIP_E5_FINAL").ok().as_deref() != Some("1") {
        for &(label, mode, m_in) in &[
            ("E5_620_STOCK(rolling_v3,m64)", 0u8, 64usize),
            ("E5_620_QSP(PillarA3,B42,m64)", 4u8, 64usize),
            ("E5_620_ASYM(By40_Bv42_unsgn,m64)", 1u8, 64usize),
            ("E5_620_ASYM(By39_Bv41_SGN,m64)", 2u8, 64usize),
        ] {
            DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
            let st = run_exact_final_pipeline_stream(|out| emit_e5_mode(mode, m_in, out));
            eprintln!(
                "  [M] {:<35} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M) | ratio={:.3}x",
                label,
                st.raw_ops as f64 / 1e6,
                st.raw_ccx as f64 / 1e6,
                st.post_ops as f64 / 1e6,
                st.final_ops as f64 / 1e6,
                st.final_ccx as f64 / 1e6,
                st.final_cx as f64 / 1e6,
                st.final_x as f64 / 1e6,
                st.final_ops as f64 / st.raw_ops.max(1) as f64,
            );
        }
    }

    // 2. Full 4,096-shot real secp256k1 end-to-end simulation (`Mode 1`: By40 Bv42 unsgn AND `Mode 2`: By39 Bv41 SGN)
    let batches = gen_real_batches(64, b"opta-e5-620-4096-v1");
    let q0_131: Vec<u16> = (0..131).collect();
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let y_full: Vec<u16> = (258..514).collect();
    let p_lo: Vec<u16> = (514..619).collect(); // n_lo = 105
    let erase_bits = m6_erase_bits_e5(20);

    let eval_e5_mode = |tag: &str, mode: u8, brk: u8, n_batches: usize, drop_zc: bool| -> (usize, usize, usize, usize) {
        DEV_SCAN_ASYM_BREAK.store(brk, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_e5_mode(mode, 64, &mut |r| rows.push(r));
        if drop_zc {
            let b0 = erase_bits[0];
            let pos = rows.iter().rposition(|&r| r == [7, 131, b0, NONE]).expect("Z_c row");
            rows.remove(pos);
        }
        let max_q = rows
            .iter()
            .filter_map(|&r| super::cuts::row_max_qubit(r))
            .max()
            .unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");

        let rows_ref = &rows[..];
        let b_ref = &batches[..n_batches];
        let n_thr = 4usize.min(n_batches).max(1);
        let chunk_sz = (n_batches + n_thr - 1) / n_thr;
        let totals = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(n_batches);
                if lo >= hi {
                    continue;
                }
                let q0_131 = &q0_131;
                let q0_256 = &q0_256;
                let q256_512 = &q256_512;
                let y_full = &y_full;
                let p_lo = &p_lo;
                let erase_bits = &erase_bits;
                handles.push(sc.spawn(move || {
                    let (mut val_bad, mut anc_bad, mut ph_bad, mut cl_bad) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("e5-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                        pack_u256(&bt.y10, y_full, &mut sim.qubits);
                        pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 {
                            if bt.sig3[s] {
                                sm |= 1u64 << s;
                            }
                        }
                        sim.qubits[619] = sm;
                        let mut hmr_prep = Vec::with_capacity(20);
                        for (j, &b_id) in erase_bits.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 {
                                if bt.v3[s].bit(105 + j) {
                                    m |= 1u64 << s;
                                }
                            }
                            sim.qubits[131 + j] = m;
                            hmr_prep.push([12, 131 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr_prep);
                        sim_rows(&mut sim, &mut st, rows_ref);

                        let mut v_all = p_lo.clone();
                        v_all.extend(131..151u16);
                        let gv = unpack_u256(&v_all, &sim.qubits);
                        let gr = unpack_u256(q0_131, &sim.qubits);
                        let gy = unpack_u256(y_full, &sim.qubits);
                        let mut hit_mask = u64::MAX;
                        for s in 0..64 {
                            if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] {
                                val_bad += 1;
                                hit_mask &= !(1u64 << s);
                                if n_batches > 1 {
                                    eprintln!("    [MISS_ID {tag}] shot={} (batch={bi} lane={s}) v3_eq={} r3_eq={} y10_eq={}",
                                        bi * 64 + s, gv[s] == bt.v3[s], gr[s] == bt.r3[s], gy[s] == bt.y10[s]);
                                }
                            }
                        }
                        if ((sim.qubits[619] ^ sm) & hit_mask) != 0 {
                            anc_bad += 1;
                        }
                        for q in 151..258 {
                            if (sim.qubits[q] & hit_mask) != 0 {
                                anc_bad += 1;
                            }
                        }
                        ph_bad += (sim.phase & hit_mask).count_ones() as usize;
                        for b_id in 512..65536 {
                            if (sim.bits[b_id] & hit_mask) != 0 {
                                cl_bad += 1;
                            }
                        }
                    }
                    (val_bad, anc_bad, ph_bad, cl_bad)
                }));
            }
            let mut tot = (0usize, 0usize, 0usize, 0usize);
            for h in handles {
                let r = h.join().unwrap();
                tot.0 += r.0;
                tot.1 += r.1;
                tot.2 += r.2;
                tot.3 += r.3;
            }
            tot
        });
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        eprintln!(
            "  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={:>3} cl_bad={} | max_q={}",
            tag, n_batches * 64, totals.0, totals.1, totals.2, totals.3, max_q
        );
        totals
    };

    let (v0, a0, p0, c0) = eval_e5_mode("E5_620_STOCK(rolling_v3)", 0, 0, 64, false);
    assert_eq!((a0, p0, c0), (0, 0, 0), "E5 Stock hit-shot anc/ph/cl dirt!");

    let (v1, a1, p1, c1) = eval_e5_mode("E5_620_ASYM(By40_Bv42_unsgn)", 1, 0, 64, false);
    assert_eq!((a1, p1, c1), (0, 0, 0), "E5 Mode 1 hit-shot anc/ph/cl dirt!");
    assert!(v1 <= v0 + 1, "E5 Mode 1 By40 Bv42 unsgn regressed vs Stock (v1={v1} > v0={v0}+1)!");

    let (v2, a2, p2, c2) = eval_e5_mode("E5_620_ASYM(By39_Bv41_SGN)", 2, 0, 64, false);
    assert_eq!((a2, p2, c2), (0, 0, 0), "E5 Mode 2 hit-shot anc/ph/cl dirt!");
    assert!(v2 <= v0 + 6, "E5 Mode 2 By39 Bv41 SGN unexpected tail v2={v2} (stock v0={v0})!");
    eprintln!("  [CMP] E5_620 4096-shot paired LAM delta: stock={v0} -> Mode1(By40_Bv42)={v1} ({:+}) | Mode2(By39_Bv41_SGN)={v2} ({:+}) [0 anc/ph/cl dirt on all hit shots!]", v1 as isize - v0 as isize, v2 as isize - v0 as isize);

    let (vb, _, _, _) = eval_e5_mode("NEG_CTRL_E5_ASYM_BREAK1", 1, 1, 1, false);
    assert!(vb > 0, "NEG_CTRL_E5_ASYM_BREAK1 was NOT caught!");
    let (_, _, pz, _) = eval_e5_mode("NEG_CTRL_E5_DROP_ZC", 1, 0, 1, true);
    assert!(pz > 0, "NEG_CTRL_E5_DROP_ZC was NOT caught!");

    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    eprintln!("[DONE] test_opta_e5_620_asym_4096_and_final elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_optb_outer_setup_profile() {
    use super::bigscan_e1_fp17_626::{emit_e1_scan_d_620_ex, emit_fp17_620_ex, set_m6b_tls_overrides};
    use super::bigscan_f18_626::{emit_f18_620_ex, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE};

    eprintln!("\n================ OPTION B: EXACT PHASE-BY-PHASE OUTER-SETUP PROFILE ================");
    let count_raw = |f: &dyn Fn(&mut dyn FnMut(Row))| -> (u64, u64, u64, u64) {
        let (mut tot, mut ccx, mut cx, mut x) = (0u64, 0u64, 0u64, 0u64);
        f(&mut |r: Row| {
            tot += 1;
            match r[0] { 13 => ccx += 1, 8 => cx += 1, 6 => x += 1, _ => {} }
        });
        (tot, ccx, cx, x)
    };

    // 1. F18_620 exact phase-by-phase breakdown via M6B_STOP = 1..9 (at BOTH v_cl=58 [sp_v=25] AND v_cl=57 [sp_v=26]!)
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    for &(tag, v_cl) in &[("F18_620_v58(sp_v=25_CLIFF)", 58usize), ("F18_620_v57(sp_v=26_FAST)", 57usize)] {
        let mut prev = 0u64;
        let mut prev_ccx = 0u64;
        let labels = [
            "1:RNS_Y_fwd(85p)",
            "2:RNS_V_fwd(78p,sp_v+4)",
            "3:lam->A",
            "4:diag_V_fwd",
            "5:center_blk",
            "6:SWEEP(2^20_steps)",
            "7:4step_unwind",
            "8:REV(diagV+RNS_V+RNS_Y)",
            "9:cl_release+repay",
        ];
        eprintln!("--- {tag} ---");
        for (i, lbl) in labels.iter().enumerate() {
            let stop = i + 1;
            std::env::set_var("M6B_STOP", stop.to_string());
            let (tot, ccx, _, _) = count_raw(&|out| {
                set_m6b_tls_overrides(131, 20);
                set_m6_f18_ctr_tls(4);
                emit_f18_620_ex(out, 40, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
                set_m6b_tls_overrides(0, 0);
                set_m6_f18_ctr_tls(0);
            });
            let d = tot - prev;
            let dc = ccx - prev_ccx;
            eprintln!("  {:<26} | delta={:7.2}M raw ({:6.2}M ccx) | cum={:7.2}M", lbl, d as f64 / 1e6, dc as f64 / 1e6, tot as f64 / 1e6);
            prev = tot;
            prev_ccx = ccx;
        }
        std::env::remove_var("M6B_STOP");
    }

    // 2. Check Fp17_620 & E1_620 total raw (v_cl=56 vs v_cl=55 to see if they also have an sp_v cliff!)
    for &(tag, is_fp17, v_cl) in &[
        ("Fp17_620(y39,v56)", true, 56usize),
        ("Fp17_620(y39,v55)", true, 55usize),
        ("E1_620(y39,v56)", false, 56usize),
        ("E1_620(y39,v55)", false, 55usize),
    ] {
        let (tot, ccx, _, _) = count_raw(&|out| {
            set_m6b_tls_overrides(125, 17);
            if is_fp17 {
                emit_fp17_620_ex(out, true, 39, v_cl, 12, 41, 33, 0, 0, 0, 0);
            } else {
                emit_e1_scan_d_620_ex(out, true, 39, v_cl, 12, 40, 32, 0, 0, 0, 0);
            }
            set_m6b_tls_overrides(0, 0);
        });
        eprintln!("  [M] {:<22} | RAW={:7.2}M ({:6.2}M ccx)", tag, tot as f64 / 1e6, ccx as f64 / 1e6);
    }
}

#[test]
fn test_optb_f18_spv25_cert() {
    use super::bigscan_e1_fp17_626::set_m6b_tls_overrides;
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_SPV25_FAST,
    };
    use super::scan_compress_lab::DEV_SCAN_ASYM_BREAK;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    eprintln!("\n================ PATCH #4: F18_620 SPV25 REVERSE RNS_V CLIFF FIX (FULL FINAL + 4,096-SHOT REAL EC) ================");

    let emit_f18 = |spv_mode: u8, asym_mode: u8, out: &mut dyn FnMut(Row)| {
        DEV_F18_SPV25_FAST.store(spv_mode, Ordering::Relaxed);
        DEV_F18_ASYM_MODE.store(asym_mode, Ordering::Relaxed);
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        set_m6b_tls_overrides(131, 20);
        set_m6_f18_ctr_tls(4);
        emit_f18_620_ex(out, 40, 58, 13, 64, 42, 32, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
        set_m6_f18_ctr_tls(0);
    };

    // Stock (625.74M), ASYM1_NO_SPV25 (594.93M), and ASYM1+SPV25 (585.83M) already measured;
    // optionally skip FINAL when re-running paired 4,096-shot + break control!
    if std::env::var("OPTB_SKIP_F18_FINAL").ok().as_deref() != Some("1") {
        for &(label, spv_m, asym_m) in &[
            ("F18_620_ASYM1+SPV25(spv25=1,a=1)", 1u8, 1u8),
        ] {
            let st = run_exact_final_pipeline_stream(|out| emit_f18(spv_m, asym_m, out));
            eprintln!(
                "  [M] {:<38} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M) | ratio={:.3}x",
                label,
                st.raw_ops as f64 / 1e6,
                st.raw_ccx as f64 / 1e6,
                st.post_ops as f64 / 1e6,
                st.final_ops as f64 / 1e6,
                st.final_ccx as f64 / 1e6,
                st.final_cx as f64 / 1e6,
                st.final_x as f64 / 1e6,
                st.final_ops as f64 / st.raw_ops.max(1) as f64,
            );
        }
    }

    // 4,096-shot real secp256k1 cert on EXACT SAME SEED as M7A (`0/4096` at SPV25=0!) + break control (`DEV_F18_SPV25_FAST = 2`)
    let batches = gen_real_batches(64, b"opta-f18-620-4096-v1");
    let q0_131: Vec<u16> = (0..131).collect();
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let y_full: Vec<u16> = (258..514).collect();
    let p_lo: Vec<u16> = (514..619).collect();
    let erase_bits = m6_erase_bits_f18(20);

    let eval_spv = |tag: &str, spv_m: u8, asym_m: u8, n_batches: usize| -> (usize, usize, usize, usize) {
        let mut rows = Vec::new();
        emit_f18(spv_m, asym_m, &mut |r| rows.push(r));
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
        let rows_ref = &rows[..];
        let b_ref = &batches[..n_batches];
        let n_thr = 4usize.min(n_batches).max(1);
        let chunk_sz = (n_batches + n_thr - 1) / n_thr;
        let totals = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(n_batches);
                if lo >= hi { continue; }
                let (q0_131, q0_256, q256_512, y_full, p_lo, erase_bits) =
                    (&q0_131, &q0_256, &q256_512, &y_full, &p_lo, &erase_bits);
                handles.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("f18spv-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                        pack_u256(&bt.lam, y_full, &mut sim.qubits);
                        pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr_prep = Vec::with_capacity(20);
                        for (j, &b_id) in erase_bits.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                            sim.qubits[131 + j] = m;
                            hmr_prep.push([12, 131 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr_prep);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let mut v_all = p_lo.clone();
                        v_all.extend(131..151u16);
                        let gv = unpack_u256(&v_all, &sim.qubits);
                        let gr = unpack_u256(q0_131, &sim.qubits);
                        let gl = unpack_u256(y_full, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gl[s] != bt.lam[s] {
                                vb += 1;
                                hm &= !(1u64 << s);
                            }
                        }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0usize, 0usize, 0usize, 0usize);
            for h in handles {
                let r = h.join().unwrap();
                tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3;
            }
            tot
        });
        eprintln!(
            "  [CERT] {:<38} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={:>3} cl_bad={} | max_q={}",
            tag, n_batches * 64, totals.0, totals.1, totals.2, totals.3, max_q
        );
        totals
    };

    let (v1, a1, p1, c1) = eval_spv("F18_620_ASYM1+SPV25(4096)", 1, 1, 64);
    assert_eq!((v1, a1, p1, c1), (0, 0, 0, 0), "F18 ASYM1+SPV25 MUST be 0/4096!");

    let (vb, ab, _, _) = eval_spv("NEG_CTRL_F18_SPV25_BREAK2", 2, 1, 1);
    assert!(vb > 0 || ab > 0, "NEG_CTRL_F18_SPV25_BREAK2 was NOT caught!");

    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    eprintln!("[DONE] test_optb_f18_spv25_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_opta_scani_scanbp_cert() {
    use super::cuts_walkscans_e19::{
        emit_bp_620, emit_i_620, DEV_SCANBP_ASYM_MODE, DEV_SCANI_ASYM_MODE,
    };
    use super::scan_compress_lab::DEV_SCAN_ASYM_BREAK;
    use super::walkpair_k5::{W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    eprintln!("\n================ PATCH #5: ScanI_620 & ScanBp_620 LEVER_SCAN_ASYM_BY_BV (FULL FINAL + 4,096-SHOT REAL EC) ================");

    // 1. Exact full-scan streaming RAW + FINAL counts (`Stock`, `QSP`, `Mode 1`, `Mode 2`)
    for &(label, mode) in &[
        ("ScanI_620_STOCK(rolling_v4,m64)", 0u8),
        ("ScanI_620_QSP(PillarA3,B43,m64)", 4u8),
        ("ScanI_620_ASYM(By41_Bv43_unsgn)", 1u8),
        ("ScanI_620_ASYM(By40_Bv42_SGN)", 2u8),
    ] {
        DEV_SCANI_ASYM_MODE.store(mode, Ordering::Relaxed);
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        let st = run_exact_final_pipeline_stream(|out| emit_i_620(out, 40, 60, 43, 33, 6));
        eprintln!(
            "  [M] {:<35} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M) | ratio={:.3}x",
            label,
            st.raw_ops as f64 / 1e6,
            st.raw_ccx as f64 / 1e6,
            st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6,
            st.final_ccx as f64 / 1e6,
            st.final_cx as f64 / 1e6,
            st.final_x as f64 / 1e6,
            st.final_ops as f64 / st.raw_ops.max(1) as f64,
        );
    }

    for &(label, mode) in &[
        ("ScanBp_620_STOCK(rolling_v4,m64)", 0u8),
        ("ScanBp_620_QSP(PillarA3,B42,m64)", 4u8),
        ("ScanBp_620_ASYM(By40_Bv42_unsgn)", 1u8),
        ("ScanBp_620_ASYM(By39_Bv41_SGN)", 2u8),
    ] {
        DEV_SCANBP_ASYM_MODE.store(mode, Ordering::Relaxed);
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        let st = run_exact_final_pipeline_stream(|out| emit_bp_620(out, 38, 58, 42, 32, 6, 2));
        eprintln!(
            "  [M] {:<35} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M) | ratio={:.3}x",
            label,
            st.raw_ops as f64 / 1e6,
            st.raw_ccx as f64 / 1e6,
            st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6,
            st.final_ccx as f64 / 1e6,
            st.final_cx as f64 / 1e6,
            st.final_x as f64 / 1e6,
            st.final_ops as f64 / st.raw_ops.max(1) as f64,
        );
    }

    // 2. Paired 4,096-shot real secp256k1 certification for BOTH ScanI_620 AND ScanBp_620
    let batches = gen_real_batches(64, b"opta-scani-scanbp-620-4096-v1");
    let p_secp = secp_curve().modulus;
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let q256_494: Vec<u16> = (256..494).collect();
    let q0_131: Vec<u16> = (0..131).collect();
    let q494_619: Vec<u16> = (494..619).collect();

    let eval_scani = |tag: &str, mode: u8, brk: u8, n_batches: usize, drop_zc: bool| -> (usize, usize, usize, usize) {
        DEV_SCANI_ASYM_MODE.store(mode, Ordering::Relaxed);
        DEV_SCAN_ASYM_BREAK.store(brk, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_i_620(&mut |r| rows.push(r), 40, 60, 43, 33, 6);
        let eb: Vec<u16> = W2_ENTRY_HMR_E18_620.iter().map(|&(_, b)| b).collect();
        if drop_zc {
            let pos = rows.iter().rposition(|&r| r == [7, 494, eb[0], NONE]).expect("ScanI Z_c");
            rows.remove(pos);
        }
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
        let rows_ref = &rows[..];
        let b_ref = &batches[..n_batches];
        let n_thr = 4usize.min(n_batches).max(1);
        let chunk_sz = (n_batches + n_thr - 1) / n_thr;
        let totals = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(n_batches);
                if lo >= hi { continue; }
                let (q0_256, q256_512, q256_494, eb) = (&q0_256, &q256_512, &q256_494, &eb);
                handles.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut u1 = [alloy_primitives::U256::ZERO; 64];
                        for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                        let mut sx = xof_seeded(format!("scani-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&u1, q0_256, &mut sim.qubits);
                        pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                        let mut hmr_prep = Vec::with_capacity(18);
                        for (j, &b_id) in eb.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[494 + j] = m;
                            hmr_prep.push([12, 494 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr_prep);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let gl = unpack_u256(q256_512, &sim.qubits);
                        let gu = unpack_u256(q0_256, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gl[s] != bt.lam[s] || gu[s] != u1[s] {
                                vb += 1;
                                hm &= !(1u64 << s);
                            }
                        }
                        for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0usize, 0usize, 0usize, 0usize);
            for h in handles {
                let r = h.join().unwrap();
                tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3;
            }
            tot
        });
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        eprintln!(
            "  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={:>3} cl_bad={} | max_q={}",
            tag, n_batches * 64, totals.0, totals.1, totals.2, totals.3, max_q
        );
        totals
    };

    let (iv0, ia0, ip0, ic0) = eval_scani("ScanI_620_STOCK(rolling_v4)", 0, 0, 64, false);
    assert_eq!((ia0, ip0, ic0), (0, 0, 0));
    let (iv1, ia1, ip1, ic1) = eval_scani("ScanI_620_ASYM(By41_Bv43_unsgn)", 1, 0, 64, false);
    assert_eq!((ia1, ip1, ic1), (0, 0, 0));
    assert!(iv1 <= iv0 + 1, "ScanI Mode 1 regressed: iv1={iv1} vs iv0={iv0}!");
    let (iv2, ia2, ip2, ic2) = eval_scani("ScanI_620_ASYM(By40_Bv42_SGN)", 2, 0, 64, false);
    assert_eq!((ia2, ip2, ic2), (0, 0, 0));
    assert!(iv2 <= iv0 + 6, "ScanI Mode 2 unexpected tail iv2={iv2}!");
    let (ivb, _, _, _) = eval_scani("NEG_CTRL_SCANI_BREAK1", 1, 1, 1, false);
    assert!(ivb > 0, "NEG_CTRL_SCANI_BREAK1 not caught!");
    let (_, _, ipz, _) = eval_scani("NEG_CTRL_SCANI_DROP_ZC", 1, 0, 1, true);
    assert!(ipz > 0, "NEG_CTRL_SCANI_DROP_ZC not caught!");

    let eval_scanbp = |tag: &str, mode: u8, brk: u8, n_batches: usize, drop_zc: bool| -> (usize, usize, usize, usize) {
        DEV_SCANBP_ASYM_MODE.store(mode, Ordering::Relaxed);
        DEV_SCAN_ASYM_BREAK.store(brk, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_bp_620(&mut |r| rows.push(r), 38, 58, 42, 32, 6, 2);
        let eb: Vec<u16> = W3_ENTRY_HMR_E18_620.iter().map(|&(_, b)| b).collect();
        if drop_zc {
            let pos = rows.iter().rposition(|&r| r == [7, 238, eb[0], NONE]).expect("ScanBp Z_c");
            rows.remove(pos);
        }
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
        let rows_ref = &rows[..];
        let b_ref = &batches[..n_batches];
        let n_thr = 4usize.min(n_batches).max(1);
        let chunk_sz = (n_batches + n_thr - 1) / n_thr;
        let totals = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(n_batches);
                if lo >= hi { continue; }
                let (q0_256, q256_512, q256_494, q0_131, q494_619, eb) =
                    (&q0_256, &q256_512, &q256_494, &q0_131, &q494_619, &eb);
                handles.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("scanbp-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                        pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                        pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr_prep = Vec::with_capacity(18);
                        for (j, &b_id) in eb.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[238 + j] = m;
                            hmr_prep.push([12, 238 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr_prep);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let mut lam_lanes = q256_494.clone();
                        lam_lanes.extend(238..256u16);
                        let gl = unpack_u256(&lam_lanes, &sim.qubits);
                        let gr = unpack_u256(q0_131, &sim.qubits);
                        let gv = unpack_u256(q494_619, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gl[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] {
                                vb += 1;
                                hm &= !(1u64 << s);
                            }
                        }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0usize, 0usize, 0usize, 0usize);
            for h in handles {
                let r = h.join().unwrap();
                tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3;
            }
            tot
        });
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        eprintln!(
            "  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={:>3} cl_bad={} | max_q={}",
            tag, n_batches * 64, totals.0, totals.1, totals.2, totals.3, max_q
        );
        totals
    };

    let (bv0, ba0, bp0, bc0) = eval_scanbp("ScanBp_620_STOCK(rolling_v4)", 0, 0, 64, false);
    assert_eq!((ba0, bp0, bc0), (0, 0, 0));
    let (bv1, ba1, bp1, bc1) = eval_scanbp("ScanBp_620_ASYM(By40_Bv42_unsgn)", 1, 0, 64, false);
    assert_eq!((ba1, bp1, bc1), (0, 0, 0));
    assert!(bv1 <= bv0 + 2, "ScanBp Mode 1 regressed: bv1={bv1} vs bv0={bv0}!");
    let (bv2, ba2, bp2, bc2) = eval_scanbp("ScanBp_620_ASYM(By39_Bv41_SGN)", 2, 0, 64, false);
    assert_eq!((ba2, bp2, bc2), (0, 0, 0));
    assert!(bv2 <= bv0 + 6, "ScanBp Mode 2 unexpected tail bv2={bv2}!");
    let (bvb, _, _, _) = eval_scanbp("NEG_CTRL_SCANBP_BREAK1", 1, 1, 1, false);
    assert!(bvb > 0, "NEG_CTRL_SCANBP_BREAK1 not caught!");
    let (_, _, bpz, _) = eval_scanbp("NEG_CTRL_SCANBP_DROP_ZC", 1, 0, 1, true);
    assert!(bpz > 0, "NEG_CTRL_SCANBP_DROP_ZC not caught!");

    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    eprintln!("[DONE] test_opta_scani_scanbp_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_optb_e5_rnsy_cert() {
    use super::bigscan_e1_fp17_626::set_m6b_tls_overrides;
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_RNSY_FAST,
    };
    use super::scan_compress_lab::DEV_SCAN_ASYM_BREAK;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    eprintln!("\n================ PATCH #6: E5_620 RNS_Y FREE>=46 + SP_Y_FWD CLIFF FIX (FULL FINAL + 4,096-SHOT REAL EC) ================");

    let emit_e5 = |rnsy_mode: u8, asym_mode: u8, out: &mut dyn FnMut(Row)| {
        DEV_E5_RNSY_FAST.store(rnsy_mode, Ordering::Relaxed);
        DEV_E5_ASYM_MODE.store(asym_mode, Ordering::Relaxed);
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        set_m6b_tls_overrides(131, 20);
        emit_e5_scan_dp_620_cfg(out, 40, 62, 64, 42, 32, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
    };

    // Stock (636.53M) and ASYM1_NO_RNSY (615.58M) already measured at HEAD 97058fa; measure exact stacked ASYM1+RNSY!
    for &(label, rnsy_m, asym_m) in &[
        ("E5_620_ASYM1+RNSY(rnsy=1,a=1)", 1u8, 1u8),
    ] {
        let st = run_exact_final_pipeline_stream(|out| emit_e5(rnsy_m, asym_m, out));
        eprintln!(
            "  [M] {:<38} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M) | ratio={:.3}x",
            label,
            st.raw_ops as f64 / 1e6,
            st.raw_ccx as f64 / 1e6,
            st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6,
            st.final_ccx as f64 / 1e6,
            st.final_cx as f64 / 1e6,
            st.final_x as f64 / 1e6,
            st.final_ops as f64 / st.raw_ops.max(1) as f64,
        );
    }

    // Paired 4,096-shot real secp256k1 cert + break control (`DEV_E5_RNSY_FAST = 2`)
    let batches = gen_real_batches(64, b"opta-e5-620-4096-v1");
    let q0_131: Vec<u16> = (0..131).collect();
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let y_full: Vec<u16> = (258..514).collect();
    let p_lo: Vec<u16> = (514..619).collect();
    let erase_bits = m6_erase_bits_e5(20);

    let eval_e5 = |tag: &str, rnsy_m: u8, asym_m: u8, n_batches: usize| -> (usize, usize, usize, usize) {
        let mut rows = Vec::new();
        emit_e5(rnsy_m, asym_m, &mut |r| rows.push(r));
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
        let rows_ref = &rows[..];
        let b_ref = &batches[..n_batches];
        let n_thr = 4usize.min(n_batches).max(1);
        let chunk_sz = (n_batches + n_thr - 1) / n_thr;
        let totals = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(n_batches);
                if lo >= hi { continue; }
                let (q0_131, q0_256, q256_512, y_full, p_lo, erase_bits) =
                    (&q0_131, &q0_256, &q256_512, &y_full, &p_lo, &erase_bits);
                handles.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("e5rnsy-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                        pack_u256(&bt.y10, y_full, &mut sim.qubits);
                        pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr_prep = Vec::with_capacity(20);
                        for (j, &b_id) in erase_bits.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                            sim.qubits[131 + j] = m;
                            hmr_prep.push([12, 131 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr_prep);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let mut v_all = p_lo.clone();
                        v_all.extend(131..151u16);
                        let gv = unpack_u256(&v_all, &sim.qubits);
                        let gr = unpack_u256(q0_131, &sim.qubits);
                        let gy = unpack_u256(y_full, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] {
                                vb += 1;
                                hm &= !(1u64 << s);
                            }
                        }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0usize, 0usize, 0usize, 0usize);
            for h in handles {
                let r = h.join().unwrap();
                tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3;
            }
            tot
        });
        eprintln!(
            "  [CERT] {:<38} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={:>3} cl_bad={} | max_q={}",
            tag, n_batches * 64, totals.0, totals.1, totals.2, totals.3, max_q
        );
        totals
    };

    let (v1, a1, p1, c1) = eval_e5("E5_620_ASYM1+RNSY(4096)", 1, 1, 64);
    assert_eq!((a1, p1, c1), (0, 0, 0), "E5 ASYM1+RNSY hit-shot anc/ph/cl dirt!");
    assert!(v1 <= 2, "E5 ASYM1+RNSY unexpected val_bad={v1}!");

    let (vb, ab, _, _) = eval_e5("NEG_CTRL_E5_RNSY_BREAK2", 2, 1, 1);
    assert!(vb > 0 || ab > 0, "NEG_CTRL_E5_RNSY_BREAK2 was NOT caught!");

    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    eprintln!("[DONE] test_optb_e5_rnsy_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_opta_e1_fp17_asym_cert() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides,
        DEV_E1_FP17_ASYM_MODE,
    };
    use super::scan_compress_lab::DEV_SCAN_ASYM_BREAK;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    eprintln!("\n================ PATCH #7: E1_620 & Fp17_620 LEVER_SCAN_ASYM_BY_BV (FULL FINAL + 4,096-SHOT REAL EC) ================");

    let emit_e1 = |mode: u8, out: &mut dyn FnMut(Row)| {
        DEV_E1_FP17_ASYM_MODE.store(mode, Ordering::Relaxed);
        set_m6b_tls_overrides(125, 17);
        emit_e1_scan_d_620_ex(out, false, 39, 56, 12, 40, 32, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
    };
    let emit_fp17 = |mode: u8, out: &mut dyn FnMut(Row)| {
        DEV_E1_FP17_ASYM_MODE.store(mode, Ordering::Relaxed);
        set_m6b_tls_overrides(125, 17);
        emit_fp17_620_ex(out, false, 39, 56, 12, 41, 33, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
    };

    for &(label, mode) in &[
        ("E1_620_STOCK(rolling_v4,m32)", 0u8),
        ("E1_620_QSP(PillarA3,m32,B40)", 4u8),
        ("E1_620_ASYM1(m32,By38,Bv40,SGN)", 1u8),
        ("E1_620_ASYM2(m64,By40,Bv42,unsgn)", 2u8),
    ] {
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        let st = run_exact_final_pipeline_stream(|out| emit_e1(mode, out));
        eprintln!(
            "  [M] {:<35} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M) | ratio={:.3}x",
            label,
            st.raw_ops as f64 / 1e6,
            st.raw_ccx as f64 / 1e6,
            st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6,
            st.final_ccx as f64 / 1e6,
            st.final_cx as f64 / 1e6,
            st.final_x as f64 / 1e6,
            st.final_ops as f64 / st.raw_ops.max(1) as f64,
        );
    }

    for &(label, mode) in &[
        ("Fp17_620_STOCK(rolling_v4,m32)", 0u8),
        ("Fp17_620_QSP(PillarA3,m32,B41)", 4u8),
        ("Fp17_620_ASYM1(m32,By39,Bv41,SGN)", 1u8),
        ("Fp17_620_ASYM2(m64,By41,Bv43,unsgn)", 2u8),
    ] {
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        let st = run_exact_final_pipeline_stream(|out| emit_fp17(mode, out));
        eprintln!(
            "  [M] {:<35} | RAW={:6.2}M (ccx={:6.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:6.2}M cx={:6.2}M x={:5.2}M) | ratio={:.3}x",
            label,
            st.raw_ops as f64 / 1e6,
            st.raw_ccx as f64 / 1e6,
            st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6,
            st.final_ccx as f64 / 1e6,
            st.final_cx as f64 / 1e6,
            st.final_x as f64 / 1e6,
            st.final_ops as f64 / st.raw_ops.max(1) as f64,
        );
    }

    // 4,096-shot real secp256k1 cert for E1_620 AND Fp17_620 (`Mode 1` & `Mode 2` + breaks!)
    let batches = gen_real_batches(64, b"opta-e1-fp17-620-4096-v1");
    let curve = secp_curve();
    let p_secp = curve.modulus;
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let r_full: Vec<u16> = (0..125).collect();
    let y_full: Vec<u16> = (249..505).collect();
    let p_lo: Vec<u16> = (505..619).collect(); // n_lo = 114

    let eval_e1_or_fp17 = |tag: &str, is_fp17: bool, mode: u8, brk: u8, n_batches: usize, drop_zc: bool| -> (usize, usize, usize, usize) {
        DEV_SCAN_ASYM_BREAK.store(brk, Ordering::Relaxed);
        let mut rows = Vec::new();
        if is_fp17 { emit_fp17(mode, &mut |r| rows.push(r)); } else { emit_e1(mode, &mut |r| rows.push(r)); }
        let eb = m6_erase_bits_e1(is_fp17, 17);
        if drop_zc {
            let pos = rows.iter().rposition(|&r| r == [7, 125, eb[0], NONE]).expect("E1/Fp17 Z_c");
            rows.remove(pos);
        }
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
        let rows_ref = &rows[..];
        let b_ref = &batches[..n_batches];
        let n_thr = 4usize.min(n_batches).max(1);
        let chunk_sz = (n_batches + n_thr - 1) / n_thr;
        let totals = std::thread::scope(|sc| {
            let mut handles = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(n_batches);
                if lo >= hi { continue; }
                let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve_ref) =
                    (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                handles.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut y_in = [alloy_primitives::U256::ZERO; 64];
                        for s in 0..64 {
                            if is_fp17 {
                                let p3 = curve_ref.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                let sum = p3.1.overflowing_add(bt.b[s]);
                                y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                            } else {
                                let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                                let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                                y_in[s] = v1_s.mul_mod(w, p_secp);
                            }
                        }
                        let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
                        let mut sx = xof_seeded(format!("e1fp-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(v_src, r_full, &mut sim.qubits);
                        pack_u256(&y_in, y_full, &mut sim.qubits);
                        pack_u256(r_src, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr_prep = Vec::with_capacity(17);
                        for (j, &b_id) in eb.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                            sim.qubits[125 + j] = m;
                            hmr_prep.push([12, 125 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr_prep);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let mut r_all = p_lo.clone();
                        r_all.extend(125..142u16);
                        let gr = unpack_u256(&r_all, &sim.qubits);
                        let gv = unpack_u256(r_full, &sim.qubits);
                        let gy = unpack_u256(y_full, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] {
                                vb += 1;
                                hm &= !(1u64 << s);
                            }
                        }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0usize, 0usize, 0usize, 0usize);
            for h in handles {
                let r = h.join().unwrap();
                tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3;
            }
            tot
        });
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        eprintln!(
            "  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={:>3} cl_bad={} | max_q={}",
            tag, n_batches * 64, totals.0, totals.1, totals.2, totals.3, max_q
        );
        totals
    };

    let (ev1, ea1, ep1, ec1) = eval_e1_or_fp17("E1_620_ASYM1(m32,By38,Bv40,SGN)", false, 1, 0, 64, false);
    assert_eq!((ea1, ep1, ec1), (0, 0, 0));
    assert!(ev1 <= 2, "E1 Mode 1 unexpected val_bad={ev1}!");
    let (ev2, ea2, ep2, ec2) = eval_e1_or_fp17("E1_620_ASYM2(m64,By40,Bv42,unsgn)", false, 2, 0, 64, false);
    assert_eq!((ea2, ep2, ec2), (0, 0, 0), "E1 Mode 2 anc/ph/cl dirt!");
    assert!(ev2 <= 2, "E1 Mode 2 unexpected val_bad={ev2}!");
    let (evb, _, _, _) = eval_e1_or_fp17("NEG_CTRL_E1_BREAK1", false, 2, 1, 1, false);
    assert!(evb > 0);
    let (_, _, epz, _) = eval_e1_or_fp17("NEG_CTRL_E1_DROP_ZC", false, 2, 0, 1, true);
    assert!(epz > 0);

    let (fv1, fa1, fp1, fc1) = eval_e1_or_fp17("Fp17_620_ASYM1(m32,By39,Bv41,SGN)", true, 1, 0, 64, false);
    assert_eq!((fa1, fp1, fc1), (0, 0, 0));
    assert!(fv1 <= 3, "Fp17 Mode 1 unexpected val_bad={fv1}!");
    let (fv2, fa2, fp2, fc2) = eval_e1_or_fp17("Fp17_620_ASYM2(m64,By41,Bv43,unsgn)", true, 2, 0, 64, false);
    assert_eq!((fa2, fp2, fc2), (0, 0, 0), "Fp17 Mode 2 anc/ph/cl dirt!");
    assert!(fv2 <= 2, "Fp17 Mode 2 unexpected val_bad={fv2}!");
    let (fvb, _, _, _) = eval_e1_or_fp17("NEG_CTRL_FP17_BREAK1", true, 2, 1, 1, false);
    assert!(fvb > 0);
    let (_, _, fpz, _) = eval_e1_or_fp17("NEG_CTRL_FP17_DROP_ZC", true, 2, 0, 1, true);
    assert!(fpz > 0);

    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    eprintln!("[DONE] test_opta_e1_fp17_asym_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_optb_q618_rns_cliffs_cert() {
    use super::bigscan_e1_fp17_626::{emit_e1_scan_d_619_ex, emit_fp17_619_ex, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE};
    use super::bigscan_f18_626::{emit_f18_619_ex, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_SPV25_FAST};
    use super::cuts_walkscans_e19::{emit_bp_621_xh, DEV_SCANBP_ASYM_MODE};
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;

    eprintln!("\n================ PATCH #8: Q=619/618 WALKSCAN_RNS FREE.LEN() CLIFF RESCUE (RAW + CCX + 0-CRASH) ================");
    let count_raw = |f: &dyn Fn(&mut dyn FnMut(Row))| -> (u64, u64) {
        let (mut tot, mut ccx) = (0u64, 0u64);
        f(&mut |r: Row| { tot += 1; if r[0] == 13 { ccx += 1; } });
        (tot, ccx)
    };
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);

    for &(name, kind) in &[
        ("E1_619(y39,v56 -> free=46)", 0u8),
        ("Fp17_619(y39,v56 -> free=46)", 1u8),
        ("ScanBp_621(y41,v58 -> free=48)", 2u8),
        ("F18_619(y41,v56 -> free=48,spv=25)", 3u8),
    ] {
        let run_one = |en: u8| -> (u64, u64) {
            DEV_RNS_Q618_CLIFFS.store(en, Ordering::Relaxed);
            count_raw(&|out| match kind {
                0 => { set_m6b_tls_overrides(125, 17); emit_e1_scan_d_619_ex(out, false, 39, 56, 12, 40, 32, 0, 0, 0, 0); set_m6b_tls_overrides(0, 0); }
                1 => { set_m6b_tls_overrides(125, 17); emit_fp17_619_ex(out, false, 39, 56, 12, 41, 33, 0, 0, 0, 0); set_m6b_tls_overrides(0, 0); }
                2 => { emit_bp_621_xh(out, 41, 58, 42, 32, 6, 2); }
                _ => { set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4); emit_f18_619_ex(out, 41, 56, 13, 64, 42, 32, 0, 0, 0, 0); set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0); }
            })
        };
        if kind < 2 {
            let (r0, c0) = run_one(0);
            let (r1, c1) = run_one(1);
            eprintln!(
                "  [M] {:<35} | stock={:6.2}M ({:6.2}M ccx) -> rescue={:6.2}M ({:6.2}M ccx) | DELTA={:+6.2}M raw ({:+6.2}M ccx)",
                name, r0 as f64 / 1e6, c0 as f64 / 1e6, r1 as f64 / 1e6, c1 as f64 / 1e6,
                (r1 as i64 - r0 as i64) as f64 / 1e6, (c1 as i64 - c0 as i64) as f64 / 1e6,
            );
        } else {
            // Note: stock (en=0) panics with `rns: out of lanes` at free=48 when f_nu.lazy=true; en=1 rescues cleanly!
            let (r1, c1) = run_one(1);
            eprintln!(
                "  [M] {:<35} | stock=PANIC(out_of_lanes) -> rescue={:6.2}M ({:6.2}M ccx) [UNLOCKED!]",
                name, r1 as f64 / 1e6, c1 as f64 / 1e6,
            );
        }
    }

    // Also run 64-shot real secp256k1 verification on E1_619 (`free=46`) and ScanBp_619 (`free=48`)!
    {
        use super::bigscan_e1_fp17_626::m6_erase_bits_e1;
        use super::NONE;
        use crate::sim::{SimExecState, Simulator};
        use opta_helpers::*;

        DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
        let batches = gen_real_batches(1, b"optb-q619-rns-64-v1");
        let bt = &batches[0];
        let p_secp = secp_curve().modulus;
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();

        // E1_619 (`pool_w=106, r_w=125, e=17, lower=248, y=248..504, p_lo=504..618, sig=618`, `free=46`!)
        let mut rows = Vec::new();
        set_m6b_tls_overrides(125, 17);
        emit_e1_scan_d_619_ex(&mut |r| rows.push(r), false, 39, 56, 12, 40, 32, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 618, "E1_619 max_q={max_q} > 618!");
        let eb = m6_erase_bits_e1(false, 17);
        let mut y_in = [alloy_primitives::U256::ZERO; 64];
        for s in 0..64 {
            let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
            let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
            y_in[s] = v1_s.mul_mod(w, p_secp);
        }
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (248..504).collect();
        let p_lo: Vec<u16> = (504..618).collect();
        let mut sx = xof_seeded(b"e1-619-rns-cert");
        let mut sim = Simulator::new(619, 65536, &mut sx);
        pack_u256(&bt.a, &q0_256, &mut sim.bits);
        pack_u256(&bt.b, &q256_512, &mut sim.bits);
        pack_u256(&bt.v1, &r_full, &mut sim.qubits);
        pack_u256(&y_in, &y_full, &mut sim.qubits);
        pack_u256(&bt.r1, &p_lo, &mut sim.qubits);
        let mut sm = 0u64;
        for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
        sim.qubits[618] = sm;
        let mut hmr_prep = Vec::with_capacity(17);
        for (j, &b_id) in eb.iter().enumerate() {
            let mut m = 0u64;
            for s in 0..64 { if bt.r1[s].bit(114 + j) { m |= 1u64 << s; } }
            sim.qubits[125 + j] = m;
            hmr_prep.push([12, 125 + j as u16, b_id, NONE]);
        }
        let mut st = SimExecState::new();
        sim_rows(&mut sim, &mut st, &hmr_prep);
        sim_rows(&mut sim, &mut st, &rows);
        let mut r_all = p_lo.clone();
        r_all.extend(125..142u16);
        let gr = unpack_u256(&r_all, &sim.qubits);
        let gv = unpack_u256(&r_full, &sim.qubits);
        let gy = unpack_u256(&y_full, &sim.qubits);
        let (mut vb, mut ab, mut cb) = (0usize, 0usize, 0usize);
        for s in 0..64 { if gr[s] != bt.r1[s] || gv[s] != bt.v1[s] || gy[s] != y_in[s] { vb += 1; } }
        if (sim.qubits[618] ^ sm) != 0 { ab += 1; }
        for q in 142..248 { if sim.qubits[q] != 0 { ab += 1; } }
        let pb = sim.phase.count_ones() as usize;
        for b_id in 512..65536 { if sim.bits[b_id] != 0 { cb += 1; } }
        eprintln!("  [CERT] E1_619_RNS_RESCUE(free=46) | shots=64 | val_bad={vb} anc_bad={ab} ph_bad={pb} cl_bad={cb} | max_q={max_q}");
        assert_eq!((vb, ab, pb, cb), (0, 0, 0, 0), "E1_619 free=46 rescue failed!");
    }
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
}


#[test]
fn test_optb_wave2_ab_final() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_619_cfg, emit_e5_scan_dp_620_cfg, DEV_E5_ASYM_MODE, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_RNSY_W2, DEV_F18_SPV25_FAST,
    };
    use super::cl::{Big, Cl};
    use super::cuts_walkscans_e19::{
        emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_ODD_SCALE,
        DEV_SCANI_ASYM_MODE,
    };
    use super::walkscan_rns::{Cst, Form, Prog, Rns, Rtk, Term, DEV_RNS_Q618_CLIFFS};
    use super::walkscan_vm::{Vm, DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    // Ensure Patches 01-08 are in default Mode 1:
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);

    eprintln!("\n================ PATCH #9: ScanB_618 nv=124 & lam=236 (e=20) kind=5 RNS_V CLIFF RESCUE ================");
    {
        let ps76: Vec<u32> = (3..=1021u32)
            .rev()
            .filter(|&x| (2..x).all(|d| x % d != 0))
            .take(76)
            .collect();
        let emit_kind5_76p = |nv: usize, lam_len: usize, sp_len: usize, en: u8, out: &mut dyn FnMut(Row)| {
            DEV_RNS_Q618_CLIFFS.store(en, Ordering::Relaxed);
            let mut vm = Vm::new(out, 0);
            let mut cl = Cl::new(25200, 51700);
            let b_cl: Vec<u16> = (256..512).collect();
            let cl_mark = cl.next;
            let sp: Vec<u16> = (132..132 + sp_len as u16).collect();
            let v_lanes: Vec<u16> = (494..494 + nv as u16).collect();
            let sig_lane: u16 = 618;
            for &rev in &[false, true] {
                for (idx, peer, end) in Vm::seed_order(&ps76, rev) {
                    let l = ps76[idx];
                    let k = (u32::BITS - l.leading_zeros()) as usize;
                    let rb0 = cl.residue(&mut |g| vm.rec(g), &b_cl, l as u64, k);
                    let rbp = cl.vec(k + 1);
                    for i in 0..k { cl.xor_pub(&mut |g| vm.rec(g), rbp[i], rb0[i]); }
                    let mut p255 = 1u32;
                    for _ in 0..255 { p255 = (p255 * 2) % l; }
                    cl.add_const(&mut |g| vm.rec(g), &rbp, &Big::from_u64(p255 as u64), NONE);
                    let rb = cl.reduce_small(&mut |g| vm.rec(g), &rbp, l as u64, k, 2 * l as u64);
                    let mut rtq = std::collections::VecDeque::new();
                    rtq.push_back(vec![Rtk { ids: rb.iter().map(|&x| x as u32 + 2).collect(), neg: false }]);
                    let sx_len = if sp.len() >= 50 || k <= 9 { 6 } else { 5 };
                    let lk_len = if sp.len() >= 51 { 1 } else { 0 };
                    let scr_end = 3 + k + 1;
                    let sx_end = scr_end + sx_len;
                    let lk_end = sx_end + lk_len;
                    let h_end = lk_end + k;
                    let h = &sp[lk_end..h_end];
                    let acc_dummy: Vec<u16> = (190..190 + k as u16).collect();
                    let mut r = Rns {
                        k, c0: sp[0], f: sp[1], ext: sp[2], sigma: sig_lane as i32,
                        scr: sp[3..scr_end].to_vec(), scrx: sp[scr_end..sx_end].to_vec(),
                        lk: sp[sx_end..lk_end].to_vec(), m: 4, l,
                        free: sp[h_end..].to_vec(), gar: Default::default(), rtq,
                    };
                    let f_v = Form { terms: vec![Term { r: v_lanes.clone(), coef: 1, sig: true }], k0: Cst::None, lazy: sx_len >= 6 };
                    let f_w = Form { terms: vec![Term { r: (256..256 + lam_len as u16).collect(), coef: 1, sig: false }], k0: Cst::Rt, lazy: false };
                    vm.prime_begin(peer);
                    vm.cap_begin();
                    r.prog_tail(&mut vm, h, &Prog { kind: 5, forms: vec![f_v, f_w], c: vec![], raw: vec![], sig: false }, true);
                    let prog = vm.cap_end();
                    vm.prime_play(&prog, end, false);
                    for j in 0..k { vm.cx(h[j], acc_dummy[j]); }
                    vm.prime_play(&prog, end, true);
                    cl.release(&mut |g| vm.rec(g), cl_mark);
                }
            }
        };

        // At sp_v = 47 (exact Q=620/618 ScanB sp_v): stock PANICS with `rns: out of lanes` on nv=124; Patch #9 unlocks cleanly!
        for &(label, nv, lam_len) in &[
            ("ScanB_618_RNSV(nv=124,lam=237,sp47)", 124usize, 237usize),
            ("ScanB_618_RNSV(nv=124,lam=236,sp47)", 124usize, 236usize),
        ] {
            let stock_panicked = std::panic::catch_unwind(|| {
                emit_kind5_76p(nv, lam_len, 47, 0, &mut |_| {});
            }).is_err();
            assert!(stock_panicked, "{label}: expected stock en=0 to panic at sp47!");
            let s1 = run_exact_final_pipeline_stream(|out| emit_kind5_76p(nv, lam_len, 47, 1, out));
            eprintln!(
                "  [M] {:<37} | STOCK=PANIC(out_of_lanes) -> RESCUE RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) [UNLOCKED!]",
                label, s1.raw_ops as f64 / 1e6, s1.final_ops as f64 / 1e6, s1.final_ccx as f64 / 1e6,
            );
        }
        // At sp_v = 50: both stock (fallback) and Patch #9 (fast arm) run -> measure exact cliff delta!
        for &(label, nv, lam_len) in &[
            ("ScanB_618_RNSV(nv=124,lam=237,sp50)", 124usize, 237usize),
            ("ScanB_618_RNSV(nv=124,lam=236,sp50)", 124usize, 236usize),
        ] {
            let s0 = run_exact_final_pipeline_stream(|out| emit_kind5_76p(nv, lam_len, 50, 0, out));
            let s1 = run_exact_final_pipeline_stream(|out| emit_kind5_76p(nv, lam_len, 50, 1, out));
            eprintln!(
                "  [M] {:<37} | STOCK RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) -> RESCUE RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | DELTA={:+6.2}M FINAL ({:+6.2}M raw, {:+5.2}M ccx)",
                label,
                s0.raw_ops as f64 / 1e6, s0.final_ops as f64 / 1e6, s0.final_ccx as f64 / 1e6,
                s1.raw_ops as f64 / 1e6, s1.final_ops as f64 / 1e6, s1.final_ccx as f64 / 1e6,
                (s1.final_ops as i64 - s0.final_ops as i64) as f64 / 1e6,
                (s1.raw_ops as i64 - s0.raw_ops as i64) as f64 / 1e6,
                (s1.final_ccx as i64 - s0.final_ccx as i64) as f64 / 1e6,
            );
        }

        // Exact 64-shot functional verification of kind=5 at (nv=124, lam=237) and (nv=124, lam=236) on primes {1021, 997, 509, 257}:
        DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
        let batches = gen_real_batches(1, b"optb-p9-nv124-cert-v1");
        let bt = &batches[0];
        let q256_512: Vec<u16> = (256..512).collect();
        for &(nv, lam_len) in &[(124usize, 237usize), (124usize, 236usize)] {
            let v_lanes: Vec<u16> = (494..494 + nv as u16).collect();
            let w_lanes: Vec<u16> = (256..256 + lam_len as u16).collect();
            let sp: Vec<u16> = (132..179).collect();
            let sig_lane: u16 = 618;
            for &l in &[1021u32, 997, 509, 257] {
                let k = (u32::BITS - l.leading_zeros()) as usize;
                let mut rows = Vec::new();
                let h_copy: Vec<u16> = (180..180 + k as u16).collect();
                {
                    let mut sink = |r| rows.push(r);
                    let mut vm = Vm::new(&mut sink, 0);
                    let mut cl = Cl::new(25200, 51700);
                    let b_cl: Vec<u16> = (256..512).collect();
                    let cl_mark = cl.next;
                    let rb0 = cl.residue(&mut |g| vm.rec(g), &b_cl, l as u64, k);
                    let rbp = cl.vec(k + 1);
                    for i in 0..k { cl.xor_pub(&mut |g| vm.rec(g), rbp[i], rb0[i]); }
                    let mut p255 = 1u32;
                    for _ in 0..255 { p255 = (p255 * 2) % l; }
                    cl.add_const(&mut |g| vm.rec(g), &rbp, &Big::from_u64(p255 as u64), NONE);
                    let rb = cl.reduce_small(&mut |g| vm.rec(g), &rbp, l as u64, k, 2 * l as u64);
                    let mut rtq = std::collections::VecDeque::new();
                    rtq.push_back(vec![Rtk { ids: rb.iter().map(|&x| x as u32 + 2).collect(), neg: false }]);
                    let sx_len = if k <= 9 { 6 } else { 5 };
                    let scr_end = 3 + k + 1;
                    let sx_end = scr_end + sx_len;
                    let h_end = sx_end + k;
                    let h = &sp[sx_end..h_end];
                    let out_h = &h_copy;
                    let mut r = Rns {
                        k, c0: sp[0], f: sp[1], ext: sp[2], sigma: sig_lane as i32,
                        scr: sp[3..scr_end].to_vec(), scrx: sp[scr_end..sx_end].to_vec(),
                        lk: vec![], m: 4, l,
                        free: sp[h_end..].to_vec(), gar: Default::default(), rtq,
                    };
                    let f_v = Form { terms: vec![Term { r: v_lanes.clone(), coef: 1, sig: true }], k0: Cst::None, lazy: sx_len >= 6 };
                    let f_w = Form { terms: vec![Term { r: w_lanes.clone(), coef: 1, sig: false }], k0: Cst::Rt, lazy: false };
                    vm.cap_begin();
                    r.prog_tail(&mut vm, h, &Prog { kind: 5, forms: vec![f_v, f_w], c: vec![], raw: vec![], sig: false }, true);
                    let prog = vm.cap_end();
                    vm.play(&prog, false);
                    for j in 0..k { vm.cx(h[j], out_h[j]); }
                    vm.play(&prog, true);
                    cl.release(&mut |g| vm.rec(g), cl_mark);
                }
                let mut sx = xof_seeded(b"p9-sim");
                let mut sim = Simulator::new(619, 65536, &mut sx);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.v1, &v_lanes, &mut sim.qubits);
                pack_u256(&bt.y1, &w_lanes, &mut sim.qubits);
                let mut sm = 0u64;
                for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                sim.qubits[sig_lane as usize] = sm;
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &rows);
                let got_h = unpack_u256(&h_copy, &sim.qubits);
                let mut bad = 0usize;
                let mut anc = 0usize;
                let l_u = alloy_primitives::U256::from(l);
                let p255_u = alloy_primitives::U256::from(1) << 255;
                let mask_v = (alloy_primitives::U256::from(1) << nv) - alloy_primitives::U256::from(1);
                let mask_w = (alloy_primitives::U256::from(1) << lam_len) - alloy_primitives::U256::from(1);
                for s in 0..64 {
                    let v_mod = (bt.v1[s] & mask_v) % l_u;
                    let v_signed = if bt.sig1[s] && !v_mod.is_zero() { l_u - v_mod } else { v_mod };
                    let v3 = v_signed.mul_mod(v_signed, l_u).mul_mod(v_signed, l_u);
                    let w_mod = (((bt.y1[s] & mask_w) % l_u) + (p255_u % l_u) + (bt.b[s] % l_u)) % l_u;
                    let exp = v3.mul_mod(w_mod, l_u);
                    if got_h[s] != exp { bad += 1; }
                }
                for &q in &sp { if sim.qubits[q as usize] != 0 { anc += 1; } }
                assert_eq!((bad, anc, sim.phase), (0, 0, 0), "Patch #9 kind=5 nv={nv} lam={lam_len} l={l} FAILED!");
            }
            eprintln!("  [CERT] Patch #9 kind=5 (nv={nv}, lam={lam_len}): 4 primes x 64 shots = 256/256 PASS, anc=0, ph=0!");
        }
    }

    eprintln!("\n================ PATCHES #10-#11: OPTION B WAVE 2 EXACT FINAL A/B MATRIX ================");
    let set_w2 = |odd: u8, inj: u8, w3: u8, spill: u8, f18w2: u8| {
        DEV_SCANBP_ODD_SCALE.store(odd, Ordering::Relaxed);
        DEV_OPTB_W2_INJ.store(inj, Ordering::Relaxed);
        DEV_PRIME_INJECT_W3.store(w3, Ordering::Relaxed);
        DEV_SCAN_PUBLIC_SPILL.store(spill, Ordering::Relaxed);
        DEV_F18_RNSY_W2.store(f18w2, Ordering::Relaxed);
    };

    // 1. ScanBp_620 A/B
    let mut bp_base = 0u64;
    for &(label, odd, inj, w3, spill) in &[
        ("ScanBp_620_P01_08(W2=OFF)", 0u8, 0u8, 0u8, 0u8),
        ("ScanBp_620_+P10(odd_scale)", 1, 0, 0, 0),
        ("ScanBp_620_+P10+inj+w3", 1, 1, 1, 0),
        ("ScanBp_620_+P10+inj+w3+spill2", 1, 1, 1, 2),
        ("ScanBp_620_+P10+inj+w3+spill1", 1, 1, 1, 1),
    ] {
        set_w2(odd, inj, w3, spill, 0);
        let st = run_exact_final_pipeline_stream(|out| emit_bp_620(out, 38, 58, 42, 32, 6, 2));
        if bp_base == 0 { bp_base = st.final_ops; }
        eprintln!(
            "  [M] {:<32} | RAW={:6.2}M (ccx={:5.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
            label, st.raw_ops as f64 / 1e6, st.raw_ccx as f64 / 1e6, st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
            (st.final_ops as i64 - bp_base as i64) as f64 / 1e6,
        );
    }

    // 2. E5_620 A/B (+ E5_619 sp_v=19 A/B!)
    let mut e5_base = 0u64;
    for &(label, inj, w3, spill) in &[
        ("E5_620_P01_08(W2=OFF)", 0u8, 0u8, 0u8),
        ("E5_620_+inj18+w3", 1, 1, 0),
        ("E5_620_+spill2(w2_only)", 0, 0, 2),
        ("E5_620_+spill1(w2+w3)", 0, 0, 1),
        ("E5_620_+ALL(inj18+w3+spill1)", 1, 1, 1),
        ("E5_620_+ALL(inj18+w3+spill2)", 1, 1, 2),
    ] {
        set_w2(0, inj, w3, spill, 0);
        let st = run_exact_final_pipeline_stream(|out| {
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(out, 40, 62, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
        });
        if e5_base == 0 { e5_base = st.final_ops; }
        eprintln!(
            "  [M] {:<32} | RAW={:6.2}M (ccx={:5.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
            label, st.raw_ops as f64 / 1e6, st.raw_ccx as f64 / 1e6, st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
            (st.final_ops as i64 - e5_base as i64) as f64 / 1e6,
        );
    }

    // E5_619 (sp_v = 19, v_cl = 62 -> worst Q<=619/618 scan_public cliff!)
    let mut e5_619_base = 0u64;
    for &(label, inj, w3, spill) in &[
        ("E5_619(spv=19)_W2=OFF", 0u8, 0u8, 0u8),
        ("E5_619(spv=19)_+inj+w3+spill2", 1, 1, 2),
        ("E5_619(spv=19)_+inj+w3+spill1", 1, 1, 1),
    ] {
        set_w2(0, inj, w3, spill, 0);
        let st = run_exact_final_pipeline_stream(|out| {
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_619_cfg(out, 40, 62, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
        });
        if e5_619_base == 0 { e5_619_base = st.final_ops; }
        eprintln!(
            "  [M] {:<32} | RAW={:6.2}M (ccx={:5.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
            label, st.raw_ops as f64 / 1e6, st.raw_ccx as f64 / 1e6, st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
            (st.final_ops as i64 - e5_619_base as i64) as f64 / 1e6,
        );
    }

    // 3. F18_620 A/B
    let mut f18_base = 0u64;
    for &(label, f18w2, spill) in &[
        ("F18_620_P01_08(W2=OFF)", 0u8, 0u8),
        ("F18_620_+f18_rnsy_w2", 1, 0),
        ("F18_620_+spill2(w2_only)", 0, 2),
        ("F18_620_+spill1(w2+w3)", 0, 1),
        ("F18_620_+ALL(f18w2+spill2)", 1, 2),
        ("F18_620_+ALL(f18w2+spill1)", 1, 1),
    ] {
        set_w2(0, 0, 0, spill, f18w2);
        let st = run_exact_final_pipeline_stream(|out| {
            set_m6b_tls_overrides(131, 20);
            set_m6_f18_ctr_tls(4);
            emit_f18_620_ex(out, 40, 58, 13, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            set_m6_f18_ctr_tls(0);
        });
        if f18_base == 0 { f18_base = st.final_ops; }
        eprintln!(
            "  [M] {:<32} | RAW={:6.2}M (ccx={:5.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
            label, st.raw_ops as f64 / 1e6, st.raw_ccx as f64 / 1e6, st.post_ops as f64 / 1e6,
            st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
            (st.final_ops as i64 - f18_base as i64) as f64 / 1e6,
        );
    }

    // 4. E1_620, Fp17_620, ScanI_620 A/B (check inj+w3+spill1 bonus!)
    for &(name, kind) in &[("E1_620", 0u8), ("Fp17_620", 1u8), ("ScanI_620", 2u8)] {
        let mut base = 0u64;
        for &(tag, inj, w3, spill) in &[("W2=OFF", 0u8, 0u8, 0u8), ("W2=ON(inj+w3+spill1)", 1u8, 1u8, 1u8)] {
            set_w2(1, inj, w3, spill, 1);
            let st = run_exact_final_pipeline_stream(|out| match kind {
                0 => { set_m6b_tls_overrides(125, 17); emit_e1_scan_d_620_ex(out, false, 39, 56, 12, 40, 32, 0, 0, 0, 0); set_m6b_tls_overrides(0, 0); }
                1 => { set_m6b_tls_overrides(125, 17); emit_fp17_620_ex(out, false, 39, 56, 12, 41, 33, 0, 0, 0, 0); set_m6b_tls_overrides(0, 0); }
                _ => { emit_i_620(out, 40, 60, 43, 33, 6); }
            });
            if base == 0 { base = st.final_ops; }
            eprintln!(
                "  [M] {:<32} | RAW={:6.2}M (ccx={:5.2}M) | POST={:6.2}M | FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                format!("{name}_{tag}"), st.raw_ops as f64 / 1e6, st.raw_ccx as f64 / 1e6, st.post_ops as f64 / 1e6,
                st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                (st.final_ops as i64 - base as i64) as f64 / 1e6,
            );
        }
    }

    // 5. Quick 64-shot live-sim sanity check for E1_620 & Fp17_620 with W2=ON (`free=21` at `sp_y=81`)!
    {
        use super::bigscan_e1_fp17_626::m6_erase_bits_e1;
        set_w2(1, 1, 1, 1, 1);
        let batches = gen_real_batches(1, b"w2-e1-fp17-64-v1");
        let bt = &batches[0];
        let curve = secp_curve();
        let p_secp = curve.modulus;
        let q0_256: Vec<u16> = (0..256).collect();
        let q256_512: Vec<u16> = (256..512).collect();
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        for &(tag, is_fp17) in &[("E1_620_W2(free21)", false), ("Fp17_620_W2(free21)", true)] {
            let mut rows = Vec::new();
            set_m6b_tls_overrides(125, 17);
            if is_fp17 {
                emit_fp17_620_ex(&mut |r| rows.push(r), false, 39, 56, 12, 41, 33, 0, 0, 0, 0);
            } else {
                emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, 39, 56, 12, 40, 32, 0, 0, 0, 0);
            }
            set_m6b_tls_overrides(0, 0);
            let eb = m6_erase_bits_e1(is_fp17, 17);
            let mut y_in = [alloy_primitives::U256::ZERO; 64];
            for s in 0..64 {
                if is_fp17 {
                    let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                    let sum = p3.1.overflowing_add(bt.b[s]);
                    y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                } else {
                    let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                    let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                    y_in[s] = v1_s.mul_mod(w, p_secp);
                }
            }
            let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
            let mut sx = xof_seeded(format!("w2-{tag}").as_bytes());
            let mut sim = Simulator::new(620, 65536, &mut sx);
            pack_u256(&bt.a, &q0_256, &mut sim.bits);
            pack_u256(&bt.b, &q256_512, &mut sim.bits);
            pack_u256(v_src, &r_full, &mut sim.qubits);
            pack_u256(&y_in, &y_full, &mut sim.qubits);
            pack_u256(r_src, &p_lo, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
            sim.qubits[619] = sm;
            let mut hmr = Vec::with_capacity(17);
            for (j, &b_id) in eb.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                sim.qubits[125 + j] = m;
                hmr.push([12, 125 + j as u16, b_id, NONE]);
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &hmr);
            sim_rows(&mut sim, &mut st, &rows);
            let mut r_all = p_lo.clone();
            r_all.extend(125..142u16);
            let gr = unpack_u256(&r_all, &sim.qubits);
            let gv = unpack_u256(&r_full, &sim.qubits);
            let gy = unpack_u256(&y_full, &sim.qubits);
            let (mut vb, mut ab, mut cb) = (0usize, 0usize, 0usize);
            for s in 0..64 { if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] { vb += 1; } }
            if (sim.qubits[619] ^ sm) != 0 { ab += 1; }
            for q in 142..249 { if sim.qubits[q] != 0 { ab += 1; } }
            let pb = sim.phase.count_ones() as usize;
            for b_id in 512..65536 { if sim.bits[b_id] != 0 { cb += 1; } }
            eprintln!("  [CERT] {:<35} | shots=  64 | val_bad={vb} anc_bad={ab} ph_bad={pb} cl_bad={cb}", tag);
            assert_eq!((vb, ab, pb, cb), (0, 0, 0, 0), "{tag} FAILED!");
        }
    }

    set_w2(1, 1, 1, 1, 1);
    eprintln!("[DONE] test_optb_wave2_ab_final elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_optb_wave2_certs_4096() {
    use super::bigscan_e1_fp17_626::set_m6b_tls_overrides;
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_RNSY_W2,
        DEV_F18_SPV25_FAST,
    };
    use super::cuts_walkscans_e19::{
        emit_bp_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_ODD_SCALE,
    };
    use super::walkpair_k5::W3_ENTRY_HMR_E18_620;
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);

    let set_w2 = |odd: u8, inj: u8, w3: u8, spill: u8, f18w2: u8| {
        DEV_SCANBP_ODD_SCALE.store(odd, Ordering::Relaxed);
        DEV_OPTB_W2_INJ.store(inj, Ordering::Relaxed);
        DEV_PRIME_INJECT_W3.store(w3, Ordering::Relaxed);
        DEV_SCAN_PUBLIC_SPILL.store(spill, Ordering::Relaxed);
        DEV_F18_RNSY_W2.store(f18w2, Ordering::Relaxed);
    };
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();

    eprintln!("\n================ WAVE 2 4,096-SHOT REAL EC CERTS + BREAK CONTROLS ================");

    // 1. ScanBp_620 (paired M7B seed + 3 break controls!)
    {
        let batches = gen_real_batches(64, b"opta-scani-bp-620-4096-v1");
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let bp_out: Vec<u16> = (238..256).collect();
        let run_bp = |tag: &str, odd: u8, inj: u8, w3: u8, spill: u8, nb: usize| -> (usize, usize, usize, usize) {
            set_w2(odd, inj, w3, spill, 1);
            let mut rows = Vec::new();
            emit_bp_620(&mut |r| rows.push(r), 38, 58, 42, 32, 6, 2);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q}");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let n_thr = 4usize.min(nb).max(1);
            let chunk_sz = (nb + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz;
                    let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q256_494, q494_619, bp_out) =
                        (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &bp_out);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w2-bp-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                            pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                            pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut lam_all = q256_494.clone();
                            lam_all.extend_from_slice(bp_out);
                            let glam = unpack_u256(&lam_all, &sim.qubits);
                            let gr = unpack_u256(q0_131, &sim.qubits);
                            let gv = unpack_u256(q494_619, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            eprintln!("  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={} cl_bad={} | max_q={}", tag, nb * 64, tot.0, tot.1, tot.2, tot.3, max_q);
            tot
        };
        let (v, a, p, c) = run_bp("ScanBp_620_WAVE2_ALL(spill1)", 1, 1, 1, 1, 64);
        assert_eq!((a, p, c), (0, 0, 0));
        assert!(v <= 2, "ScanBp Wave2 val_bad={v}!");
        let (b1, _, _, _) = run_bp("NEG_CTRL_BP_ODD_SCALE_BREAK", 2, 1, 1, 1, 1);
        assert!(b1 > 0, "BP odd_scale break not caught!");
        let (b2, _, _, _) = run_bp("NEG_CTRL_BP_SPILL_BREAK", 1, 1, 1, 3, 1);
        assert!(b2 > 0, "BP spill break not caught!");
        let (b3, _, _, _) = run_bp("NEG_CTRL_BP_PRIME_INJ_W3_BREAK", 1, 1, 2, 1, 1);
        assert!(b3 > 0, "BP prime_inject w3 break not caught!");
    }

    // 2. E5_620 (paired M7A seed + 2 break controls!)
    {
        let batches = gen_real_batches(64, b"opta-e5-620-4096-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        let run_e5 = |tag: &str, inj: u8, w3: u8, spill: u8, nb: usize| -> (usize, usize, usize, usize) {
            set_w2(1, inj, w3, spill, 1);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), 40, 62, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q}");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let n_thr = 4usize.min(nb).max(1);
            let chunk_sz = (nb + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz;
                    let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) =
                        (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w2-e5-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, r_full, &mut sim.qubits);
                            pack_u256(&bt.y10, y_full, &mut sim.qubits);
                            pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone();
                            v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            eprintln!("  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={} cl_bad={} | max_q={}", tag, nb * 64, tot.0, tot.1, tot.2, tot.3, max_q);
            tot
        };
        let (v, a, p, c) = run_e5("E5_620_WAVE2_ALL(spill1)", 1, 1, 1, 64);
        assert_eq!((a, p, c), (0, 0, 0));
        assert!(v <= 2, "E5 Wave2 val_bad={v}!");
        let (b1, _, _, _) = run_e5("NEG_CTRL_E5_SPILL_BREAK", 1, 1, 3, 1);
        assert!(b1 > 0, "E5 spill break not caught!");
        let (b2, _, _, _) = run_e5("NEG_CTRL_E5_PRIME_INJ_W3_BREAK", 1, 2, 1, 1);
        assert!(b2 > 0, "E5 prime_inject w3 break not caught!");
    }

    // 3. F18_620 (paired M7A seed + break control!)
    {
        let batches = gen_real_batches(64, b"opta-f18-620-4096-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_f18(20);
        let run_f18 = |tag: &str, f18w2: u8, spill: u8, nb: usize| -> (usize, usize, usize, usize) {
            set_w2(1, 1, 1, spill, f18w2);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20);
            set_m6_f18_ctr_tls(4);
            emit_f18_620_ex(&mut |r| rows.push(r), 40, 58, 13, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            set_m6_f18_ctr_tls(0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q}");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let n_thr = 4usize.min(nb).max(1);
            let chunk_sz = (nb + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz;
                    let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) =
                        (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w2-f18-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, r_full, &mut sim.qubits);
                            pack_u256(&bt.lam, y_full, &mut sim.qubits);
                            pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone();
                            v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gy[s] != bt.lam[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            eprintln!("  [CERT] {:<35} | shots={:>4} | val_bad={:>3} anc_bad={} ph_bad={} cl_bad={} | max_q={}", tag, nb * 64, tot.0, tot.1, tot.2, tot.3, max_q);
            tot
        };
        let (v, a, p, c) = run_f18("F18_620_WAVE2_ALL(spill1)", 1, 1, 64);
        assert_eq!((a, p, c), (0, 0, 0));
        assert!(v <= 2, "F18 Wave2 val_bad={v}!");
        let (b1, _, _, _) = run_f18("NEG_CTRL_F18_SPILL_BREAK", 1, 3, 1);
        assert!(b1 > 0, "F18 spill break not caught!");
    }

    set_w2(1, 1, 1, 1, 1);
    eprintln!("[DONE] test_optb_wave2_certs_4096 elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

// ============================================================================
// PART 7 (WAVE 3): DEEP SCAN INNER-LOOP COMPRESSION (`-47M..-56M` FINAL!)
//   1. `LEVER_SCANB_W3_BLOCKS`: `ScanB_620` 630 -> 444/404/374/346 blk + outer-25% `top28` (`shift_y_2p42`)
//   2. `LEVER_ASYM_V2_DV3`: `quad_v2` + `dv=3 UNSGN + minimax Yctr` + `Shared-D SGN` + `Phase=5` across ALL 6 ASYM scans!
// ============================================================================

#[test]
fn test_wave3_scanb_4096_and_final() {
    use super::cuts_walkscans_e19::{
        emit_b_620_630blk, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_BREAK, DEV_SCANB_W3_MODE,
    };
    use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
    use super::walkpair_k5::W1_ENTRY_HMR_E18_620;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);

    eprintln!("\n================ WAVE 3A: ScanB_620 BLOCK SCHEDULE + OUTER-25% top28 (4,096-SHOT REAL EC + FINAL) ================");
    let batches = gen_real_batches(64, b"opta-scanb-620-4096-v1");
    let (mut p0_raw, _) = decode_patch0_and_patch15_626();
    transform_patch0_628(&mut p0_raw);
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let q0_131: Vec<u16> = (0..131).collect();
    let q494_619: Vec<u16> = (494..619).collect();
    let b_out: Vec<u16> = (238..256).collect();

    let dy_s_batches: Vec<[alloy_primitives::U256; 64]> = batches
        .iter()
        .enumerate()
        .map(|(bi, bt)| {
            let mut sx = xof_seeded(format!("w3-p0-{bi}").as_bytes());
            let mut sim = Simulator::new(620, 65536, &mut sx);
            pack_u256(&bt.a, &q0_256, &mut sim.bits);
            pack_u256(&bt.b, &q256_512, &mut sim.bits);
            pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
            pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &p0_raw);
            unpack_u256(&q256_512, &sim.qubits)
        })
        .collect();

    let eval_scanb = |tag: &str, mode: u8, brk: u8, nb: usize, do_final: bool, base_final: u64| -> (usize, usize, usize, usize, u64) {
        DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
        DEV_SCANB_W3_BREAK.store(brk, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_b_620_630blk(&mut |r| rows.push(r));
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q}");
        let raw_ops = rows.len() as u64;
        let raw_ccx = rows.iter().filter(|r| r[0] == 13).count() as u64;

        let rows_ref = &rows[..];
        let b_ref = &batches[..nb];
        let dy_ref = &dy_s_batches[..nb];
        let n_thr = 4usize.min(nb).max(1);
        let chunk_sz = (nb + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz;
                let hi = (lo + chunk_sz).min(nb);
                if lo >= hi { continue; }
                let (q0_256, q256_512, q0_131, q494_619, b_out) =
                    (&q0_256, &q256_512, &q0_131, &q494_619, &b_out);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0usize, 0usize, 0usize, 0usize);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let dy_s = &dy_ref[bi];
                        let mut sx = xof_seeded(format!("w3-scanb-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                        pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                        pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr = Vec::with_capacity(18);
                        for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[238 + j] = m;
                            hmr.push([12, 238 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr);
                        let snap_r = sim.qubits[0..131].to_vec();
                        let snap_y = sim.qubits[256..494].to_vec();
                        let snap_v = sim.qubits[494..620].to_vec();
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let got_hi = unpack_u256(b_out, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                            if got_hi[s] != exp_hi {
                                vb += 1; hm &= !(1u64 << s);
                            }
                        }
                        for (idx, q) in (0..131).enumerate() { if ((sim.qubits[q] ^ snap_r[idx]) & hm) != 0 { ab += 1; } }
                        for (idx, q) in (256..494).enumerate() { if ((sim.qubits[q] ^ snap_y[idx]) & hm) != 0 { ab += 1; } }
                        for (idx, q) in (494..620).enumerate() { if ((sim.qubits[q] ^ snap_v[idx]) & hm) != 0 { ab += 1; } }
                        for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 {
                            if (14400..17060).contains(&b_id) { continue; }
                            if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                        }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        drop(rows);
        let fin = if do_final {
            let st = run_exact_final_pipeline_stream(|out| emit_b_620_630blk(out));
            let df = if base_final == 0 { 0.0 } else { (st.final_ops as i64 - base_final as i64) as f64 / 1e6 };
            eprintln!(
                "  [W3-SCANB] {:<32} | 4096: val={:>3} anc={} ph={} cl={} (est9024={:5.2}) | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                tag, tot.0, tot.1, tot.2, tot.3, tot.0 as f64 * 9024.0 / (nb * 64) as f64,
                st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, df,
            );
            st.final_ops
        } else {
            eprintln!(
                "  [W3-SCANB] {:<32} | {:>4}: val={:>3} anc={} ph={} cl={} (est9024={:5.2}) | RAW={:6.2}M (ccx={:5.2}M)",
                tag, nb * 64, tot.0, tot.1, tot.2, tot.3, tot.0 as f64 * 9024.0 / (nb * 64) as f64,
                raw_ops as f64 / 1e6, raw_ccx as f64 / 1e6,
            );
            0
        };
        (tot.0, tot.1, tot.2, tot.3, fin)
    };

    let (v0, a0, p0, c0, f0) = eval_scanb("M0_630blk_all_t29_w46(BASE)", 0, 0, 64, true, 0);
    assert_eq!((a0, p0, c0), (0, 0, 0));
    let (_v1, a1, p1, c1, _f1) = eval_scanb("M1_444blk_all_t29_w44", 1, 0, 64, true, f0);
    assert_eq!((a1, p1, c1), (0, 0, 0));
    let (_v2, a2, p2, c2, _f2) = eval_scanb("M2_404blk_all_t29_w44", 2, 0, 64, true, f0);
    assert_eq!((a2, p2, c2), (0, 0, 0));
    let (_v3, a3, p3, c3, _f3) = eval_scanb("M3_374blk_t18b_t28_yb37", 3, 0, 64, true, f0);
    assert_eq!((a3, p3, c3), (0, 0, 0));
    let (_v4, a4, p4, c4, _f4) = eval_scanb("M4_374blk_t18b_t28_yb38", 4, 0, 64, false, f0);
    assert_eq!((a4, p4, c4), (0, 0, 0));
    let (_v5, a5, p5, c5, _f5) = eval_scanb("M5_346blk_t18b_b40_yb38", 5, 0, 64, true, f0);
    assert_eq!((a5, p5, c5), (0, 0, 0));
    let (vb, _, _, _, _) = eval_scanb("NEG_CTRL_SCANB_W3_BREAK1", 3, 1, 2, false, f0);
    assert!(vb > 0, "SCANB_W3_BREAK=1 NOT CAUGHT! v0={v0}");

    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
    DEV_SCANB_W3_MODE.store(1, Ordering::Relaxed);
    eprintln!("[DONE] test_wave3_scanb_4096_and_final elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave3_asym_v2_4096_and_final() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_RNSY_W2, DEV_F18_SPV25_FAST,
    };
    use super::cuts_walkscans_e19::{
        emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_ODD_SCALE, DEV_SCANI_ASYM_MODE,
    };
    use super::scan_compress_lab::{DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    // Lock clean Wave 2 defaults (spill=0, f18_rnsy_w2=0!)
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_F18_RNSY_W2.store(0, Ordering::Relaxed);
    DEV_SCANBP_ODD_SCALE.store(1, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);

    eprintln!("\n================ WAVE 3B: ASYM V2 (quad_v2 + dv=3 UNSGN + minimax Yctr) 4,096-SHOT + FINAL ================");
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();

    // 1. F18_620 4,096-shot real EC (`v2 = 0` vs `v2 = 1` vs `v2 = 2` vs `v2 = 3` vs `v2 = 4`) + exact FINAL!
    {
        let batches = gen_real_batches(64, b"opta-f18-620-4096-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_f18(20);
        let mut f_base = 0u64;
        for &(tag, v2, nb, do_fin) in &[
            ("F18_620_W2_V1(BASE)", 0u8, 64usize, true),
            ("F18_620_W3_V2=1(quad_v2_dv2)", 1, 64, true),
            ("F18_620_W3_V2=2(dv3_UNSGN_optY)", 2, 64, true),
            ("F18_620_W3_V2=3(dv3_SGN_P5)", 3, 64, false),
            ("F18_620_W3_V2=4(Mode2_SGN_P5)", 4, 64, true),
        ] {
            DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
            emit_f18_620_ex(&mut |r| rows.push(r), 40, 58, 13, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
            let raw_ops = rows.len() as u64;
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let n_thr = 8usize.min(nb).max(1);
            let chunk_sz = (nb + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w3-f18-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, r_full, &mut sim.qubits);
                            pack_u256(&bt.lam, y_full, &mut sim.qubits);
                            pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gy[s] != bt.lam[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            if do_fin {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
                    emit_f18_620_ex(out, 40, 58, 13, 64, 42, 32, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
                });
                if f_base == 0 { f_base = st.final_ops; }
                eprintln!(
                    "  [W3-F18]   {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - f_base as i64) as f64 / 1e6,
                );
            } else {
                eprintln!("  [W3-F18]   {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M", tag, tot.0, raw_ops as f64 / 1e6);
            }
        }
    }

    // 2. E5_620 4,096-shot real EC (`v2 = 0, 2, 4`) + exact FINAL!
    {
        let batches = gen_real_batches(64, b"opta-e5-620-4096-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        let mut e5_base = 0u64;
        for &(tag, v2) in &[
            ("E5_620_W2_V1(BASE)", 0u8),
            ("E5_620_W3_V2=2(dv3_UNSGN_optY)", 2u8),
            ("E5_620_W3_V2=4(Mode2_SGN_P5)", 4u8),
        ] {
            DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), 40, 62, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let chunk_sz = 8usize;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..8 {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w3-e5-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, r_full, &mut sim.qubits);
                            pack_u256(&bt.y10, y_full, &mut sim.qubits);
                            pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            let st = run_exact_final_pipeline_stream(|out| {
                set_m6b_tls_overrides(131, 20);
                emit_e5_scan_dp_620_cfg(out, 40, 62, 64, 42, 32, 0, 0, 0, 0);
                set_m6b_tls_overrides(0, 0);
            });
            if e5_base == 0 { e5_base = st.final_ops; }
            eprintln!(
                "  [W3-E5]    {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                tag, tot.0, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                (st.final_ops as i64 - e5_base as i64) as f64 / 1e6,
            );
        }
    }

    // 3. ScanBp_620 & ScanI_620 4,096-shot real EC + exact FINAL (`v2 = 0` vs `v2 = 2`)!
    {
        let batches = gen_real_batches(64, b"opta-scani-bp-620-4096-v1");
        let p_secp = secp_curve().modulus;
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        for &(scan_name, is_i) in &[("ScanBp_620", false), ("ScanI_620", true)] {
            let mut base_fin = 0u64;
            for &(suf, v2) in &[("W2_V1(BASE)", 0u8), ("W3_V2=2(dv3_UNSGN)", 2u8)] {
                let tag = format!("{scan_name}_{suf}");
                let tag_ref = tag.as_str();
                DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
                let mut rows = Vec::new();
                if is_i { emit_i_620(&mut |r| rows.push(r), 40, 60, 43, 33, 6); }
                else    { emit_bp_620(&mut |r| rows.push(r), 38, 58, 42, 32, 6, 2); }
                let rows_ref = &rows[..];
                let b_ref = &batches[..];
                let tot = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..4 {
                        let lo = t * 16; let hi = lo + 16;
                        let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                            (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                        hs.push(sc.spawn(move || {
                            let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                            for bi in lo..hi {
                                let bt = &b_ref[bi];
                                let mut sx = xof_seeded(format!("w3-ibp-{tag_ref}-{bi}").as_bytes());
                                let mut sim = Simulator::new(620, 65536, &mut sx);
                                pack_u256(&bt.a, q0_256, &mut sim.bits);
                                pack_u256(&bt.b, q256_512, &mut sim.bits);
                                if is_i {
                                    let mut u1 = [alloy_primitives::U256::ZERO; 64];
                                    for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                                    pack_u256(&u1, q0_256, &mut sim.qubits);
                                    pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                                    let mut hmr = Vec::with_capacity(18);
                                    for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                                        let mut m = 0u64;
                                        for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                        sim.qubits[494 + j] = m;
                                        hmr.push([12, 494 + j as u16, b_id, NONE]);
                                    }
                                    let mut st = SimExecState::new();
                                    sim_rows(&mut sim, &mut st, &hmr);
                                    sim_rows(&mut sim, &mut st, rows_ref);
                                    let gl = unpack_u256(q256_512, &sim.qubits);
                                    let gu = unpack_u256(q0_256, &sim.qubits);
                                    let mut hm = u64::MAX;
                                    for s in 0..64 {
                                        if gl[s] != bt.lam[s] || gu[s] != u1[s] {
                                            vb += 1; hm &= !(1u64 << s);
                                        }
                                    }
                                    for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                    pb += (sim.phase & hm).count_ones() as usize;
                                    for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                                } else {
                                    pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                                    pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                                    pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                                    let mut sm = 0u64;
                                    for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                                    sim.qubits[619] = sm;
                                    let mut hmr = Vec::with_capacity(18);
                                    for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                        let mut m = 0u64;
                                        for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                        sim.qubits[238 + j] = m;
                                        hmr.push([12, 238 + j as u16, b_id, NONE]);
                                    }
                                    let mut st = SimExecState::new();
                                    sim_rows(&mut sim, &mut st, &hmr);
                                    sim_rows(&mut sim, &mut st, rows_ref);
                                    let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                                    let glam = unpack_u256(&lam_all, &sim.qubits);
                                    let gr = unpack_u256(q0_131, &sim.qubits);
                                    let gv = unpack_u256(q494_619, &sim.qubits);
                                    let mut hm = u64::MAX;
                                    for s in 0..64 {
                                        if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] {
                                            vb += 1; hm &= !(1u64 << s);
                                        }
                                    }
                                    if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                                    for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                    pb += (sim.phase & hm).count_ones() as usize;
                                    for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                                }
                            }
                            (vb, ab, pb, cb)
                        }));
                    }
                    let mut tot = (0, 0, 0, 0);
                    for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                    tot
                });
                drop(rows);
                assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
                let st = run_exact_final_pipeline_stream(|out| {
                    if is_i { emit_i_620(out, 40, 60, 43, 33, 6); }
                    else    { emit_bp_620(out, 38, 58, 42, 32, 6, 2); }
                });
                if base_fin == 0 { base_fin = st.final_ops; }
                eprintln!(
                    "  [W3-IBP]   {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            }
        }
    }

    // 4. E1_620 & Fp17_620 4,096-shot real EC + exact FINAL (`v2 = 0` vs `v2 = 2`)!
    {
        let batches = gen_real_batches(64, b"opta-e1-fp17-620-4096-v1");
        let curve = secp_curve();
        let p_secp = curve.modulus;
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        for &(scan_name, is_fp17) in &[("E1_620", false), ("Fp17_620", true)] {
            let eb = m6_erase_bits_e1(is_fp17, 17);
            let mut base_fin = 0u64;
            for &(suf, v2) in &[("W2_V1(BASE)", 0u8), ("W3_V2=2(dv3_UNSGN)", 2u8)] {
                let tag = format!("{scan_name}_{suf}");
                let tag_ref = tag.as_str();
                DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
                let mut rows = Vec::new();
                set_m6b_tls_overrides(125, 17);
                if is_fp17 { emit_fp17_620_ex(&mut |r| rows.push(r), false, 39, 56, 12, 41, 33, 0, 0, 0, 0); }
                else       { emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, 39, 56, 12, 40, 32, 0, 0, 0, 0); }
                set_m6b_tls_overrides(0, 0);
                let rows_ref = &rows[..];
                let b_ref = &batches[..];
                let tot = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..4 {
                        let lo = t * 16; let hi = lo + 16;
                        let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                            (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                        hs.push(sc.spawn(move || {
                            let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                            for bi in lo..hi {
                                let bt = &b_ref[bi];
                                let mut y_in = [alloy_primitives::U256::ZERO; 64];
                                for s in 0..64 {
                                    if is_fp17 {
                                        let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                        let sum = p3.1.overflowing_add(bt.b[s]);
                                        y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                                    } else {
                                        let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                                        let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                                        y_in[s] = v1_s.mul_mod(w, p_secp);
                                    }
                                }
                                let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
                                let mut sx = xof_seeded(format!("w3-e1fp-{tag_ref}-{bi}").as_bytes());
                                let mut sim = Simulator::new(620, 65536, &mut sx);
                                pack_u256(&bt.a, q0_256, &mut sim.bits);
                                pack_u256(&bt.b, q256_512, &mut sim.bits);
                                pack_u256(v_src, r_full, &mut sim.qubits);
                                pack_u256(&y_in, y_full, &mut sim.qubits);
                                pack_u256(r_src, p_lo, &mut sim.qubits);
                                let mut sm = 0u64;
                                for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
                                sim.qubits[619] = sm;
                                let mut hmr = Vec::with_capacity(17);
                                for (j, &b_id) in eb.iter().enumerate() {
                                    let mut m = 0u64;
                                    for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                                    sim.qubits[125 + j] = m;
                                    hmr.push([12, 125 + j as u16, b_id, NONE]);
                                }
                                let mut st = SimExecState::new();
                                sim_rows(&mut sim, &mut st, &hmr);
                                sim_rows(&mut sim, &mut st, rows_ref);
                                let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                                let gr = unpack_u256(&r_all, &sim.qubits);
                                let gv = unpack_u256(r_full, &sim.qubits);
                                let gy = unpack_u256(y_full, &sim.qubits);
                                let mut hm = u64::MAX;
                                for s in 0..64 {
                                    if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] {
                                        vb += 1; hm &= !(1u64 << s);
                                    }
                                }
                                if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                                for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                pb += (sim.phase & hm).count_ones() as usize;
                                for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                            }
                            (vb, ab, pb, cb)
                        }));
                    }
                    let mut tot = (0, 0, 0, 0);
                    for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                    tot
                });
                drop(rows);
                assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(125, 17);
                    if is_fp17 { emit_fp17_620_ex(out, false, 39, 56, 12, 41, 33, 0, 0, 0, 0); }
                    else       { emit_e1_scan_d_620_ex(out, false, 39, 56, 12, 40, 32, 0, 0, 0, 0); }
                    set_m6b_tls_overrides(0, 0);
                });
                if base_fin == 0 { base_fin = st.final_ops; }
                eprintln!(
                    "  [W3-E1FP]  {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            }
        }
    }

    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    eprintln!("[DONE] test_wave3_asym_v2_4096_and_final elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave3_job3_ibp_e1fp_scanb8k() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_f18_626::DEV_F18_RNSY_W2;
    use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
    use super::cuts_walkscans_e19::{
        emit_b_620_630blk, emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE,
        DEV_SCANBP_ODD_SCALE, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_BREAK, DEV_SCANB_W3_MODE,
        DEV_SCANI_ASYM_MODE,
    };
    use super::scan_compress_lab::{DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W1_ENTRY_HMR_E18_620, W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_F18_RNSY_W2.store(0, Ordering::Relaxed);
    DEV_SCANBP_ODD_SCALE.store(1, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);

    eprintln!("\n================ WAVE 3 JOB 3: 4/4 E2E BREAKS + ScanBp/ScanI/E1/Fp17 V2=2 + ScanB M5 8,192-SHOT CONFIRM ================");
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let curve = secp_curve();
    let p_secp = curve.modulus;

    // 1. E2E Negative Controls (`4/4` breaks on `E1_620`, `64` shots each!)
    {
        let batches = gen_real_batches(1, b"w3-e1-negctrl-v1");
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        let eb = m6_erase_bits_e1(false, 17);
        let bt = &batches[0];
        let mut y_in = [alloy_primitives::U256::ZERO; 64];
        for s in 0..64 {
            let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
            let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
            y_in[s] = v1_s.mul_mod(w, p_secp);
        }
        for &(brk, v2) in &[(1u8, 2u8), (2, 2), (3, 4), (4, 2)] {
            DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
            DEV_SCAN_ASYM_V2_BREAK.store(brk, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(125, 17);
            emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, 39, 56, 12, 40, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);
            let mut sx = xof_seeded(format!("w3-e1-brk{brk}").as_bytes());
            let mut sim = Simulator::new(620, 65536, &mut sx);
            pack_u256(&bt.a, &q0_256, &mut sim.bits);
            pack_u256(&bt.b, &q256_512, &mut sim.bits);
            pack_u256(&bt.v1, &r_full, &mut sim.qubits);
            pack_u256(&y_in, &y_full, &mut sim.qubits);
            pack_u256(&bt.r1, &p_lo, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
            sim.qubits[619] = sm;
            let mut hmr = Vec::with_capacity(17);
            for (j, &b_id) in eb.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if bt.r1[s].bit(114 + j) { m |= 1u64 << s; } }
                sim.qubits[125 + j] = m;
                hmr.push([12, 125 + j as u16, b_id, NONE]);
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &hmr);
            sim_rows(&mut sim, &mut st, &rows);
            let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
            let gr = unpack_u256(&r_all, &sim.qubits);
            let gv = unpack_u256(&r_full, &sim.qubits);
            let gy = unpack_u256(&y_full, &sim.qubits);
            let mut vb = 0usize; let mut ab = 0usize;
            for s in 0..64 {
                if gr[s] != bt.r1[s] || gv[s] != bt.v1[s] || gy[s] != y_in[s] { vb += 1; }
            }
            for q in 142..249 { if sim.qubits[q] != 0 { ab += 1; } }
            eprintln!("  [W3-BRK]   E1_620_V2={v2}_BREAK={brk}          |   64: val={vb:>3} anc_wires={ab:>3} (CAUGHT={})", vb > 0 || ab > 0);
            assert!(vb > 0 || ab > 0, "E2E ASYM_V2_BREAK={brk} NOT CAUGHT!");
        }
    }

    // 2. ScanBp_620 & ScanI_620 `4,096`-shot real EC + exact FINAL (`v2 = 0` vs `v2 = 2`)
    {
        let batches = gen_real_batches(64, b"opta-scani-bp-620-4096-v1");
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        for &(scan_name, is_i) in &[("ScanBp_620", false), ("ScanI_620", true)] {
            let mut base_fin = 0u64;
            for &(suf, v2) in &[("W2_V1(BASE)", 0u8), ("W3_V2=2(dv3_UNSGN)", 2u8)] {
                let tag = format!("{scan_name}_{suf}");
                let tag_ref = tag.as_str();
                DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
                let mut rows = Vec::new();
                if is_i { emit_i_620(&mut |r| rows.push(r), 40, 60, 43, 33, 6); }
                else    { emit_bp_620(&mut |r| rows.push(r), 38, 58, 42, 32, 6, 2); }
                let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
                assert!(max_q <= 619, "{tag}: max_q={max_q}");
                let rows_ref = &rows[..];
                let b_ref = &batches[..];
                let tot = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..4 {
                        let lo = t * 16; let hi = lo + 16;
                        let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                            (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                        hs.push(sc.spawn(move || {
                            let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                            for bi in lo..hi {
                                let bt = &b_ref[bi];
                                let mut sx = xof_seeded(format!("w3j3-ibp-{tag_ref}-{bi}").as_bytes());
                                let mut sim = Simulator::new(620, 65536, &mut sx);
                                pack_u256(&bt.a, q0_256, &mut sim.bits);
                                pack_u256(&bt.b, q256_512, &mut sim.bits);
                                if is_i {
                                    let mut u1 = [alloy_primitives::U256::ZERO; 64];
                                    for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                                    pack_u256(&u1, q0_256, &mut sim.qubits);
                                    pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                                    let mut hmr = Vec::with_capacity(18);
                                    for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                                        let mut m = 0u64;
                                        for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                        sim.qubits[494 + j] = m;
                                        hmr.push([12, 494 + j as u16, b_id, NONE]);
                                    }
                                    let mut st = SimExecState::new();
                                    sim_rows(&mut sim, &mut st, &hmr);
                                    sim_rows(&mut sim, &mut st, rows_ref);
                                    let gl = unpack_u256(q256_512, &sim.qubits);
                                    let gu = unpack_u256(q0_256, &sim.qubits);
                                    let mut hm = u64::MAX;
                                    for s in 0..64 {
                                        if gl[s] != bt.lam[s] || gu[s] != u1[s] {
                                            vb += 1; hm &= !(1u64 << s);
                                        }
                                    }
                                    for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                    pb += (sim.phase & hm).count_ones() as usize;
                                    for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                                } else {
                                    pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                                    pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                                    pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                                    let mut sm = 0u64;
                                    for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                                    sim.qubits[619] = sm;
                                    let mut hmr = Vec::with_capacity(18);
                                    for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                        let mut m = 0u64;
                                        for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                        sim.qubits[238 + j] = m;
                                        hmr.push([12, 238 + j as u16, b_id, NONE]);
                                    }
                                    let mut st = SimExecState::new();
                                    sim_rows(&mut sim, &mut st, &hmr);
                                    sim_rows(&mut sim, &mut st, rows_ref);
                                    let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                                    let glam = unpack_u256(&lam_all, &sim.qubits);
                                    let gr = unpack_u256(q0_131, &sim.qubits);
                                    let gv = unpack_u256(q494_619, &sim.qubits);
                                    let mut hm = u64::MAX;
                                    for s in 0..64 {
                                        if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] {
                                            vb += 1; hm &= !(1u64 << s);
                                        }
                                    }
                                    if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                                    for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                    pb += (sim.phase & hm).count_ones() as usize;
                                    for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                                }
                            }
                            (vb, ab, pb, cb)
                        }));
                    }
                    let mut tot = (0, 0, 0, 0);
                    for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                    tot
                });
                drop(rows);
                assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
                let st = run_exact_final_pipeline_stream(|out| {
                    if is_i { emit_i_620(out, 40, 60, 43, 33, 6); }
                    else    { emit_bp_620(out, 38, 58, 42, 32, 6, 2); }
                });
                if base_fin == 0 { base_fin = st.final_ops; }
                eprintln!(
                    "  [W3-IBP]   {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            }
        }
    }

    // 3. E1_620 & Fp17_620 `4,096`-shot real EC + exact FINAL (`v2 = 0` vs `v2 = 2`)
    {
        let batches = gen_real_batches(64, b"opta-e1-fp17-620-4096-v1");
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        for &(scan_name, is_fp17) in &[("E1_620", false), ("Fp17_620", true)] {
            let eb = m6_erase_bits_e1(is_fp17, 17);
            let mut base_fin = 0u64;
            for &(suf, v2) in &[("W2_V1(BASE)", 0u8), ("W3_V2=2(dv3_UNSGN)", 2u8)] {
                let tag = format!("{scan_name}_{suf}");
                let tag_ref = tag.as_str();
                DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
                let mut rows = Vec::new();
                set_m6b_tls_overrides(125, 17);
                if is_fp17 { emit_fp17_620_ex(&mut |r| rows.push(r), false, 39, 56, 12, 41, 33, 0, 0, 0, 0); }
                else       { emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, 39, 56, 12, 40, 32, 0, 0, 0, 0); }
                set_m6b_tls_overrides(0, 0);
                let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
                assert!(max_q <= 619, "{tag}: max_q={max_q}");
                let rows_ref = &rows[..];
                let b_ref = &batches[..];
                let tot = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..4 {
                        let lo = t * 16; let hi = lo + 16;
                        let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                            (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                        hs.push(sc.spawn(move || {
                            let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                            for bi in lo..hi {
                                let bt = &b_ref[bi];
                                let mut y_in = [alloy_primitives::U256::ZERO; 64];
                                for s in 0..64 {
                                    if is_fp17 {
                                        let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                        let sum = p3.1.overflowing_add(bt.b[s]);
                                        y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                                    } else {
                                        let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                                        let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                                        y_in[s] = v1_s.mul_mod(w, p_secp);
                                    }
                                }
                                let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
                                let mut sx = xof_seeded(format!("w3j3-e1fp-{tag_ref}-{bi}").as_bytes());
                                let mut sim = Simulator::new(620, 65536, &mut sx);
                                pack_u256(&bt.a, q0_256, &mut sim.bits);
                                pack_u256(&bt.b, q256_512, &mut sim.bits);
                                pack_u256(v_src, r_full, &mut sim.qubits);
                                pack_u256(&y_in, y_full, &mut sim.qubits);
                                pack_u256(r_src, p_lo, &mut sim.qubits);
                                let mut sm = 0u64;
                                for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
                                sim.qubits[619] = sm;
                                let mut hmr = Vec::with_capacity(17);
                                for (j, &b_id) in eb.iter().enumerate() {
                                    let mut m = 0u64;
                                    for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                                    sim.qubits[125 + j] = m;
                                    hmr.push([12, 125 + j as u16, b_id, NONE]);
                                }
                                let mut st = SimExecState::new();
                                sim_rows(&mut sim, &mut st, &hmr);
                                sim_rows(&mut sim, &mut st, rows_ref);
                                let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                                let gr = unpack_u256(&r_all, &sim.qubits);
                                let gv = unpack_u256(r_full, &sim.qubits);
                                let gy = unpack_u256(y_full, &sim.qubits);
                                let mut hm = u64::MAX;
                                for s in 0..64 {
                                    if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] {
                                        vb += 1; hm &= !(1u64 << s);
                                    }
                                }
                                if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                                for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                pb += (sim.phase & hm).count_ones() as usize;
                                for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                            }
                            (vb, ab, pb, cb)
                        }));
                    }
                    let mut tot = (0, 0, 0, 0);
                    for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                    tot
                });
                drop(rows);
                assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(125, 17);
                    if is_fp17 { emit_fp17_620_ex(out, false, 39, 56, 12, 41, 33, 0, 0, 0, 0); }
                    else       { emit_e1_scan_d_620_ex(out, false, 39, 56, 12, 40, 32, 0, 0, 0, 0); }
                    set_m6b_tls_overrides(0, 0);
                });
                if base_fin == 0 { base_fin = st.final_ops; }
                eprintln!(
                    "  [W3-E1FP]  {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            }
        }
    }

    // 4. Independent Fresh-Seed `8,192`-Shot Real-EC Paired Confirmation on `ScanB_620` `M0` vs `M5`!
    {
        let batches = gen_real_batches(128, b"w3-scanb-m5-8192-confirm-v1");
        let (mut p0_raw, _) = decode_patch0_and_patch15_626();
        transform_patch0_628(&mut p0_raw);
        let q0_131: Vec<u16> = (0..131).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let b_out: Vec<u16> = (238..256).collect();
        let dy_s_batches: Vec<[alloy_primitives::U256; 64]> = batches
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w3-p0-8k-{bi}").as_bytes());
                let mut sim = Simulator::new(620, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();
        for &(tag, mode) in &[("M0_630blk(BASE_8K)", 0u8), ("M5_346blk_t18b_b40_yb38(8K)", 5u8)] {
            DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_b_620_630blk(&mut |r| rows.push(r));
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let dy_ref = &dy_s_batches[..];
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..4 {
                    let lo = t * 32; let hi = lo + 32;
                    let (q0_256, q256_512, q0_131, q494_619, b_out) =
                        (&q0_256, &q256_512, &q0_131, &q494_619, &b_out);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w3-scanb8k-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                            pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                            pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi { vb += 1; hm &= !(1u64 << s); }
                            }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            eprintln!(
                "  [W3-SB8K]  {:<32} | 8192: val={:>3} anc=0 ph=0 cl=0 (est9024={:5.2})",
                tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0
            );
        }
    }

    DEV_SCANB_W3_MODE.store(5, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    eprintln!("[DONE] test_wave3_job3_ibp_e1fp_scanb8k elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave3_e5_4096_only() {
    use super::bigscan_e1_fp17_626::set_m6b_tls_overrides;
    use super::bigscan_e5_626::{emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_RNSY_FAST};
    use super::cuts_walkscans_e19::DEV_OPTB_W2_INJ;
    use super::scan_compress_lab::{DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);

    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let batches = gen_real_batches(64, b"opta-e5-620-4096-v1");
    let r_full: Vec<u16> = (0..131).collect();
    let y_full: Vec<u16> = (258..514).collect();
    let p_lo: Vec<u16> = (514..619).collect();
    let eb = m6_erase_bits_e5(20);
    for &(tag, v2) in &[
        ("E5_620_W2_V1(BASE)", 0u8),
        ("E5_620_W3_V2=2(dv3_UNSGN_optY)", 2u8),
        ("E5_620_W3_V2=4(Mode2_SGN_P5)", 4u8),
    ] {
        DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
        let mut rows = Vec::new();
        set_m6b_tls_overrides(131, 20);
        emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), 40, 62, 64, 42, 32, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
        let raw_ops = rows.len() as u64;
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "{tag}: max_q={max_q}");
        let rows_ref = &rows[..];
        let b_ref = &batches[..];
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..4 {
                let lo = t * 16; let hi = lo + 16;
                let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("w3-e5fix-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r3, r_full, &mut sim.qubits);
                        pack_u256(&bt.y10, y_full, &mut sim.qubits);
                        pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr = Vec::with_capacity(20);
                        for (j, &b_id) in eb.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                            sim.qubits[131 + j] = m;
                            hmr.push([12, 131 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                        let gv = unpack_u256(&v_all, &sim.qubits);
                        let gr = unpack_u256(r_full, &sim.qubits);
                        let gy = unpack_u256(y_full, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] {
                                vb += 1; hm &= !(1u64 << s);
                            }
                        }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
        eprintln!("  [W3-E5FIX] {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M", tag, tot.0, raw_ops as f64 / 1e6);
    }

    // Also classify the 1/4,096 failure on ScanBp_620 W3_V2=2 (FP vs a_frac dv=3 rounding FN!)
    {
        use super::cuts_walkscans_e19::{emit_bp_620, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_ODD_SCALE};
        use super::walkpair_k5::W3_ENTRY_HMR_E18_620;
        DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
        DEV_SCANBP_ODD_SCALE.store(1, Ordering::Relaxed);
        let batches = gen_real_batches(64, b"opta-scani-bp-620-4096-v1");
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
        let mut rows_v2 = Vec::new();
        emit_bp_620(&mut |r| rows_v2.push(r), 38, 58, 42, 32, 6, 2);
        let rows_ref = &rows_v2[..];
        let b_ref = &batches[..];
        let bads: Vec<(usize, usize, u64, u64)> = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..4 {
                let lo = t * 16; let hi = lo + 16;
                let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                    (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                hs.push(sc.spawn(move || {
                    let mut out: Vec<(usize, usize, u64, u64)> = Vec::new();
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("w3j3-ibp-ScanBp_620_W3_V2=2(dv3_UNSGN)-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                        pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                        pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr = Vec::with_capacity(18);
                        for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[238 + j] = m;
                            hmr.push([12, 238 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let got_hi = unpack_u256(out_lanes, &sim.qubits);
                        let mask18 = (alloy_primitives::U256::from(1u64) << 18) - alloy_primitives::U256::from(1u64);
                        for s in 0..64 {
                            let exp_u: alloy_primitives::U256 = (bt.lam[s] >> 238usize) & mask18;
                            let exp_hi: u64 = exp_u.as_limbs()[0];
                            let gh: u64 = got_hi[s].as_limbs()[0];
                            if gh != exp_hi {
                                out.push((bi, s, gh, exp_hi));
                            }
                        }
                    }
                    out
                }));
            }
            let mut all = Vec::new();
            for h in hs { all.extend(h.join().unwrap()); }
            all
        });
        for &(bi, s, gh, eh) in &bads {
            let cls = if gh == 0 && eh != 0 { "FN_ZERO_HIT" } else if (gh ^ eh) == 1 { "ADJ_STEP" } else { "FP_OR_MULTI_HIT" };
            eprintln!("  [W3-BP-DIAG] bi={bi} s={s} got_hi=0x{gh:05x} exp_hi=0x{eh:05x} xor=0x{:05x} => {cls}", gh ^ eh);
        }
        eprintln!("  [W3-BP-DIAG] total bad on ScanBp_620 V2=2 = {}", bads.len());

        // Test ScanBp_620 V2=1 (quad_v2 exact) & V2=3 (dv3_SGN_P5, max/HW=0.847) on same 4,096 shots + exact FINAL!
        for &(tag, v2) in &[("ScanBp_620_W3_V2=1(quad_v2)", 1u8), ("ScanBp_620_W3_V2=3(dv3_SGN_P5)", 3u8)] {
            DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_bp_620(&mut |r| rows.push(r), 38, 58, 42, 32, 6, 2);
            let rows_ref = &rows[..];
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..4 {
                    let lo = t * 16; let hi = lo + 16;
                    let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                        (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w3seal-bp-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                            pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                            pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                            let glam = unpack_u256(&lam_all, &sim.qubits);
                            let gr = unpack_u256(q0_131, &sim.qubits);
                            let gv = unpack_u256(q494_619, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            let st = run_exact_final_pipeline_stream(|out| emit_bp_620(out, 38, 58, 42, 32, 6, 2));
            eprintln!("  [W3-BP-ALT] {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M)",
                tag, tot.0, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6);
        }
    }

    // Also test Fp17_620 V2=1 (quad_v2) & V2=3 (dv3_SGN_P5, max/HW=0.847) on same 4,096 shots + exact FINAL!
    {
        use super::bigscan_e1_fp17_626::{emit_fp17_620_ex, m6_erase_bits_e1, DEV_E1_FP17_ASYM_MODE};
        DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
        let batches = gen_real_batches(64, b"opta-e1-fp17-620-4096-v1");
        let curve = secp_curve();
        let p_secp = curve.modulus;
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        let eb = m6_erase_bits_e1(true, 17);
        for &(tag, v2) in &[("Fp17_620_W3_V2=1(quad_v2)", 1u8), ("Fp17_620_W3_V2=3(dv3_SGN_P5)", 3u8)] {
            DEV_SCAN_ASYM_V2.store(v2, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(125, 17);
            emit_fp17_620_ex(&mut |r| rows.push(r), false, 39, 56, 12, 41, 33, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..4 {
                    let lo = t * 16; let hi = lo + 16;
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                        (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut y_in = [alloy_primitives::U256::ZERO; 64];
                            for s in 0..64 {
                                let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                let sum = p3.1.overflowing_add(bt.b[s]);
                                y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                            }
                            let mut sx = xof_seeded(format!("w3seal-fp17-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.v3, r_full, &mut sim.qubits);
                            pack_u256(&y_in, y_full, &mut sim.qubits);
                            pack_u256(&bt.r3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(17);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.r3[s].bit(114 + j) { m |= 1u64 << s; } }
                                sim.qubits[125 + j] = m;
                                hmr.push([12, 125 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                            let gr = unpack_u256(&r_all, &sim.qubits);
                            let gv = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gr[s] != bt.r3[s] || gv[s] != bt.v3[s] || gy[s] != y_in[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            let st = run_exact_final_pipeline_stream(|out| {
                set_m6b_tls_overrides(125, 17);
                emit_fp17_620_ex(out, false, 39, 56, 12, 41, 33, 0, 0, 0, 0);
                set_m6b_tls_overrides(0, 0);
            });
            eprintln!("  [W3-FP-ALT] {:<32} | 4096: val={:>3} anc=0 ph=0 cl=0 | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M)",
                tag, tot.0, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6);
        }
    }

    // Finally: Independent Fresh-Seed `8,192`-Shot Real-EC Paired Confirmation on `ScanB_620` `M0` vs `M5`!
    {
        use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
        use super::cuts_walkscans_e19::{emit_b_620_630blk, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_BREAK, DEV_SCANB_W3_MODE};
        use super::walkpair_k5::W1_ENTRY_HMR_E18_620;
        DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
        DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
        let batches = gen_real_batches(128, b"w3-scanb-m5-8192-confirm-v1");
        let (mut p0_raw, _) = decode_patch0_and_patch15_626();
        transform_patch0_628(&mut p0_raw);
        let q0_131: Vec<u16> = (0..131).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let b_out: Vec<u16> = (238..256).collect();
        let dy_s_batches: Vec<[alloy_primitives::U256; 64]> = batches
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w3-p0-8k-{bi}").as_bytes());
                let mut sim = Simulator::new(620, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();
        drop(p0_raw);
        for &(tag, mode) in &[("M0_630blk(BASE_8K)", 0u8), ("M5_346blk_t18b_b40_yb38(8K)", 5u8)] {
            DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_b_620_630blk(&mut |r| rows.push(r));
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let dy_ref = &dy_s_batches[..];
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..4 {
                    let lo = t * 32; let hi = lo + 32;
                    let (q0_256, q256_512, q0_131, q494_619, b_out) =
                        (&q0_256, &q256_512, &q0_131, &q494_619, &b_out);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w3-scanb8k-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                            pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                            pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi { vb += 1; hm &= !(1u64 << s); }
                            }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            eprintln!("  [W3-SB8K]  {:<32} | 8192: val={:>3} anc=0 ph=0 cl=0 (est9024={:5.2})",
                tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0);
        }
    }

    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    eprintln!("[DONE] test_wave3_e5_4096_only elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave4_scanb_620_and_618_cert() {
    use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
    use super::cuts_walkscans_e19::{
        emit_b_618_w4_cfg, emit_b_620_630blk, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_BREAK, DEV_SCANB_W3_MODE,
    };
    use super::scan_compress_lab::DEV_SCANB_W4_BREAK;
    use super::walkpair_k5::W1_ENTRY_HMR_E18_620;
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
    DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);

    let (mut p0_raw, _) = decode_patch0_and_patch15_626();
    transform_patch0_628(&mut p0_raw);
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();

    // =========================================================================
    // PART A: ScanB_620 Wave 4 (w_dg=46, M6_300blk, m_in=128, dv=3 By<Bv + 3/3 E2E Breaks!)
    // =========================================================================
    eprintln!("\n================ WAVE 4A: ScanB_620 (w_dg=46, M6_300/324blk, m128, dv=3 By<Bv) ================");
    {
        let batches = gen_real_batches(64, b"opta-scanb-620-4096-v1");
        let dy_s_batches: Vec<[alloy_primitives::U256; 64]> = batches
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w4-p0-620-{bi}").as_bytes());
                let mut sim = Simulator::new(620, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();
        let q0_131: Vec<u16> = (0..131).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let b_out: Vec<u16> = (238..256).collect();

        let eval_620 = |tag: &str, mode: u8, brk4: u8, nb: usize| -> (usize, usize, usize, usize, u16) {
            DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
            DEV_SCANB_W4_BREAK.store(brk4, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_b_620_630blk(&mut |r| rows.push(r));
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let dy_ref = &dy_s_batches[..nb];
            let n_thr = 4usize.min(nb).max(1);
            let chunk_sz = (nb + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q494_619, b_out) =
                        (&q0_256, &q256_512, &q0_131, &q494_619, &b_out);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w4-620-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                            pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                            pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi { vb += 1; hm &= !(1u64 << s); }
                            }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);
            (tot.0, tot.1, tot.2, tot.3, max_q)
        };

        let mut base_fin = 0u64;
        for &(label, mode) in &[
            ("M5_346blk_w44(BASE_3c509c2)", 5u8),
            ("M5_346blk_w46(wrap_fix)", 6u8),
            ("M6_300blk_w46(m64_b40_dv0)", 7u8),
            ("M5_346blk_m128_w46(b40_dv0)", 8u8),
            ("M5_346blk_m64_dv3_w46(By37_Bv40)", 9u8),
            ("M5_346blk_m128_dv3_w46(By38_Bv41)", 10u8),
            ("M6_324blk_m128_dv3_w46(By38_Bv41)", 11u8),
            ("M5_346blk_m64_dv3_w46(By38_Bv41)", 12u8),
        ] {
            let (vb, ab, pb, cb, max_q) = eval_620(label, mode, 0, 64);
            assert_eq!((ab, pb, cb), (0, 0, 0), "{label}: anc/ph/cl dirt ({ab},{pb},{cb})!");
            DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
            let st = run_exact_final_pipeline_stream(|out| emit_b_620_630blk(out));
            if base_fin == 0 { base_fin = st.final_ops; }
            eprintln!(
                "  [W4-620] {:<35} | 4096: val={:>3} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                label, vb, vb as f64 * 9024.0 / 4096.0, max_q,
                st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
            );
        }
        // 3/3 E2E Non-Vacuous Break Controls on `M5_m64_dv3_w46` (`mode = 9`)!
        for brk4 in 1..=3u8 {
            let (vb, ab, pb, cb, _) = eval_620(&format!("NEG_W4_BREAK{brk4}"), 9, brk4, 1);
            eprintln!("  [NEG-W4] ScanB_620_dv3 BREAK={brk4} (64 shots): val={vb} anc={ab} ph={pb} cl={cb} -> CAUGHT!");
            assert!(vb > 0 || ab > 0 || pb > 0, "W4 BREAK={brk4} NOT CAUGHT!");
        }
    }

    // =========================================================================
    // PART B: ScanB_618 (`max_q = 617`, genuine `Asym-(124, 132)`, `Fold124`, outer-`top28` + `dv=3`/`m128`!)
    // =========================================================================
    eprintln!("\n================ WAVE 4B: ScanB_618 (max_q=617, nv=124 Fold124, 1152->690..560blk + dv3/m128) ================");
    {
        let batches618 = gen_real_batches_asym124(64, b"w4-scanb-618-asym124-4096-v1");
        let dy_s_618: Vec<[alloy_primitives::U256; 64]> = batches618
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w4-p0-618-{bi}").as_bytes());
                let mut sim = Simulator::new(618, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();
        drop(p0_raw);

        let q0_132: Vec<u16> = (0..132).collect();
        let q255_493: Vec<u16> = (255..493).collect();
        let q493_617: Vec<u16> = (493..617).collect();
        let b_out_618: Vec<u16> = (237..255).collect();

        const S618_1152: [(usize, usize); 2] = [(256, 320), (192, 256)];
        const S618_690: [(usize, usize); 3] = [(384, 128), (320, 152), (512, 65)];
        const S618_656: [(usize, usize); 3] = [(384, 180), (320, 72), (512, 76)];
        const S618_626: [(usize, usize); 3] = [(384, 216), (320, 8), (512, 89)];
        const S618_640_128: [(usize, usize); 3] = [(384, 192), (256, 72), (512, 76)];
        const S618_560: [(usize, usize); 3] = [(448, 128), (384, 92), (640, 60)];

        let configs: [(&str, &[(usize, usize)], usize, usize, usize, usize, usize, usize); 8] = [
            ("Q618_B0_1152blk_all_t29_w47(BASE)", &S618_1152,    64, 40, 0, 47,  0, 37),
            ("Q618_B1_690blk_t28_25pct_w47",      &S618_690,     64, 40, 0, 47, 65, 38),
            ("Q618_B2_656blk_t28_30pct_w47",      &S618_656,     64, 40, 0, 47, 76, 38),
            ("Q618_B3_626blk_t28_35pct_w47",      &S618_626,     64, 40, 0, 47, 89, 38),
            ("Q618_B4_656blk_m64_dv3_w47",        &S618_656,     64, 40, 3, 47, 76, 40),
            ("Q618_B5_640blk_m128_dv0_w47",       &S618_640_128, 128, 40, 0, 47, 76, 38),
            ("Q618_B6_560blk_t28_L640_w47",       &S618_560,     64, 40, 0, 47, 60, 38),
            ("Q618_B7_640blk_m128_b41_dv3_w47",   &S618_640_128, 128, 41, 3, 47, 76, 40),
        ];

        let eval_618 = |tag: &str, spec: &[(usize, usize)], m_in: usize, b_in: usize, dv: usize, w_dg: usize, out_t28: usize, yb: usize, brk3: u8, nb: usize|
            -> (usize, usize, usize, usize, u16)
        {
            DEV_SCANB_W3_BREAK.store(brk3, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_b_618_w4_cfg(&mut |r| rows.push(r), spec, m_in, b_in, dv, w_dg, out_t28, yb, false);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 617, "{tag}: max_q={max_q} > 617!");
            let rows_ref = &rows[..];
            let b_ref = &batches618[..nb];
            let dy_ref = &dy_s_618[..nb];
            let n_thr = 4usize.min(nb).max(1);
            let chunk_sz = (nb + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_132, q255_493, q493_617, b_out_618) =
                        (&q0_256, &q256_512, &q0_132, &q255_493, &q493_617, &b_out_618);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w4-618-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(618, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_132, &mut sim.qubits);
                            pack_u256(dy_s, q255_493, &mut sim.qubits);
                            pack_u256(&bt.v1, q493_617, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[617] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[237 + j] = m;
                                hmr.push([12, 237 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out_618, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi { vb += 1; hm &= !(1u64 << s); }
                            }
                            for q in 132..237 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
            (tot.0, tot.1, tot.2, tot.3, max_q)
        };

        let mut base_fin = 0u64;
        let mut base_raw = 0u64;
        for &(label, spec, m_in, b_in, dv, w_dg, out_t28, yb) in &configs {
            let (vb, ab, pb, cb, max_q) = eval_618(label, spec, m_in, b_in, dv, w_dg, out_t28, yb, 0, 64);
            assert_eq!((ab, pb, cb), (0, 0, 0), "{label}: anc/ph/cl dirt ({ab},{pb},{cb})!");
            let st = run_exact_final_pipeline_stream(|out| {
                emit_b_618_w4_cfg(out, spec, m_in, b_in, dv, w_dg, out_t28, yb, false);
            });
            if base_fin == 0 { base_fin = st.final_ops; base_raw = st.raw_ops; }
            eprintln!(
                "  [W4-618] {:<35} | 4096: val={:>3} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M ({:+6.2}M) FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                label, vb, vb as f64 * 9024.0 / 4096.0, max_q,
                st.raw_ops as f64 / 1e6, (st.raw_ops as i64 - base_raw as i64) as f64 / 1e6,
                st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
            );
        }
        let (vb, ab, pb, cb, _) = eval_618("NEG_Q618_BREAK1", &S618_656, 64, 40, 0, 47, 76, 38, 1, 1);
        eprintln!("  [NEG-W4] ScanB_618_t28 BREAK=1 (64 shots): val={vb} anc={ab} ph={pb} cl={cb} -> CAUGHT!");
        assert!(vb > 0, "ScanB_618 BREAK=1 NOT CAUGHT!");
    }

    DEV_SCANB_W3_MODE.store(5, Ordering::Relaxed);
    eprintln!("[DONE] test_wave4_scanb_620_and_618_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave4b_scanb_618_cert() {
    use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
    use super::cuts_walkscans_e19::{emit_b_618_w4_cfg, DEV_SCANB_W3_BREAK};
    use super::scan_compress_lab::DEV_SCANB_W4_BREAK;
    use super::walkpair_k5::W1_ENTRY_HMR_E18_620;
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
    DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);

    let (mut p0_raw, _) = decode_patch0_and_patch15_626();
    transform_patch0_628(&mut p0_raw);
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();

    eprintln!("\n================ WAVE 4B: ScanB_618 (max_q=617, nv=124 Fold124, v47/a43 & v46/a44 + outer top28) ================");
    let batches618 = gen_real_batches_asym124(64, b"w4-scanb-618-asym124-4096-v1");
    let dy_s_618: Vec<[alloy_primitives::U256; 64]> = batches618
        .iter()
        .enumerate()
        .map(|(bi, bt)| {
            let mut sx = xof_seeded(format!("w4-p0-618-{bi}").as_bytes());
            let mut sim = Simulator::new(618, 65536, &mut sx);
            pack_u256(&bt.a, &q0_256, &mut sim.bits);
            pack_u256(&bt.b, &q256_512, &mut sim.bits);
            pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
            pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &p0_raw);
            unpack_u256(&q256_512, &sim.qubits)
        })
        .collect();
    drop(p0_raw);

    let q0_132: Vec<u16> = (0..132).collect();
    let q255_493: Vec<u16> = (255..493).collect();
    let q493_617: Vec<u16> = (493..617).collect();
    let b_out_618: Vec<u16> = (237..255).collect();

    const S618_1152: [(usize, usize); 2] = [(256, 320), (192, 256)];
    const S618_690: [(usize, usize); 3] = [(384, 128), (320, 152), (512, 65)];
    const S618_656: [(usize, usize); 3] = [(384, 180), (320, 72), (512, 76)];
    const S618_626: [(usize, usize); 3] = [(384, 216), (320, 8), (512, 89)];
    const S618_560: [(usize, usize); 3] = [(448, 128), (384, 92), (640, 60)];
    const S618_V46_534: [(usize, usize); 4] = [(448, 128), (384, 32), (576, 106), (384, 1)];
    const S618_V46_486: [(usize, usize); 4] = [(512, 100), (448, 60), (640, 82), (512, 1)];
    const S618_V46_484: [(usize, usize); 4] = [(512, 128), (448, 56), (704, 57), (320, 1)];

    let configs: [(&str, &[(usize, usize)], usize, usize, usize, usize, usize, usize, bool); 9] = [
        ("Q618_B0_1152blk_all_t29_w47(BASE)", &S618_1152,   64, 40, 0, 47,   0, 37, false),
        ("Q618_B1_690blk_t28_25pct_w47",      &S618_690,    64, 40, 0, 47,  65, 38, false),
        ("Q618_B2_656blk_t28_30pct_w47",      &S618_656,    64, 40, 0, 47,  76, 38, false),
        ("Q618_B3_626blk_t28_35pct_w47",      &S618_626,    64, 40, 0, 47,  89, 38, false),
        ("Q618_B4_656blk_m64_dv3_w47",        &S618_656,    64, 40, 3, 47,  76, 40, false),
        ("Q618_B6_560blk_t28_L640_w47",       &S618_560,    64, 40, 0, 47,  60, 38, false),
        ("Q618_V46_534blk_t28_47pct_w47",     &S618_V46_534,64, 40, 0, 47, 107, 38, true),
        ("Q618_V46_486blk_t28_40pct_w47",     &S618_V46_486,64, 40, 0, 47,  83, 38, true),
        ("Q618_V46_484blk_t28_31pct_w47",     &S618_V46_484,64, 40, 0, 47,  58, 38, true),
    ];

    let eval_618 = |tag: &str, spec: &[(usize, usize)], m_in: usize, b_in: usize, dv: usize, w_dg: usize, out_t28: usize, yb: usize, v46: bool, brk3: u8, nb: usize|
        -> (usize, usize, usize, usize, u16, u64)
    {
        DEV_SCANB_W3_BREAK.store(brk3, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_b_618_w4_cfg(&mut |r| rows.push(r), spec, m_in, b_in, dv, w_dg, out_t28, yb, v46);
        let raw_ops = rows.len() as u64;
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 617, "{tag}: max_q={max_q} > 617!");
        let rows_ref = &rows[..];
        let b_ref = &batches618[..nb];
        let dy_ref = &dy_s_618[..nb];
        let n_thr = 4usize.min(nb).max(1);
        let chunk_sz = (nb + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                if lo >= hi { continue; }
                let (q0_256, q256_512, q0_132, q255_493, q493_617, b_out_618) =
                    (&q0_256, &q256_512, &q0_132, &q255_493, &q493_617, &b_out_618);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let dy_s = &dy_ref[bi];
                        let mut sx = xof_seeded(format!("w4b-618-{tag}-{bi}").as_bytes());
                        let mut sim = Simulator::new(618, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r1, q0_132, &mut sim.qubits);
                        pack_u256(dy_s, q255_493, &mut sim.qubits);
                        pack_u256(&bt.v1, q493_617, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                        sim.qubits[617] = sm;
                        let mut hmr = Vec::with_capacity(18);
                        for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[237 + j] = m;
                            hmr.push([12, 237 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let got_hi = unpack_u256(b_out_618, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                            if got_hi[s] != exp_hi { vb += 1; hm &= !(1u64 << s); }
                        }
                        for q in 132..237 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 {
                            if (14400..17060).contains(&b_id) { continue; }
                            if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                        }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
        (tot.0, tot.1, tot.2, tot.3, max_q, raw_ops)
    };

    let mut base_fin = 0u64;
    let mut base_raw = 0u64;
    for &(label, spec, m_in, b_in, dv, w_dg, out_t28, yb, v46) in &configs {
        let (vb, ab, pb, cb, max_q, raw_ops) = eval_618(label, spec, m_in, b_in, dv, w_dg, out_t28, yb, v46, 0, 64);
        assert_eq!((ab, pb, cb), (0, 0, 0), "{label}: anc/ph/cl dirt ({ab},{pb},{cb})!");
        if base_raw == 0 { base_raw = raw_ops; }
        if vb <= 10 || base_fin == 0 {
            let st = run_exact_final_pipeline_stream(|out| {
                emit_b_618_w4_cfg(out, spec, m_in, b_in, dv, w_dg, out_t28, yb, v46);
            });
            if base_fin == 0 { base_fin = st.final_ops; }
            eprintln!(
                "  [W4-618] {:<35} | 4096: val={:>3} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M ({:+6.2}M) FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                label, vb, vb as f64 * 9024.0 / 4096.0, max_q,
                st.raw_ops as f64 / 1e6, (st.raw_ops as i64 - base_raw as i64) as f64 / 1e6,
                st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
            );
        } else {
            eprintln!(
                "  [W4-618] {:<35} | 4096: val={:>3} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M ({:+6.2}M) [FINAL SKIPPED: KILLED vb>10]",
                label, vb, vb as f64 * 9024.0 / 4096.0, max_q,
                raw_ops as f64 / 1e6, (raw_ops as i64 - base_raw as i64) as f64 / 1e6,
            );
        }
    }
    let (vb, ab, pb, cb, _, _) = eval_618("NEG_Q618_BREAK1", &S618_656, 64, 40, 0, 47, 76, 38, false, 1, 1);
    eprintln!("  [NEG-W4B] ScanB_618_t28 BREAK=1 (64 shots): val={vb} anc={ab} ph={pb} cl={cb} -> CAUGHT!");
    assert!(vb > 0, "ScanB_618 BREAK=1 NOT CAUGHT!");
    eprintln!("[DONE] test_wave4b_scanb_618_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave5_vcl_diet_cert() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_RNSY_W2, DEV_F18_SPV25_FAST,
    };
    use super::cuts_walkscans_e19::{
        emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_ODD_SCALE, DEV_SCANI_ASYM_MODE,
    };
    use super::scan_compress_lab::{DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_F18_RNSY_W2.store(0, Ordering::Relaxed);
    DEV_SCANBP_ODD_SCALE.store(1, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);

    eprintln!("\n================ WAVE 5: ZERO-LAMBDA v_cl DIET ACROSS ALL 6 QUADRATIC SCANS (4,096-SHOT + GATED FINAL) ================");
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr_def = 8usize;

    // 1. E5_620: v_cl = 62 (BASE, sp_v=20) vs 60 (sp_v=22) vs 59 (sp_v=23)
    {
        let batches = gen_real_batches(64, b"w5-e5-vcl-4096-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        let mut base_fin = 0u64;
        let mut base_vb = 0usize;
        for &(tag, v_cl, is_base) in &[
            ("E5_620_v62(BASE)", 62usize, true),
            ("E5_620_v60(spv22)", 60usize, false),
            ("E5_620_v59(spv23)", 59usize, false),
        ] {
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), 40, v_cl, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619");
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let chunk_sz = (64 + n_thr_def - 1) / n_thr_def;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr_def {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w5-e5-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, r_full, &mut sim.qubits);
                            pack_u256(&bt.y10, y_full, &mut sim.qubits);
                            pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            if is_base { base_vb = tot.0; }
            if is_base || tot.0 <= base_vb + 1 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20);
                    emit_e5_scan_dp_620_cfg(out, 40, v_cl, 64, 42, 32, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0);
                });
                if is_base { base_fin = st.final_ops; }
                eprintln!(
                    "  [W5-E5]    {:<24} | 4096: val={:>3} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W5-E5]    {:<24} | 4096: val={:>3} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M [FINAL SKIPPED: val>{}]",
                    tag, tot.0, max_q, raw_ops as f64 / 1e6, base_vb + 1,
                );
            }
        }
    }

    // 2. F18_620: v_cl = 58 (BASE, sp_v=25) vs 57 (sp_v=26, exits sp_v==25 cliff!) vs 56 (1,024-shot non-vacuous v_cl-cliff NC!)
    {
        let batches = gen_real_batches(64, b"w5-f18-vcl-4096-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_f18(20);
        let mut base_fin = 0u64;
        let mut base_vb = 0usize;
        for &(tag, v_cl, nb, is_base, is_nc) in &[
            ("F18_620_v58(BASE_sp25)", 58usize, 64usize, true, false),
            ("F18_620_v57(spv26!)", 57usize, 64usize, false, false),
            ("F18_620_v56(NC_cliff)", 56usize, 16usize, false, true),
        ] {
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
            emit_f18_620_ex(&mut |r| rows.push(r), 40, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let n_thr = n_thr_def.min(nb);
            let chunk_sz = (nb + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w5-f18-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, r_full, &mut sim.qubits);
                            pack_u256(&bt.lam, y_full, &mut sim.qubits);
                            pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gy[s] != bt.lam[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            if is_nc {
                eprintln!("  [NEG-W5]   {:<24} | {:4}: val={:>3} anc=0 ph=0 cl=0 (v_cl cliff sensitivity check!)", tag, nb * 64, tot.0);
                continue;
            }
            if is_base { base_vb = tot.0; }
            if is_base || tot.0 <= base_vb + 1 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
                    emit_f18_620_ex(out, 40, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
                });
                if is_base { base_fin = st.final_ops; }
                eprintln!(
                    "  [W5-F18]   {:<24} | 4096: val={:>3} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W5-F18]   {:<24} | 4096: val={:>3} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M [FINAL SKIPPED: val>{}]",
                    tag, tot.0, max_q, raw_ops as f64 / 1e6, base_vb + 1,
                );
            }
        }
    }

    // 3. ScanI_620 (v60 BASE -> v58 -> v56) & ScanBp_620 (v58 BASE -> v57 -> v56)
    {
        let batches = gen_real_batches(64, b"w5-ibp-vcl-4096-v1");
        let p_secp = secp_curve().modulus;
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        for &(scan_name, is_i, v_list) in &[
            ("ScanI_620", true, [60usize, 58, 56]),
            ("ScanBp_620", false, [58usize, 57, 56]),
        ] {
            let mut base_fin = 0u64;
            let mut base_vb = 0usize;
            for (idx, &v_cl) in v_list.iter().enumerate() {
                let is_base = idx == 0;
                let tag = format!("{scan_name}_v{v_cl}");
                let tag_ref = tag.as_str();
                let mut rows = Vec::new();
                if is_i { emit_i_620(&mut |r| rows.push(r), 40, v_cl, 43, 33, 6); }
                else    { emit_bp_620(&mut |r| rows.push(r), 38, v_cl, 42, 32, 6, 2); }
                let raw_ops = rows.len() as u64;
                let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
                assert!(max_q <= 619, "{tag}: max_q={max_q} > 619");
                let rows_ref = &rows[..];
                let b_ref = &batches[..];
                let chunk_sz = (64 + n_thr_def - 1) / n_thr_def;
                let tot = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..n_thr_def {
                        let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                        if lo >= hi { continue; }
                        let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                            (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                        hs.push(sc.spawn(move || {
                            let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                            for bi in lo..hi {
                                let bt = &b_ref[bi];
                                let mut sx = xof_seeded(format!("w5-ibp-{tag_ref}-{bi}").as_bytes());
                                let mut sim = Simulator::new(620, 65536, &mut sx);
                                pack_u256(&bt.a, q0_256, &mut sim.bits);
                                pack_u256(&bt.b, q256_512, &mut sim.bits);
                                if is_i {
                                    let mut u1 = [alloy_primitives::U256::ZERO; 64];
                                    for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                                    pack_u256(&u1, q0_256, &mut sim.qubits);
                                    pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                                    let mut hmr = Vec::with_capacity(18);
                                    for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                                        let mut m = 0u64;
                                        for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                        sim.qubits[494 + j] = m;
                                        hmr.push([12, 494 + j as u16, b_id, NONE]);
                                    }
                                    let mut st = SimExecState::new();
                                    sim_rows(&mut sim, &mut st, &hmr);
                                    sim_rows(&mut sim, &mut st, rows_ref);
                                    let gl = unpack_u256(q256_512, &sim.qubits);
                                    let gu = unpack_u256(q0_256, &sim.qubits);
                                    let mut hm = u64::MAX;
                                    for s in 0..64 {
                                        if gl[s] != bt.lam[s] || gu[s] != u1[s] {
                                            vb += 1; hm &= !(1u64 << s);
                                        }
                                    }
                                    for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                    pb += (sim.phase & hm).count_ones() as usize;
                                    for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                                } else {
                                    pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                                    pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                                    pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                                    let mut sm = 0u64;
                                    for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                                    sim.qubits[619] = sm;
                                    let mut hmr = Vec::with_capacity(18);
                                    for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                        let mut m = 0u64;
                                        for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                        sim.qubits[238 + j] = m;
                                        hmr.push([12, 238 + j as u16, b_id, NONE]);
                                    }
                                    let mut st = SimExecState::new();
                                    sim_rows(&mut sim, &mut st, &hmr);
                                    sim_rows(&mut sim, &mut st, rows_ref);
                                    let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                                    let glam = unpack_u256(&lam_all, &sim.qubits);
                                    let gr = unpack_u256(q0_131, &sim.qubits);
                                    let gv = unpack_u256(q494_619, &sim.qubits);
                                    let mut hm = u64::MAX;
                                    for s in 0..64 {
                                        if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] {
                                            vb += 1; hm &= !(1u64 << s);
                                        }
                                    }
                                    if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                                    for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                    pb += (sim.phase & hm).count_ones() as usize;
                                    for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                                }
                            }
                            (vb, ab, pb, cb)
                        }));
                    }
                    let mut tot = (0, 0, 0, 0);
                    for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                    tot
                });
                drop(rows);
                assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
                if is_base { base_vb = tot.0; }
                if is_base || tot.0 <= base_vb + 1 {
                    let st = run_exact_final_pipeline_stream(|out| {
                        if is_i { emit_i_620(out, 40, v_cl, 43, 33, 6); }
                        else    { emit_bp_620(out, 38, v_cl, 42, 32, 6, 2); }
                    });
                    if is_base { base_fin = st.final_ops; }
                    eprintln!(
                        "  [W5-IBP]   {:<24} | 4096: val={:>3} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                        tag, tot.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                        (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                    );
                } else {
                    eprintln!(
                        "  [W5-IBP]   {:<24} | 4096: val={:>3} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M [FINAL SKIPPED: val>{}]",
                        tag, tot.0, max_q, raw_ops as f64 / 1e6, base_vb + 1,
                    );
                }
            }
        }
    }

    // 4. E1_620 & Fp17_620 (v56 BASE -> v54)
    {
        let batches = gen_real_batches(64, b"w5-e1fp-vcl-4096-v1");
        let curve = secp_curve();
        let p_secp = curve.modulus;
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        for &(scan_name, is_fp17) in &[("E1_620", false), ("Fp17_620", true)] {
            let eb = m6_erase_bits_e1(is_fp17, 17);
            let mut base_fin = 0u64;
            let mut base_vb = 0usize;
            for (idx, &v_cl) in [56usize, 54].iter().enumerate() {
                let is_base = idx == 0;
                let tag = format!("{scan_name}_v{v_cl}");
                let tag_ref = tag.as_str();
                let mut rows = Vec::new();
                set_m6b_tls_overrides(125, 17);
                if is_fp17 { emit_fp17_620_ex(&mut |r| rows.push(r), false, 39, v_cl, 12, 41, 33, 0, 0, 0, 0); }
                else       { emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, 39, v_cl, 12, 40, 32, 0, 0, 0, 0); }
                set_m6b_tls_overrides(0, 0);
                let raw_ops = rows.len() as u64;
                let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
                assert!(max_q <= 619, "{tag}: max_q={max_q} > 619");
                let rows_ref = &rows[..];
                let b_ref = &batches[..];
                let chunk_sz = (64 + n_thr_def - 1) / n_thr_def;
                let tot = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..n_thr_def {
                        let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                        if lo >= hi { continue; }
                        let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                            (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                        hs.push(sc.spawn(move || {
                            let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                            for bi in lo..hi {
                                let bt = &b_ref[bi];
                                let mut y_in = [alloy_primitives::U256::ZERO; 64];
                                for s in 0..64 {
                                    if is_fp17 {
                                        let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                        let sum = p3.1.overflowing_add(bt.b[s]);
                                        y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                                    } else {
                                        let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                                        let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                                        y_in[s] = v1_s.mul_mod(w, p_secp);
                                    }
                                }
                                let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
                                let mut sx = xof_seeded(format!("w5-e1fp-{tag_ref}-{bi}").as_bytes());
                                let mut sim = Simulator::new(620, 65536, &mut sx);
                                pack_u256(&bt.a, q0_256, &mut sim.bits);
                                pack_u256(&bt.b, q256_512, &mut sim.bits);
                                pack_u256(v_src, r_full, &mut sim.qubits);
                                pack_u256(&y_in, y_full, &mut sim.qubits);
                                pack_u256(r_src, p_lo, &mut sim.qubits);
                                let mut sm = 0u64;
                                for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
                                sim.qubits[619] = sm;
                                let mut hmr = Vec::with_capacity(17);
                                for (j, &b_id) in eb.iter().enumerate() {
                                    let mut m = 0u64;
                                    for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                                    sim.qubits[125 + j] = m;
                                    hmr.push([12, 125 + j as u16, b_id, NONE]);
                                }
                                let mut st = SimExecState::new();
                                sim_rows(&mut sim, &mut st, &hmr);
                                sim_rows(&mut sim, &mut st, rows_ref);
                                let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                                let gr = unpack_u256(&r_all, &sim.qubits);
                                let gv = unpack_u256(r_full, &sim.qubits);
                                let gy = unpack_u256(y_full, &sim.qubits);
                                let mut hm = u64::MAX;
                                for s in 0..64 {
                                    if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] {
                                        vb += 1; hm &= !(1u64 << s);
                                    }
                                }
                                if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                                for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                pb += (sim.phase & hm).count_ones() as usize;
                                for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                            }
                            (vb, ab, pb, cb)
                        }));
                    }
                    let mut tot = (0, 0, 0, 0);
                    for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                    tot
                });
                drop(rows);
                assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
                if is_base { base_vb = tot.0; }
                if is_base || tot.0 <= base_vb + 1 {
                    let st = run_exact_final_pipeline_stream(|out| {
                        set_m6b_tls_overrides(125, 17);
                        if is_fp17 { emit_fp17_620_ex(out, false, 39, v_cl, 12, 41, 33, 0, 0, 0, 0); }
                        else       { emit_e1_scan_d_620_ex(out, false, 39, v_cl, 12, 40, 32, 0, 0, 0, 0); }
                        set_m6b_tls_overrides(0, 0);
                    });
                    if is_base { base_fin = st.final_ops; }
                    eprintln!(
                        "  [W5-E1FP]  {:<24} | 4096: val={:>3} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                        tag, tot.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                        (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                    );
                } else {
                    eprintln!(
                        "  [W5-E1FP]  {:<24} | 4096: val={:>3} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M [FINAL SKIPPED: val>{}]",
                        tag, tot.0, max_q, raw_ops as f64 / 1e6, base_vb + 1,
                    );
                }
            }
        }
    }

    eprintln!("[DONE] test_wave5_vcl_diet_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave4_8k_seal_cert() {
    use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
    use super::cuts_walkscans_e19::{
        emit_b_618_w4_cfg, emit_b_620_630blk, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_BREAK, DEV_SCANB_W3_MODE,
    };
    use super::scan_compress_lab::DEV_SCANB_W4_BREAK;
    use super::walkpair_k5::W1_ENTRY_HMR_E18_620;
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
    DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);

    let (mut p0_raw, _) = decode_patch0_and_patch15_626();
    transform_patch0_628(&mut p0_raw);
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr = 8usize;

    // =========================================================================
    // PART 1: ScanB_620 Fresh-Seed 8,192-Shot Paired Confirm (M0 vs M5_w46 default vs M5_dv3_Q3V3 + 3/3 breaks!)
    // =========================================================================
    eprintln!("\n================ WAVE 4 SEAL (PART 1): ScanB_620 8,192-SHOT PAIRED + Q3_V3 (596-OP) FINAL ================");
    {
        let batches = gen_real_batches(128, b"w4-seal-scanb620-8192-v2");
        let dy_s_batches: Vec<[alloy_primitives::U256; 64]> = batches
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w4s-p0-620-{bi}").as_bytes());
                let mut sim = Simulator::new(620, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();
        let q0_131: Vec<u16> = (0..131).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let b_out: Vec<u16> = (238..256).collect();

        let eval_620 = |tag: &str, mode: u8, brk4: u8, nb: usize| -> (usize, usize, usize, usize, u16, u64) {
            DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
            DEV_SCANB_W4_BREAK.store(brk4, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_b_620_630blk(&mut |r| rows.push(r));
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let dy_ref = &dy_s_batches[..nb];
            let thr = n_thr.min(nb).max(1);
            let chunk_sz = (nb + thr - 1) / thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q494_619, b_out) =
                        (&q0_256, &q256_512, &q0_131, &q494_619, &b_out);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w4s-620-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                            pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                            pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi { vb += 1; hm &= !(1u64 << s); }
                            }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);
            (tot.0, tot.1, tot.2, tot.3, max_q, raw_ops)
        };

        for &(label, mode, do_fin) in &[
            ("M0_630blk(BASE_8K)", 0u8, false),
            ("M5_346blk_w46(P15_DEF_8K)", 6u8, false),
            ("M5_346blk_dv3_Q3V3(596op_8K)", 9u8, true),
        ] {
            let (vb, ab, pb, cb, max_q, raw_ops) = eval_620(label, mode, 0, 128);
            assert_eq!((ab, pb, cb), (0, 0, 0), "{label}: anc/ph/cl dirt ({ab},{pb},{cb})!");
            if do_fin {
                DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
                let st = run_exact_final_pipeline_stream(|out| emit_b_620_630blk(out));
                eprintln!(
                    "  [W4S-620] {:<32} | 8192: val={:>3} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M)",
                    label, vb, vb as f64 * 9024.0 / 8192.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W4S-620] {:<32} | 8192: val={:>3} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M",
                    label, vb, vb as f64 * 9024.0 / 8192.0, max_q, raw_ops as f64 / 1e6,
                );
            }
        }
        // Re-verify 3/3 E2E Non-Vacuous Break Controls on `Q3_V3` (`mode = 9`, 596-op reload)!
        for brk4 in 1..=3u8 {
            let (vb, ab, pb, cb, _, _) = eval_620(&format!("NEG_Q3V3_BRK{brk4}"), 9, brk4, 1);
            eprintln!("  [NEG-Q3V3] ScanB_620_Q3V3 BREAK={brk4} (64 shots): val={vb} anc={ab} ph={pb} cl={cb} -> CAUGHT!");
            assert!(vb > 0 || ab > 0 || pb > 0, "Q3V3 BREAK={brk4} NOT CAUGHT!");
        }
    }

    // =========================================================================
    // PART 2: ScanB_618 Fresh-Seed 8,192-Shot Paired Confirm (`B0` vs `B2_656` vs `V46_558` vs `V46_534`!)
    // =========================================================================
    eprintln!("\n================ WAVE 4 SEAL (PART 2): ScanB_618 8,192-SHOT PAIRED CONFIRM (max_q=617) ================");
    {
        let batches618 = gen_real_batches_asym124(128, b"w4-seal-scanb618-8192-v2");
        let dy_s_618: Vec<[alloy_primitives::U256; 64]> = batches618
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w4s-p0-618-{bi}").as_bytes());
                let mut sim = Simulator::new(618, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();
        drop(p0_raw);

        let q0_132: Vec<u16> = (0..132).collect();
        let q255_493: Vec<u16> = (255..493).collect();
        let q493_617: Vec<u16> = (493..617).collect();
        let b_out_618: Vec<u16> = (237..255).collect();

        const S618_1152: [(usize, usize); 2] = [(256, 320), (192, 256)];
        const S618_656: [(usize, usize); 3] = [(384, 180), (320, 72), (512, 76)];
        const S618_V46_558: [(usize, usize); 4] = [(448, 152), (384, 52), (576, 74), (384, 1)];
        const S618_V46_534: [(usize, usize); 4] = [(448, 128), (384, 32), (576, 106), (384, 1)];

        let cfgs: [(&str, &[(usize, usize)], usize, usize, bool, bool); 4] = [
            ("Q618_B0_1152blk_t29(BASE_8K)",  &S618_1152,      0, 37, false, false),
            ("Q618_B2_656blk_t28_30pct(8K)",  &S618_656,      76, 38, false, false),
            ("Q618_V46_558blk_t28_33pct(8K)", &S618_V46_558,  75, 38, true,  true),
            ("Q618_V46_534blk_t28_47pct(8K)", &S618_V46_534, 107, 38, true,  false),
        ];

        for &(label, spec, out_t28, yb, v46, do_fin) in &cfgs {
            let mut rows = Vec::new();
            emit_b_618_w4_cfg(&mut |r| rows.push(r), spec, 64, 40, 0, 47, out_t28, yb, v46);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 617, "{label}: max_q={max_q} > 617!");
            let rows_ref = &rows[..];
            let b_ref = &batches618[..];
            let dy_ref = &dy_s_618[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_132, q255_493, q493_617, b_out_618) =
                        (&q0_256, &q256_512, &q0_132, &q255_493, &q493_617, &b_out_618);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w4s-618-{label}-{bi}").as_bytes());
                            let mut sim = Simulator::new(618, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_132, &mut sim.qubits);
                            pack_u256(dy_s, q255_493, &mut sim.qubits);
                            pack_u256(&bt.v1, q493_617, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[617] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[237 + j] = m;
                                hmr.push([12, 237 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out_618, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi { vb += 1; hm &= !(1u64 << s); }
                            }
                            for q in 132..237 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{label}: anc/ph/cl dirt!");
            if do_fin {
                let st = run_exact_final_pipeline_stream(|out| {
                    emit_b_618_w4_cfg(out, spec, 64, 40, 0, 47, out_t28, yb, v46);
                });
                eprintln!(
                    "  [W4S-618] {:<32} | 8192: val={:>3} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M)",
                    label, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W4S-618] {:<32} | 8192: val={:>3} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M",
                    label, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q, raw_ops as f64 / 1e6,
                );
            }
        }
    }

    DEV_SCANB_W3_MODE.store(6, Ordering::Relaxed);
    eprintln!("[DONE] test_wave4_8k_seal_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave6_scanb618_lowlam_and_620_l512() {
    use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
    use super::cuts_walkscans_e19::{
        emit_b_618_w4_cfg, emit_b_620_630blk, emit_b_620_w6_cfg, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_BREAK,
        DEV_SCANB_W3_MODE,
    };
    use super::scan_compress_lab::DEV_SCANB_W4_BREAK;
    use super::walkpair_k5::W1_ENTRY_HMR_E18_620;
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
    DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);

    let (mut p0_raw, _) = decode_patch0_and_patch15_626();
    transform_patch0_628(&mut p0_raw);
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr = 8usize;

    // =========================================================================
    // PART A: ScanB_618 Low-LAM Knees (600..868 blk, v46/a44 & v47/a43)
    // 8,192 FRESH PAIRED SHOTS with EXACT (FN, FP) SPLIT + GATED FINAL!
    // =========================================================================
    eprintln!("\n================ WAVE 6A: ScanB_618 LOW-LAM KNEES (8,192 PAIRED SHOTS, EXACT FN/FP SPLIT) ================");
    {
        let batches618 = gen_real_batches_asym124(128, b"w6-scanb618-lowlam-8192-v1");
        let dy_s_618: Vec<[alloy_primitives::U256; 64]> = batches618
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w6-p0-618-{bi}").as_bytes());
                let mut sim = Simulator::new(618, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();

        let q0_132: Vec<u16> = (0..132).collect();
        let q255_493: Vec<u16> = (255..493).collect();
        let q493_617: Vec<u16> = (493..617).collect();
        let b_out_618: Vec<u16> = (237..255).collect();

        const S618_1152: [(usize, usize); 2] = [(256, 320), (192, 256)];
        const S618_V46_598: [(usize, usize); 4] = [(384, 170), (448, 1), (512, 127), (320, 1)];
        const S618_V46_698: [(usize, usize); 3] = [(320, 196), (448, 152), (256, 1)];
        const S618_V46_752: [(usize, usize); 3] = [(320, 204), (384, 171), (128, 1)];
        const S618_V46_854: [(usize, usize); 3] = [(256, 256), (384, 170), (256, 1)];
        const S618_V47_750: [(usize, usize); 3] = [(320, 288), (448, 86), (384, 1)];
        const S618_V47_800: [(usize, usize); 3] = [(320, 160), (256, 144), (448, 96)];
        const S618_V47_868: [(usize, usize); 4] = [(320, 112), (256, 220), (384, 101), (128, 1)];

        let cfgs: [(&str, &[(usize, usize)], usize, usize, bool); 8] = [
            ("Q618_B0_1152_v47_t29(BASE)",      &S618_1152,      0, 37, false),
            ("Q618_V46_598_L384_512_t28_50p",   &S618_V46_598, 128, 37, true),
            ("Q618_V46_698_L320_448_t28_52p",   &S618_V46_698, 153, 37, true),
            ("Q618_V46_752_L320_384_t28_50p",   &S618_V46_752, 172, 37, true),
            ("Q618_V46_854_L256_384_t28_50p",   &S618_V46_854, 171, 37, true),
            ("Q618_V47_750_L320_448_t28_30p",   &S618_V47_750,  87, 37, false),
            ("Q618_V47_800_L256_448_t28_33p",   &S618_V47_800,  96, 37, false),
            ("Q618_V47_868_L256_384_t28_30p",   &S618_V47_868, 102, 37, false),
        ];

        let mut base_fin = 0u64;
        let mut base_raw = 0u64;
        for &(label, spec, out_t28, yb, v46) in &cfgs {
            let mut rows = Vec::new();
            emit_b_618_w4_cfg(&mut |r| rows.push(r), spec, 64, 40, 0, 47, out_t28, yb, v46);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 617, "{label}: max_q={max_q} > 617!");
            let rows_ref = &rows[..];
            let b_ref = &batches618[..];
            let dy_ref = &dy_s_618[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_132, q255_493, q493_617, b_out_618) =
                        (&q0_256, &q256_512, &q0_132, &q255_493, &q493_617, &b_out_618);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut fn_c, mut fp_c, mut ab, mut pb, mut cb) = (0, 0, 0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w6a-618-{label}-{bi}").as_bytes());
                            let mut sim = Simulator::new(618, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_132, &mut sim.qubits);
                            pack_u256(dy_s, q255_493, &mut sim.qubits);
                            pack_u256(&bt.v1, q493_617, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[617] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[237 + j] = m;
                                hmr.push([12, 237 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out_618, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi {
                                    vb += 1; hm &= !(1u64 << s);
                                    if got_hi[s].is_zero() { fn_c += 1; } else { fp_c += 1; }
                                }
                            }
                            for q in 132..237 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, fn_c, fp_c, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; tot.4 += r.4; tot.5 += r.5; }
                tot
            });
            drop(rows);
            assert_eq!((tot.3, tot.4, tot.5), (0, 0, 0), "{label}: anc/ph/cl dirt!");
            if base_raw == 0 { base_raw = raw_ops; }
            if base_fin == 0 || tot.0 <= 16 {
                let st = run_exact_final_pipeline_stream(|out| {
                    emit_b_618_w4_cfg(out, spec, 64, 40, 0, 47, out_t28, yb, v46);
                });
                if base_fin == 0 { base_fin = st.final_ops; }
                eprintln!(
                    "  [W6A-618] {:<32} | 8192: val={:>2} (FN={:>2} FP={:>2} est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    label, tot.0, tot.1, tot.2, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W6A-618] {:<32} | 8192: val={:>2} (FN={:>2} FP={:>2} est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M ({:+6.2}M) [FINAL SKIPPED: val>16]",
                    label, tot.0, tot.1, tot.2, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                    raw_ops as f64 / 1e6, (raw_ops as i64 - base_raw as i64) as f64 / 1e6,
                );
            }
        }
    }

    // =========================================================================
    // PART B: Quick ScanB_620 L_inner=512 / L_inner=640 Corner-Sag Buyback Check (8,192 paired shots!)
    // =========================================================================
    eprintln!("\n================ WAVE 6B: ScanB_620 L_inner=512/640 CORNER-SAG BUYBACK (8,192 PAIRED SHOTS) ================");
    {
        let batches = gen_real_batches(128, b"w6-scanb620-l512-8192-v1");
        let dy_s_batches: Vec<[alloy_primitives::U256; 64]> = batches
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w6-p0-620-{bi}").as_bytes());
                let mut sim = Simulator::new(620, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();
        drop(p0_raw);

        let q0_131: Vec<u16> = (0..131).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let b_out: Vec<u16> = (238..256).collect();
        const S620_376_L640: [(usize, usize); 4] = [(640, 128), (576, 26), (1024, 33), (384, 1)];
        const S620_448_L512: [(usize, usize); 2] = [(512, 192), (1024, 32)];

        let mut base_fin = 0u64;
        for &(label, kind) in &[
            ("Q620_M0_630_b41(BASE)", 0u8),
            ("Q620_M5_346_w46_L768(P15_DEF)", 1u8),
            ("Q620_M4_376_w46_L640_b40_y37", 2u8),
            ("Q620_M4_448_w46_L512_b40_y37", 3u8),
        ] {
            let emit_one = |out: &mut dyn FnMut(Row)| match kind {
                0 => { DEV_SCANB_W3_MODE.store(0, Ordering::Relaxed); emit_b_620_630blk(out); }
                1 => { DEV_SCANB_W3_MODE.store(6, Ordering::Relaxed); emit_b_620_630blk(out); }
                2 => { emit_b_620_w6_cfg(out, &S620_376_L640, 64, 40, 0, 46, 34, 37); }
                _ => { emit_b_620_w6_cfg(out, &S620_448_L512, 64, 40, 0, 46, 32, 37); }
            };
            let mut rows = Vec::new();
            emit_one(&mut |r| rows.push(r));
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{label}: max_q={max_q} > 619!");
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let dy_ref = &dy_s_batches[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q494_619, b_out) =
                        (&q0_256, &q256_512, &q0_131, &q494_619, &b_out);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut fn_c, mut fp_c, mut ab, mut pb, mut cb) = (0, 0, 0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w6b-620-{label}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                            pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                            pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi {
                                    vb += 1; hm &= !(1u64 << s);
                                    if got_hi[s].is_zero() { fn_c += 1; } else { fp_c += 1; }
                                }
                            }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, fn_c, fp_c, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; tot.4 += r.4; tot.5 += r.5; }
                tot
            });
            drop(rows);
            assert_eq!((tot.3, tot.4, tot.5), (0, 0, 0), "{label}: anc/ph/cl dirt!");
            let st = run_exact_final_pipeline_stream(|out| emit_one(out));
            if base_fin == 0 { base_fin = st.final_ops; }
            eprintln!(
                "  [W6B-620] {:<32} | 8192: val={:>2} (FN={:>2} FP={:>2} est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                label, tot.0, tot.1, tot.2, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
            );
        }
    }

    DEV_SCANB_W3_MODE.store(6, Ordering::Relaxed);
    eprintln!("[DONE] test_wave6_scanb618_lowlam_and_620_l512 elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave6c_kcenter_ycl_and_scani_fp17_cert() {
    use super::bigscan_e1_fp17_626::{
        emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_KCENTER, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_KCENTER,
        DEV_F18_RNSY_W2, DEV_F18_SPV25_FAST,
    };
    use super::cuts_628_wire::{decode_patch0_and_patch15_626, transform_patch0_628};
    use super::cuts_walkscans_e19::{
        emit_b_618_w4_cfg, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_BREAK,
        DEV_SCANBP_ASYM_MODE, DEV_SCANBP_ODD_SCALE, DEV_SCANI_ASYM_MODE,
    };
    use super::scan_compress_lab::{DEV_SCANB_W4_BREAK, DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W1_ENTRY_HMR_E18_620, W2_ENTRY_HMR_E18_620};
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_F18_RNSY_W2.store(0, Ordering::Relaxed);
    DEV_SCANBP_ODD_SCALE.store(1, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_F18_KCENTER.store(0, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_E5_KCENTER.store(0, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);
    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
    DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);

    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr = 8usize;

    // =========================================================================
    // PART 1: F18_620 EXACT REVERSIBLE k-CENTERING + y_cl=39 + v_cl=57/56 (4,096 PAIRED + BREAK CONTROL)
    // =========================================================================
    eprintln!("\n================ WAVE 6C PART 1: F18_620 k-CENTERING + y_cl=39 + v_cl=57/56 (4,096 PAIRED + FINAL) ================");
    {
        let batches = gen_real_batches(64, b"w6c-f18-kcenter-4096-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_f18(20);
        let mut base_fin = 0u64;
        let mut base_vb = 0usize;
        for &(tag, y_cl, v_cl, kc, nb, is_base, is_brk) in &[
            ("F18_BASE(y40_v58_kc0_sp25)", 40usize, 58usize, 0u8, 64usize, true, false),
            ("F18_y40_v56_kc1(sp27)",      40usize, 56usize, 1u8, 64usize, false, false),
            ("F18_y39_v56_kc1(sp28)",      39usize, 56usize, 1u8, 64usize, false, false),
            ("F18_BREAK_kc2(256sh)",       40usize, 58usize, 2u8,  4usize, false, true),
        ] {
            DEV_F18_KCENTER.store(kc, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
            emit_f18_620_ex(&mut |r| rows.push(r), y_cl, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let nt = n_thr.min(nb);
            let chunk_sz = (nb + nt - 1) / nt;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..nt {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut fn_c, mut fp_c, mut ab, mut pb, mut cb) = (0, 0, 0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w6c-f18-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, r_full, &mut sim.qubits);
                            pack_u256(&bt.lam, y_full, &mut sim.qubits);
                            pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let out_hi = unpack_u256(&(131..151u16).collect::<Vec<_>>(), &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gy[s] != bt.lam[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                    if out_hi[s].is_zero() { fn_c += 1; } else { fp_c += 1; }
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, fn_c, fp_c, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; tot.4 += r.4; tot.5 += r.5; }
                tot
            });
            drop(rows);
            if is_brk {
                assert!(tot.0 >= 200, "{tag}: deliberate break control must fail >= 200/256, got {}", tot.0);
                eprintln!("  [BRK-F18]  {:<28} | {:4}: val={:>3} (FN={:>3} FP={:>3}) CAUGHT!", tag, nb * 64, tot.0, tot.1, tot.2);
                continue;
            }
            assert_eq!((tot.3, tot.4, tot.5), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            if is_base { base_vb = tot.0; }
            if is_base || tot.0 <= base_vb + 2 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
                    emit_f18_620_ex(out, y_cl, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
                });
                if is_base { base_fin = st.final_ops; }
                eprintln!(
                    "  [W6C-F18]  {:<28} | 4096: val={:>2} (FN={:>2} FP={:>2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, tot.1, tot.2, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W6C-F18]  {:<28} | 4096: val={:>2} (FN={:>2} FP={:>2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M [FINAL SKIPPED: val>{}]",
                    tag, tot.0, tot.1, tot.2, max_q, raw_ops as f64 / 1e6, base_vb + 2,
                );
            }
        }
        DEV_F18_KCENTER.store(0, Ordering::Relaxed);
    }

    // =========================================================================
    // PART 2: E5_620 EXACT REVERSIBLE k-CENTERING + y_cl=39 + v_cl=61/60 (4,096 PAIRED + BREAK CONTROL)
    // =========================================================================
    eprintln!("\n================ WAVE 6C PART 2: E5_620 k-CENTERING + y_cl=39 + v_cl=61/60 (4,096 PAIRED + FINAL) ================");
    {
        let batches = gen_real_batches(64, b"w6c-e5-kcenter-4096-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        let mut base_fin = 0u64;
        let mut base_vb = 0usize;
        for &(tag, y_cl, v_cl, kc, nb, is_base, is_brk) in &[
            ("E5_BASE(y40_v62_kc0_sp20)",  40usize, 62usize, 0u8, 64usize, true, false),
            ("E5_y39_v61_kc1(sp22)",       39usize, 61usize, 1u8, 64usize, false, false),
            ("E5_y39_v60_kc1(sp23)",       39usize, 60usize, 1u8, 64usize, false, false),
            ("E5_BREAK_kc2(256sh)",        40usize, 62usize, 2u8,  4usize, false, true),
        ] {
            DEV_E5_KCENTER.store(kc, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), y_cl, v_cl, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let nt = n_thr.min(nb);
            let chunk_sz = (nb + nt - 1) / nt;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..nt {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut fn_c, mut fp_c, mut ab, mut pb, mut cb) = (0, 0, 0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w6c-e5-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, r_full, &mut sim.qubits);
                            pack_u256(&bt.y10, y_full, &mut sim.qubits);
                            pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let out_hi = unpack_u256(&(131..151u16).collect::<Vec<_>>(), &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                    if out_hi[s].is_zero() { fn_c += 1; } else { fp_c += 1; }
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, fn_c, fp_c, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; tot.4 += r.4; tot.5 += r.5; }
                tot
            });
            drop(rows);
            if is_brk {
                assert!(tot.0 >= 200, "{tag}: deliberate break control must fail >= 200/256, got {}", tot.0);
                eprintln!("  [BRK-E5]   {:<28} | {:4}: val={:>3} (FN={:>3} FP={:>3}) CAUGHT!", tag, nb * 64, tot.0, tot.1, tot.2);
                continue;
            }
            assert_eq!((tot.3, tot.4, tot.5), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            if is_base { base_vb = tot.0; }
            if is_base || tot.0 <= base_vb + 2 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20);
                    emit_e5_scan_dp_620_cfg(out, y_cl, v_cl, 64, 42, 32, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0);
                });
                if is_base { base_fin = st.final_ops; }
                eprintln!(
                    "  [W6C-E5]   {:<28} | 4096: val={:>2} (FN={:>2} FP={:>2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                    tag, tot.0, tot.1, tot.2, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W6C-E5]   {:<28} | 4096: val={:>2} (FN={:>2} FP={:>2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M [FINAL SKIPPED: val>{}]",
                    tag, tot.0, tot.1, tot.2, max_q, raw_ops as f64 / 1e6, base_vb + 2,
                );
            }
        }
        DEV_E5_KCENTER.store(0, Ordering::Relaxed);
    }

    // =========================================================================
    // PART 3: ScanI_620 (v56 b42/t32) & Fp17_620 (v54 b40/t32) LOW-LAM HIGH-ROI CHECK (4,096 PAIRED + FINAL)
    // =========================================================================
    eprintln!("\n================ WAVE 6C PART 3: ScanI_620 (b42/t32) & Fp17_620 (b40/t32) (4,096 PAIRED + FINAL) ================");
    {
        let batches = gen_real_batches(64, b"w6c-scani-fp17-4096-v1");
        let curve = secp_curve();
        let p_secp = curve.modulus;
        let q256_494: Vec<u16> = (256..494).collect();
        let mut base_fin = 0u64;
        for &(tag, b_in, top_w, is_base) in &[
            ("ScanI_v56_b43_t33(BASE)", 43usize, 33usize, true),
            ("ScanI_v56_b42_t32(W6C)",  42usize, 32usize, false),
        ] {
            let mut rows = Vec::new();
            emit_i_620(&mut |r| rows.push(r), 40, 56, b_in, top_w, 6);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q256_494) = (&q0_256, &q256_512, &q256_494);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w6c-i-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            let mut u1 = [alloy_primitives::U256::ZERO; 64];
                            for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                            pack_u256(&u1, q0_256, &mut sim.qubits);
                            pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[494 + j] = m;
                                hmr.push([12, 494 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let gl = unpack_u256(q256_512, &sim.qubits);
                            let gu = unpack_u256(q0_256, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gl[s] != bt.lam[s] || gu[s] != u1[s] { vb += 1; hm &= !(1u64 << s); }
                            }
                            for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            let st = run_exact_final_pipeline_stream(|out| emit_i_620(out, 40, 56, b_in, top_w, 6));
            if is_base { base_fin = st.final_ops; }
            eprintln!(
                "  [W6C-I]    {:<28} | 4096: val={:>2} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                tag, tot.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
            );
        }

        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        let eb = m6_erase_bits_e1(true, 17);
        base_fin = 0;
        for &(tag, b_in, top_w, is_base) in &[
            ("Fp17_v54_b41_t33(BASE)", 41usize, 33usize, true),
            ("Fp17_v54_b40_t32(W6C)",  40usize, 32usize, false),
        ] {
            let mut rows = Vec::new();
            set_m6b_tls_overrides(125, 17);
            emit_fp17_620_ex(&mut |r| rows.push(r), false, 39, 54, 12, b_in, top_w, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                        (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut y_in = [alloy_primitives::U256::ZERO; 64];
                            for s in 0..64 {
                                let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                let sum = p3.1.overflowing_add(bt.b[s]);
                                y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                            }
                            let mut sx = xof_seeded(format!("w6c-fp-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.v3, r_full, &mut sim.qubits);
                            pack_u256(&y_in, y_full, &mut sim.qubits);
                            pack_u256(&bt.r3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(17);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.r3[s].bit(114 + j) { m |= 1u64 << s; } }
                                sim.qubits[125 + j] = m;
                                hmr.push([12, 125 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                            let gr = unpack_u256(&r_all, &sim.qubits);
                            let gv = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gr[s] != bt.r3[s] || gv[s] != bt.v3[s] || gy[s] != y_in[s] { vb += 1; hm &= !(1u64 << s); }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            let st = run_exact_final_pipeline_stream(|out| {
                set_m6b_tls_overrides(125, 17);
                emit_fp17_620_ex(out, false, 39, 54, 12, b_in, top_w, 0, 0, 0, 0);
                set_m6b_tls_overrides(0, 0);
            });
            if is_base { base_fin = st.final_ops; }
            eprintln!(
                "  [W6C-FP17] {:<28} | 4096: val={:>2} anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFINAL={:+6.2}M",
                tag, tot.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                (st.final_ops as i64 - base_fin as i64) as f64 / 1e6,
            );
        }
    }

    // =========================================================================
    // PART 4: ScanB_618 PANEL-2 INDEPENDENT 8,192-SHOT PAIRED CONFIRMATION (16,384 TOTAL SHOTS!)
    // =========================================================================
    eprintln!("\n================ WAVE 6C PART 4: ScanB_618 PANEL-2 CONFIRMATION (8,192 FRESH SHOTS -> 16,384 TOTAL!) ================");
    {
        let (mut p0_raw, _) = decode_patch0_and_patch15_626();
        transform_patch0_628(&mut p0_raw);
        let batches618 = gen_real_batches_asym124(128, b"w6c-scanb618-panel2-8192-v1");
        let dy_s_618: Vec<[alloy_primitives::U256; 64]> = batches618
            .iter()
            .enumerate()
            .map(|(bi, bt)| {
                let mut sx = xof_seeded(format!("w6c-p0-618-{bi}").as_bytes());
                let mut sim = Simulator::new(618, 65536, &mut sx);
                pack_u256(&bt.a, &q0_256, &mut sim.bits);
                pack_u256(&bt.b, &q256_512, &mut sim.bits);
                pack_u256(&bt.x1, &q0_256, &mut sim.qubits);
                pack_u256(&bt.y1, &q256_512, &mut sim.qubits);
                let mut st = SimExecState::new();
                sim_rows(&mut sim, &mut st, &p0_raw);
                unpack_u256(&q256_512, &sim.qubits)
            })
            .collect();
        drop(p0_raw);

        let q0_132: Vec<u16> = (0..132).collect();
        let q255_493: Vec<u16> = (255..493).collect();
        let q493_617: Vec<u16> = (493..617).collect();
        let b_out_618: Vec<u16> = (237..255).collect();
        const S618_1152: [(usize, usize); 2] = [(256, 320), (192, 256)];
        const S618_V46_598: [(usize, usize); 4] = [(384, 170), (448, 1), (512, 127), (320, 1)];
        const S618_V46_698: [(usize, usize); 3] = [(320, 196), (448, 152), (256, 1)];

        for &(label, spec, out_t28, yb, v46) in &[
            ("Q618_B0_1152_v47_t29(P2_BASE)", &S618_1152[..],    0usize, 37usize, false),
            ("Q618_V46_598_L384_512_t28_50p", &S618_V46_598[..], 128usize, 37usize, true),
        ] {
            let mut rows = Vec::new();
            emit_b_618_w4_cfg(&mut |r| rows.push(r), spec, 64, 40, 0, 47, out_t28, yb, v46);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 617);
            let rows_ref = &rows[..];
            let b_ref = &batches618[..];
            let dy_ref = &dy_s_618[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_132, q255_493, q493_617, b_out_618) =
                        (&q0_256, &q256_512, &q0_132, &q255_493, &q493_617, &b_out_618);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut fn_c, mut fp_c, mut ab, mut pb, mut cb) = (0, 0, 0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w6c-p2-{label}-{bi}").as_bytes());
                            let mut sim = Simulator::new(618, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_132, &mut sim.qubits);
                            pack_u256(dy_s, q255_493, &mut sim.qubits);
                            pack_u256(&bt.v1, q493_617, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[617] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[237 + j] = m;
                                hmr.push([12, 237 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out_618, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi {
                                    vb += 1; hm &= !(1u64 << s);
                                    if got_hi[s].is_zero() { fn_c += 1; } else { fp_c += 1; }
                                }
                            }
                            for q in 132..237 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, fn_c, fp_c, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; tot.4 += r.4; tot.5 += r.5; }
                tot
            });
            drop(rows);
            assert_eq!((tot.3, tot.4, tot.5), (0, 0, 0), "{label}: anc/ph/cl dirt!");
            eprintln!(
                "  [W6C-P2]   {:<32} | 8192: val={:>2} (FN={:>2} FP={:>2} est9k={:5.2}) anc=0 ph=0 cl=0 max_q={}",
                label, tot.0, tot.1, tot.2, tot.0 as f64 * 9024.0 / 8192.0, max_q,
            );
        }
    }

    eprintln!("[DONE] test_wave6c_kcenter_ycl_and_scani_fp17_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave7_f18_scanbp_scani_q619_q618_cert() {
    use super::bigscan_e1_fp17_626::{
        emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_KCENTER, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_KCENTER,
        DEV_F18_RNSY_W2, DEV_F18_SPV25_FAST,
    };
    use super::cuts_walkscans_e19::{
        emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_KCENTER,
        DEV_SCANBP_ODD_SCALE, DEV_SCANI_ASYM_MODE, DEV_SCANI_PREADD_K0,
    };
    use super::scan_compress_lab::{DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_F18_RNSY_W2.store(0, Ordering::Relaxed);
    DEV_SCANBP_ODD_SCALE.store(1, Ordering::Relaxed);
    DEV_SCANBP_KCENTER.store(0, Ordering::Relaxed);
    DEV_SCANI_PREADD_K0.store(1, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_F18_KCENTER.store(0, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_E5_KCENTER.store(0, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);

    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr = 8usize;

    // =========================================================================
    // PART 1: F18_620 k-CENTERING (8,192 PAIRED): Q=619 FREE LAM BUYBACK (v58 kc0 vs kc1) + Q=620/618 (y39/v57, y38/v57)
    // =========================================================================
    eprintln!("\n================ WAVE 7 PART 1: F18_620 k-CENTERING (8,192 PAIRED: Q619 LAM BUYBACK + y39/v57 + y38/v57) ================");
    {
        let batches = gen_real_batches(128, b"w7-f18-kcenter-8192-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_f18(20);
        let base_fin: i64 = 577_230_000; // Sealed Wave 6C [M] F18_BASE(y40_v58_kc0_sp25) = 577.23M
        for &(tag, y_cl, v_cl, kc, nb, do_fin) in &[
            ("F18_BASE(y40_v58_kc0_8k)",      40usize, 58usize, 0u8, 128usize, false),
            ("F18_Q619_LAM(y40_v58_kc1_8k)",  40usize, 58usize, 1u8, 128usize, true),
            ("F18_y39_v57_kc1(sp27_8k)",      39usize, 57usize, 1u8, 128usize, true),
            ("F18_y38_v57_kc1(618_sp26_4k)",  38usize, 57usize, 1u8,  64usize, true),
        ] {
            DEV_F18_KCENTER.store(kc, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
            emit_f18_620_ex(&mut |r| rows.push(r), y_cl, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let chunk_sz = (nb + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w7-f18-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, r_full, &mut sim.qubits);
                            pack_u256(&bt.lam, y_full, &mut sim.qubits);
                            pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gy[s] != bt.lam[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            let nshots = nb * 64;
            if do_fin && tot.0 <= 12 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
                    emit_f18_620_ex(out, y_cl, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
                });
                eprintln!(
                    "  [W7-F18]   {:<30} | {:4}: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFIN_vs_B={:+6.2}M",
                    tag, nshots, tot.0, tot.0 as f64 * 9024.0 / nshots as f64, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin) as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W7-F18]   {:<30} | {:4}: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M [FINAL_REF/SKIP]",
                    tag, nshots, tot.0, tot.0 as f64 * 9024.0 / nshots as f64, max_q, raw_ops as f64 / 1e6,
                );
            }
        }
        DEV_F18_KCENTER.store(0, Ordering::Relaxed);
    }

    // =========================================================================
    // PART 2: E5_620 Q=619 FREE LAM BUYBACK PROOF (y40/v61 kc=0 vs kc=1, 8,192 PAIRED SHOTS!)
    // =========================================================================
    eprintln!("\n================ WAVE 7 PART 2: E5_620 Q619 FREE LAM BUYBACK (y40/v61 kc=0 vs kc=1, 8,192 PAIRED) ================");
    {
        let batches = gen_real_batches(128, b"w7-e5-q619-lam-8192-v1");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        for &(tag, kc) in &[
            ("E5_Q619_UNCENT(y40_v61_kc0_8k)", 0u8),
            ("E5_Q619_KCENT(y40_v61_kc1_8k)",  1u8),
        ] {
            DEV_E5_KCENTER.store(kc, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), 40, 61, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w7-e5-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, r_full, &mut sim.qubits);
                            pack_u256(&bt.y10, y_full, &mut sim.qubits);
                            pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            eprintln!(
                "  [W7-E5]    {:<30} | 8192: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M",
                tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q, raw_ops as f64 / 1e6,
            );
        }
        DEV_E5_KCENTER.store(0, Ordering::Relaxed);
    }

    // =========================================================================
    // PART 3: ScanBp_620 ZERO-GATE k-CENTERING (M_85 + PreAdd + k_cent_blk, 4,096 PAIRED + BREAK CONTROL)
    // =========================================================================
    eprintln!("\n================ WAVE 7 PART 3: ScanBp_620 ZERO-GATE k-CENTERING (4,096 PAIRED + FINAL + BREAK) ================");
    {
        let batches = gen_real_batches(64, b"w7-scanbp-kcenter-4096-v1");
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        let base_fin: i64 = 164_580_000; // Sealed Patch #16 [M] ScanBp_620(y38_v57_b42_t32) = 164.58M
        for &(tag, y_cl, v_cl, b_in, top_w, kc, nb, do_fin, is_brk) in &[
            ("ScanBp_BASE(y38_v57_b42t32_kc0)", 38usize, 57usize, 42usize, 32usize, 0u8, 64usize, false, false),
            ("ScanBp_y38_v55_b42t32_kc1",       38usize, 55usize, 42usize, 32usize, 1u8, 64usize, true,  false),
            ("ScanBp_y37_v55_b41t31_kc1",       37usize, 55usize, 41usize, 31usize, 1u8, 64usize, true,  false),
            ("ScanBp_BREAK_kc2(256sh)",         38usize, 57usize, 42usize, 32usize, 2u8,  4usize, false, true),
        ] {
            DEV_SCANBP_KCENTER.store(kc, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_bp_620(&mut |r| rows.push(r), y_cl, v_cl, b_in, top_w, 6, 2);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let nt = n_thr.min(nb);
            let chunk_sz = (nb + nt - 1) / nt;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..nt {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                        (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w7-bp-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                            pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                            pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                            let glam = unpack_u256(&lam_all, &sim.qubits);
                            let gr = unpack_u256(q0_131, &sim.qubits);
                            let gv = unpack_u256(q494_619, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] {
                                    vb += 1; hm &= !(1u64 << s);
                                }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            if is_brk {
                assert!(tot.0 >= 200, "{tag}: deliberate break control must fail >= 200/256, got {}", tot.0);
                eprintln!("  [BRK-BP]   {:<32} | {:4}: val={:>3} CAUGHT!", tag, nb * 64, tot.0);
                continue;
            }
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            if do_fin && tot.0 <= 3 {
                let st = run_exact_final_pipeline_stream(|out| emit_bp_620(out, y_cl, v_cl, b_in, top_w, 6, 2));
                eprintln!(
                    "  [W7-BP]    {:<32} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFIN={:+6.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin) as f64 / 1e6,
                );
            } else {
                eprintln!(
                    "  [W7-BP]    {:<32} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M [FINAL_REF/SKIP]",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q, raw_ops as f64 / 1e6,
                );
            }
        }
        DEV_SCANBP_KCENTER.store(0, Ordering::Relaxed);
    }

    // =========================================================================
    // PART 4: 4-SALT (16,384-SHOT!) CONFIRMATION: ScanI_v56_b42_t32 (PreAdd=1) & Fp17_v54_b40_t32
    // =========================================================================
    eprintln!("\n================ WAVE 7 PART 4: 4-SALT (16,384-SHOT) ScanI b42/t32 (PreAdd) & Fp17 b40/t32 ================");
    {
        let curve = secp_curve();
        let p_secp = curve.modulus;
        let q256_494: Vec<u16> = (256..494).collect();
        // Exact FINAL check for ScanI PreAdd=0 vs PreAdd=1 on b43/t33 and b42/t32:
        DEV_SCANI_PREADD_K0.store(0, Ordering::Relaxed);
        let st_i_num = run_exact_final_pipeline_stream(|out| emit_i_620(out, 40, 56, 43, 33, 6));
        DEV_SCANI_PREADD_K0.store(1, Ordering::Relaxed);
        let st_i_pre = run_exact_final_pipeline_stream(|out| emit_i_620(out, 40, 56, 43, 33, 6));
        let st_i_t32 = run_exact_final_pipeline_stream(|out| emit_i_620(out, 40, 56, 42, 32, 6));
        eprintln!(
            "  [W7-I-FIN] ScanI b43t33 Num={:.2}M -> PreAdd={:.2}M ({:+.2}M) | b42t32 PreAdd={:.2}M ({:+.2}M vs Num)",
            st_i_num.final_ops as f64 / 1e6, st_i_pre.final_ops as f64 / 1e6,
            (st_i_pre.final_ops as i64 - st_i_num.final_ops as i64) as f64 / 1e6,
            st_i_t32.final_ops as f64 / 1e6,
            (st_i_t32.final_ops as i64 - st_i_num.final_ops as i64) as f64 / 1e6,
        );

        let mut rows_i_base = Vec::new();
        DEV_SCANI_PREADD_K0.store(0, Ordering::Relaxed);
        emit_i_620(&mut |r| rows_i_base.push(r), 40, 56, 43, 33, 6);
        let mut rows_i_t32 = Vec::new();
        DEV_SCANI_PREADD_K0.store(1, Ordering::Relaxed);
        emit_i_620(&mut |r| rows_i_t32.push(r), 40, 56, 42, 32, 6);

        let mut i_base_salts = [0usize; 4];
        let mut i_t32_salts = [0usize; 4];
        for salt in 0..4usize {
            let batches = gen_real_batches(64, format!("w7-4salt-scani-s{salt}").as_bytes());
            for (is_t32, rows_ref) in [(false, &rows_i_base[..]), (true, &rows_i_t32[..])] {
                let b_ref = &batches[..];
                let chunk_sz = (64 + n_thr - 1) / n_thr;
                let tot = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..n_thr {
                        let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                        if lo >= hi { continue; }
                        let (q0_256, q256_512, q256_494) = (&q0_256, &q256_512, &q256_494);
                        hs.push(sc.spawn(move || {
                            let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                            for bi in lo..hi {
                                let bt = &b_ref[bi];
                                let mut sx = xof_seeded(format!("w7-i-s{salt}-{is_t32}-{bi}").as_bytes());
                                let mut sim = Simulator::new(620, 65536, &mut sx);
                                pack_u256(&bt.a, q0_256, &mut sim.bits);
                                pack_u256(&bt.b, q256_512, &mut sim.bits);
                                let mut u1 = [alloy_primitives::U256::ZERO; 64];
                                for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                                pack_u256(&u1, q0_256, &mut sim.qubits);
                                pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                                let mut hmr = Vec::with_capacity(18);
                                for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                                    let mut m = 0u64;
                                    for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                    sim.qubits[494 + j] = m;
                                    hmr.push([12, 494 + j as u16, b_id, NONE]);
                                }
                                let mut st = SimExecState::new();
                                sim_rows(&mut sim, &mut st, &hmr);
                                sim_rows(&mut sim, &mut st, rows_ref);
                                let gl = unpack_u256(q256_512, &sim.qubits);
                                let gu = unpack_u256(q0_256, &sim.qubits);
                                let mut hm = u64::MAX;
                                for s in 0..64 {
                                    if gl[s] != bt.lam[s] || gu[s] != u1[s] { vb += 1; hm &= !(1u64 << s); }
                                }
                                for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                pb += (sim.phase & hm).count_ones() as usize;
                                for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                            }
                            (vb, ab, pb, cb)
                        }));
                    }
                    let mut tot = (0, 0, 0, 0);
                    for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                    tot
                });
                assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "ScanI 4salt anc/ph/cl dirt!");
                if is_t32 { i_t32_salts[salt] = tot.0; } else { i_base_salts[salt] = tot.0; }
            }
        }
        drop(rows_i_base); drop(rows_i_t32);
        let ib_sum: usize = i_base_salts.iter().sum();
        let it_sum: usize = i_t32_salts.iter().sum();
        eprintln!(
            "  [W7-I-4S]  ScanI_v56_b43t33(BASE) 4x4096={:?} tot={}/16384 (est9k={:.2}) | b42t32+PreAdd 4x4096={:?} tot={}/16384 (est9k={:.2})",
            i_base_salts, ib_sum, ib_sum as f64 * 9024.0 / 16384.0,
            i_t32_salts, it_sum, it_sum as f64 * 9024.0 / 16384.0,
        );

        // 4-salt (16,384-shot) Fp17_v54_b41_t33 vs Fp17_v54_b40_t32:
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        let eb = m6_erase_bits_e1(true, 17);
        let mut rows_fp_base = Vec::new();
        set_m6b_tls_overrides(125, 17);
        emit_fp17_620_ex(&mut |r| rows_fp_base.push(r), false, 39, 54, 12, 41, 33, 0, 0, 0, 0);
        let mut rows_fp_t32 = Vec::new();
        emit_fp17_620_ex(&mut |r| rows_fp_t32.push(r), false, 39, 54, 12, 40, 32, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);

        let mut fp_base_salts = [0usize; 4];
        let mut fp_t32_salts = [0usize; 4];
        for salt in 0..4usize {
            let batches = gen_real_batches(64, format!("w7-4salt-fp17-s{salt}").as_bytes());
            for (is_t32, rows_ref) in [(false, &rows_fp_base[..]), (true, &rows_fp_t32[..])] {
                let b_ref = &batches[..];
                let chunk_sz = (64 + n_thr - 1) / n_thr;
                let tot = std::thread::scope(|sc| {
                    let mut hs = Vec::new();
                    for t in 0..n_thr {
                        let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                        if lo >= hi { continue; }
                        let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                            (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                        hs.push(sc.spawn(move || {
                            let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                            for bi in lo..hi {
                                let bt = &b_ref[bi];
                                let mut y_in = [alloy_primitives::U256::ZERO; 64];
                                for s in 0..64 {
                                    let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                    let sum = p3.1.overflowing_add(bt.b[s]);
                                    y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                                }
                                let mut sx = xof_seeded(format!("w7-fp-s{salt}-{is_t32}-{bi}").as_bytes());
                                let mut sim = Simulator::new(620, 65536, &mut sx);
                                pack_u256(&bt.a, q0_256, &mut sim.bits);
                                pack_u256(&bt.b, q256_512, &mut sim.bits);
                                pack_u256(&bt.v3, r_full, &mut sim.qubits);
                                pack_u256(&y_in, y_full, &mut sim.qubits);
                                pack_u256(&bt.r3, p_lo, &mut sim.qubits);
                                let mut sm = 0u64;
                                for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                                sim.qubits[619] = sm;
                                let mut hmr = Vec::with_capacity(17);
                                for (j, &b_id) in eb.iter().enumerate() {
                                    let mut m = 0u64;
                                    for s in 0..64 { if bt.r3[s].bit(114 + j) { m |= 1u64 << s; } }
                                    sim.qubits[125 + j] = m;
                                    hmr.push([12, 125 + j as u16, b_id, NONE]);
                                }
                                let mut st = SimExecState::new();
                                sim_rows(&mut sim, &mut st, &hmr);
                                sim_rows(&mut sim, &mut st, rows_ref);
                                let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                                let gr = unpack_u256(&r_all, &sim.qubits);
                                let gv = unpack_u256(r_full, &sim.qubits);
                                let gy = unpack_u256(y_full, &sim.qubits);
                                let mut hm = u64::MAX;
                                for s in 0..64 {
                                    if gr[s] != bt.r3[s] || gv[s] != bt.v3[s] || gy[s] != y_in[s] { vb += 1; hm &= !(1u64 << s); }
                                }
                                if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                                for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                                pb += (sim.phase & hm).count_ones() as usize;
                                for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                            }
                            (vb, ab, pb, cb)
                        }));
                    }
                    let mut tot = (0, 0, 0, 0);
                    for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                    tot
                });
                assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "Fp17 4salt anc/ph/cl dirt!");
                if is_t32 { fp_t32_salts[salt] = tot.0; } else { fp_base_salts[salt] = tot.0; }
            }
        }
        let fb_sum: usize = fp_base_salts.iter().sum();
        let ft_sum: usize = fp_t32_salts.iter().sum();
        eprintln!(
            "  [W7-FP-4S] Fp17_v54_b41t33(BASE)  4x4096={:?} tot={}/16384 (est9k={:.2}) | b40t32 4x4096={:?} tot={}/16384 (est9k={:.2})",
            fp_base_salts, fb_sum, fb_sum as f64 * 9024.0 / 16384.0,
            fp_t32_salts, ft_sum, ft_sum as f64 * 9024.0 / 16384.0,
        );
    }

    eprintln!("[DONE] test_wave7_f18_scanbp_scani_q619_q618_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave8a_v2_6_fast_sgn_e1_618_cert() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides,
        DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_KCENTER, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_KCENTER,
        DEV_F18_RNSY_W2, DEV_F18_SPV25_FAST,
    };
    use super::cuts_walkscans_e19::{
        emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_KCENTER,
        DEV_SCANBP_ODD_SCALE, DEV_SCANI_ASYM_MODE, DEV_SCANI_PREADD_K0,
    };
    use super::scan_compress_lab::{DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_F18_RNSY_W2.store(0, Ordering::Relaxed);
    DEV_SCANBP_ODD_SCALE.store(1, Ordering::Relaxed);
    DEV_SCANBP_KCENTER.store(0, Ordering::Relaxed);
    DEV_SCANI_PREADD_K0.store(1, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_F18_KCENTER.store(1, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_E5_KCENTER.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);

    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr = 8usize;
    let curve = secp_curve();
    let p_secp = curve.modulus;

    // =========================================================================
    // PART 1: F18_620 (y39/v57/kc1, 8,192 PAIRED) & F18_618 (y38/v57/kc1, 4,096 PAIRED): V2=2 vs V2=6 + BREAK5
    // =========================================================================
    if std::env::var("W8A_SKIP_P1").ok().as_deref() != Some("1") {
    eprintln!("\n================ WAVE 8A PART 1: F18_620 (8K) & F18_618 (4K) V2=2 vs V2=6 (By39/Bv41/dv2/SGN/P5=0/yc=+20 + fast_sgn) ================");
    {
        let batches = gen_real_batches(128, b"w8a-f18-v2-6-paired-8192");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_f18(20);
        let mut base_fin_620 = 0i64;
        let mut base_fin_618 = 0i64;
        for &(tag, y_cl, v_cl, v2_mode, nb, brk) in &[
            ("F18_620_V2=2(BASE)",      39usize, 57usize, 2u8, 128usize, 0u8),
            ("F18_620_V2=6(W8A)",       39usize, 57usize, 6u8, 128usize, 0u8),
            ("F18_618_V2=2(y38_BASE)",  38usize, 57usize, 2u8,  64usize, 0u8),
            ("F18_618_V2=6(y38_W8A)",   38usize, 57usize, 6u8,  64usize, 0u8),
            ("F18_620_V2=6_BREAK5",     39usize, 57usize, 6u8,   4usize, 5u8),
        ] {
            DEV_SCAN_ASYM_V2.store(v2_mode, Ordering::Relaxed);
            DEV_SCAN_ASYM_V2_BREAK.store(brk, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
            emit_f18_620_ex(&mut |r| rows.push(r), y_cl, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q}");
            let rows_ref = &rows[..];
            let b_ref = &batches[..nb];
            let nt = n_thr.min(nb);
            let chunk_sz = (nb + nt - 1) / nt;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..nt {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(nb);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w8a-f18-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, r_full, &mut sim.qubits);
                            pack_u256(&bt.lam, y_full, &mut sim.qubits);
                            pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gy[s] != bt.lam[s] { vb += 1; hm &= !(1u64 << s); }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            if brk != 0 {
                assert!(tot.0 >= 40, "{tag}: deliberate BREAK5 must fail >= 40/256, got {}", tot.0);
                eprintln!("  [BRK5-F18] {:<24} | {:4}: val={:>3} CAUGHT!", tag, nb * 64, tot.0);
                continue;
            }
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            let nshots = nb * 64;
            if tot.0 <= 12 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
                    emit_f18_620_ex(out, y_cl, v_cl, 13, 64, 42, 32, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
                });
                if y_cl == 39 && v2_mode == 2 { base_fin_620 = st.final_ops as i64; }
                if y_cl == 38 && v2_mode == 2 { base_fin_618 = st.final_ops as i64; }
                let bf = if y_cl == 39 { base_fin_620 } else { base_fin_618 };
                eprintln!(
                    "  [W8A-F18]  {:<24} | {:4}: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M) | dFIN={:+6.2}M",
                    tag, nshots, tot.0, tot.0 as f64 * 9024.0 / nshots as f64, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - bf) as f64 / 1e6,
                );
            } else {
                eprintln!("  [W8A-F18]  {:<24} | {:4}: val={:>2} (SKIP FINAL) | RAW={:6.2}M", tag, nshots, tot.0, raw_ops as f64 / 1e6);
            }
        }
        DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);
    }
    }

    // =========================================================================
    // PART 2: E5_620 (y39/v61/kc1, 8,192 PAIRED): V2=2 vs V2=6
    // =========================================================================
    eprintln!("\n================ WAVE 8A PART 2: E5_620 (y39/v61/kc1, 8,192 PAIRED): V2=2 vs V2=6 ================");
    {
        let batches = gen_real_batches(128, b"w8a-e5-v2-6-paired-8192");
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        let mut base_fin = 0i64;
        for &(tag, v2_mode) in &[("E5_620_V2=2(BASE)", 2u8), ("E5_620_V2=6(W8A)", 6u8)] {
            DEV_SCAN_ASYM_V2.store(v2_mode, Ordering::Relaxed);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), 39, 61, 64, 42, 32, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let raw_ops = rows.len() as u64;
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..];
            let b_ref = &batches[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w8a-e5-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, r_full, &mut sim.qubits);
                            pack_u256(&bt.y10, y_full, &mut sim.qubits);
                            pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] { vb += 1; hm &= !(1u64 << s); }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} anc/ph/cl dirt!");
            if tot.0 <= 12 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20);
                    emit_e5_scan_dp_620_cfg(out, 39, 61, 64, 42, 32, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0);
                });
                if v2_mode == 2 { base_fin = st.final_ops as i64; }
                eprintln!(
                    "  [W8A-E5]   {:<24} | 8192: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M) | dFIN={:+6.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6,
                    (st.final_ops as i64 - base_fin) as f64 / 1e6,
                );
            } else {
                eprintln!("  [W8A-E5]   {:<24} | 8192: val={:>2} (SKIP FINAL) | RAW={:6.2}M", tag, tot.0, raw_ops as f64 / 1e6);
            }
        }
    }

    // =========================================================================
    // PART 3: ScanI_620, ScanBp_620, E1_620, Fp17_620 & E1_618(b39/t31!) (4,096 PAIRED EACH)
    // =========================================================================
    eprintln!("\n================ WAVE 8A PART 3: ScanI, ScanBp, E1_620, Fp17_620 & E1_618(b39/t31!) (4,096 PAIRED) ================");
    let batches4k = gen_real_batches(64, b"w8a-4scans-e1618-4096");
    // 3a. ScanI_620 (y40/v56/b42/t32)
    {
        let q256_494: Vec<u16> = (256..494).collect();
        let mut base_fin = 0i64;
        for &(tag, v2_mode) in &[("ScanI_620_V2=2(BASE)", 2u8), ("ScanI_620_V2=6(W8A)", 6u8)] {
            DEV_SCAN_ASYM_V2.store(v2_mode, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_i_620(&mut |r| rows.push(r), 40, 56, 42, 32, 6);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            let rows_ref = &rows[..]; let b_ref = &batches4k[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q256_494) = (&q0_256, &q256_512, &q256_494);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w8a-si-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            let mut u1 = [alloy_primitives::U256::ZERO; 64];
                            for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                            pack_u256(&u1, q0_256, &mut sim.qubits);
                            pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[494 + j] = m;
                                hmr.push([12, 494 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let gl = unpack_u256(q256_512, &sim.qubits);
                            let gu = unpack_u256(q0_256, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 { if gl[s] != bt.lam[s] || gu[s] != u1[s] { vb += 1; hm &= !(1u64 << s); } }
                            for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            let st = run_exact_final_pipeline_stream(|out| emit_i_620(out, 40, 56, 42, 32, 6));
            if v2_mode == 2 { base_fin = st.final_ops as i64; }
            eprintln!("  [W8A-SI]   {:<24} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFIN={:+6.2}M",
                tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, (st.final_ops as i64 - base_fin) as f64 / 1e6);
        }
    }
    // 3b. ScanBp_620 (y38/v57/b42/t32)
    {
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        let mut base_fin = 0i64;
        for &(tag, v2_mode) in &[("ScanBp_620_V2=2(BASE)", 2u8), ("ScanBp_620_V2=6(W8A)", 6u8)] {
            DEV_SCAN_ASYM_V2.store(v2_mode, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_bp_620(&mut |r| rows.push(r), 38, 57, 42, 32, 6, 2);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            let rows_ref = &rows[..]; let b_ref = &batches4k[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                        (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut sx = xof_seeded(format!("w8a-bp-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                            pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                            pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                            let glam = unpack_u256(&lam_all, &sim.qubits);
                            let gr = unpack_u256(q0_131, &sim.qubits);
                            let gv = unpack_u256(q494_619, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 { if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] { vb += 1; hm &= !(1u64 << s); } }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            let st = run_exact_final_pipeline_stream(|out| emit_bp_620(out, 38, 57, 42, 32, 6, 2));
            if v2_mode == 2 { base_fin = st.final_ops as i64; }
            eprintln!("  [W8A-BP]   {:<24} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M) | dFIN={:+6.2}M",
                tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, (st.final_ops as i64 - base_fin) as f64 / 1e6);
        }
    }
    // 3c. E1_620, Fp17_620, and E1_618_b39_t31 (proving b_in=39 rescue!)
    {
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        for &(tag, is_fp17, y_cl, v_cl, b_in, top_w, asym_m, v2_mode, ref_tag) in &[
            ("E1_620_V2=2(BASE)",          false, 39usize, 54usize, 40usize, 32usize, 2u8, 2u8, "e1_620"),
            ("E1_620_V2=6(W8A)",           false, 39usize, 54usize, 40usize, 32usize, 2u8, 6u8, "e1_620"),
            ("Fp17_620_V2=2(BASE)",        true,  39usize, 54usize, 40usize, 32usize, 2u8, 2u8, "fp_620"),
            ("Fp17_620_V2=6(W8A)",         true,  39usize, 54usize, 40usize, 32usize, 2u8, 6u8, "fp_620"),
            ("E1_618_b39_OLD(m32_off)",    false, 37usize, 55usize, 39usize, 31usize, 0u8, 2u8, "e1_618"),
            ("E1_618_b39_V2=2(m64_dv3)",   false, 37usize, 55usize, 39usize, 31usize, 2u8, 2u8, "e1_618"),
            ("E1_618_b39_V2=6(m64_W8A)",   false, 37usize, 55usize, 39usize, 31usize, 2u8, 6u8, "e1_618"),
        ] {
            DEV_E1_FP17_ASYM_MODE.store(asym_m, Ordering::Relaxed);
            DEV_SCAN_ASYM_V2.store(v2_mode, Ordering::Relaxed);
            let eb = m6_erase_bits_e1(is_fp17, 17);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(125, 17);
            if is_fp17 { emit_fp17_620_ex(&mut |r| rows.push(r), false, y_cl, v_cl, 12, b_in, top_w, 0, 0, 0, 0); }
            else       { emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, y_cl, v_cl, 12, b_in, top_w, 0, 0, 0, 0); }
            set_m6b_tls_overrides(0, 0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            let rows_ref = &rows[..]; let b_ref = &batches4k[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                        (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut y_in = [alloy_primitives::U256::ZERO; 64];
                            for s in 0..64 {
                                if is_fp17 {
                                    let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                    let sum = p3.1.overflowing_add(bt.b[s]);
                                    y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                                } else {
                                    let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                                    let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                                    y_in[s] = v1_s.mul_mod(w, p_secp);
                                }
                            }
                            let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
                            let mut sx = xof_seeded(format!("w8a-ef-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(v_src, r_full, &mut sim.qubits);
                            pack_u256(&y_in, y_full, &mut sim.qubits);
                            pack_u256(r_src, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(17);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                                sim.qubits[125 + j] = m;
                                hmr.push([12, 125 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                            let gr = unpack_u256(&r_all, &sim.qubits);
                            let gv = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 { if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] { vb += 1; hm &= !(1u64 << s); } }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            let st = run_exact_final_pipeline_stream(|out| {
                set_m6b_tls_overrides(125, 17);
                if is_fp17 { emit_fp17_620_ex(out, false, y_cl, v_cl, 12, b_in, top_w, 0, 0, 0, 0); }
                else       { emit_e1_scan_d_620_ex(out, false, y_cl, v_cl, 12, b_in, top_w, 0, 0, 0, 0); }
                set_m6b_tls_overrides(0, 0);
            });
            eprintln!("  [W8A-{:<6}] {:<24} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 max_q={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M)",
                ref_tag, tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q, st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6);
        }
        DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
        DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    }

    eprintln!("[DONE] test_wave8a_v2_6_fast_sgn_e1_618_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave9_q620_supermerge_lowlam_cert() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides,
        DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_KCENTER, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_KCENTER,
        DEV_F18_RNSY_W2, DEV_F18_SPV25_FAST,
    };
    use super::cuts_walkscans_e19::{
        emit_b_620_630blk, emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE,
        DEV_SCANBP_KCENTER, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_MODE, DEV_SCANI_ASYM_MODE,
        DEV_SCANI_PREADD_K0, DEV_WS_MCX_MBU_CAP,
    };
    use super::scan_compress_lab::{DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W1_ENTRY_HMR_E18_620, W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_F18_RNSY_W2.store(0, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_F18_KCENTER.store(1, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_E5_KCENTER.store(1, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_PREADD_K0.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANBP_KCENTER.store(0, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);
    DEV_WS_MCX_MBU_CAP.store(0, Ordering::Relaxed);

    let curve = secp_curve();
    let p_secp = curve.modulus;
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr = 8usize;

    let batches8k = gen_real_batches(128, b"w9-q620-supermerge-lowlam-8192-v1");
    let batches4k = &batches8k[..64];

    // =========================================================================
    // PART 1: ScanB_620 ALL-t30 / ALL-t31 (y32/v46/a45 & y33/v46/a44) (8,192 PAIRED!)
    // =========================================================================
    eprintln!("\n================ WAVE 9 PART 1: ScanB_620 ALL-t30 / ALL-t31 (8,192 PAIRED!) ================");
    {
        let q0_131: Vec<u16> = (0..131).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let b_out: Vec<u16> = (238..256).collect();
        let mut dy_s_batches = Vec::with_capacity(128);
        for bt in &batches8k {
            let mut dy_s = [alloy_primitives::U256::ZERO; 64];
            for s in 0..64 { dy_s[s] = mod_sub(bt.y1[s], bt.b[s], p_secp); }
            dy_s_batches.push(dy_s);
        }
        for &(tag, mode) in &[
            ("ScanB_M15_896_ALLt30_v48a44", 15u8),
            ("ScanB_M16_742_ALLt30_v48a44", 16u8),
            ("ScanB_M17_620_HYBt30_v47a45", 17u8),
        ] {
            DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_b_620_630blk(&mut |r| rows.push(r));
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
            let rows_ref = &rows[..];
            let b_ref = &batches8k[..];
            let dy_ref = &dy_s_batches[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q494_619, b_out) =
                        (&q0_256, &q256_512, &q0_131, &q494_619, &b_out);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut fn_c, mut fp_c, mut ab, mut pb, mut cb) = (0, 0, 0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w9-sb-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                            pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                            pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi {
                                    vb += 1; hm &= !(1u64 << s);
                                    if got_hi[s].is_zero() { fn_c += 1; } else { fp_c += 1; }
                                }
                            }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, fn_c, fp_c, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; tot.4 += r.4; tot.5 += r.5; }
                tot
            });
            drop(rows);
            assert_eq!((tot.3, tot.4, tot.5), (0, 0, 0), "{tag}: anc/ph/cl dirt!");
            let st = run_exact_final_pipeline_stream(|out| emit_b_620_630blk(out));
            eprintln!(
                "  [W9-SB] {:<30} | 8192: val={:>2} (FN={:>2} FP={:>2} est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M hmr={:5.2}M)",
                tag, tot.0, tot.1, tot.2, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr as f64 / 1e6,
            );
        }
        DEV_SCANB_W3_MODE.store(6, Ordering::Relaxed);
    }

    // =========================================================================
    // PART 2: F18_620 & E5_620 Low-LAM (m32, b43->By40/Bv42, t34) + mcx_mbu + MIXED_B768 + BRK_MBU!
    // =========================================================================
    eprintln!("\n================ WAVE 9 PART 2: F18_620 & E5_620 t34 + mcx_mbu (8,192 PAIRED + MIXED_B768!) ================");
    // 2a. F18_620: y40/v57/m32/b43/t34 (sp_v=25, V2=6!) + mcx_mbu_cap=18, slices=32768
    {
        DEV_SCAN_ASYM_V2.store(6, Ordering::Relaxed);
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_f18(20);
        let mut rows = Vec::new();
        set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(5);
        emit_f18_620_ex(&mut |r| rows.push(r), 40, 57, 13, 32, 43, 34, 18, 32768, 0, 0);
        set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "F18_F3_MBU max_q={max_q}");
        // MIXED_B768 (0xaaaa) check on batch 0 (verifies disabled-shot 0-leak under mcx_mbu Hmr+cCZ!)
        {
            let bt = &batches8k[0];
            let en_mask: u64 = 0xaaaa_aaaa_aaaa_aaaa;
            let dis_mask: u64 = !en_mask;
            let mut sx = xof_seeded(b"w9-f18-mbu-b768");
            let mut sim = Simulator::new(620, 65536, &mut sx);
            pack_u256(&bt.a, &q0_256, &mut sim.bits);
            pack_u256(&bt.b, &q256_512, &mut sim.bits);
            pack_u256(&bt.r1, &r_full, &mut sim.qubits);
            pack_u256(&bt.lam, &y_full, &mut sim.qubits);
            pack_u256(&bt.v1, &p_lo, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
            sim.qubits[619] = sm;
            sim.bits[768] = en_mask;
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &[[15, 768, NONE, NONE]]);
            let mut hmr = Vec::with_capacity(20);
            for (j, &b_id) in eb.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                sim.qubits[131 + j] = m & en_mask;
                hmr.push([12, 131 + j as u16, b_id, NONE]);
            }
            sim_rows(&mut sim, &mut st, &hmr);
            let snap_q = sim.qubits.clone();
            let snap_ph = sim.phase;
            sim_rows(&mut sim, &mut st, &rows);
            sim_rows(&mut sim, &mut st, &[[16, NONE, NONE, NONE]]);
            let mut dis_q = 0u64;
            for q in 0..620 { dis_q |= (sim.qubits[q] ^ snap_q[q]) & dis_mask; }
            assert_eq!(dis_q | ((sim.phase ^ snap_ph) & dis_mask), 0, "F18_F3_MBU MIXED_B768 disabled leak!");
            assert_eq!(sim.phase & en_mask, 0, "F18_F3_MBU MIXED_B768 enabled phase leak!");
            assert_eq!(sim.bits[62551], 0, "F18_F3_MBU SCAN_MBU_BIT 62551 not cleared!");
            eprintln!("  [W9-B768] F18_F3_MBU MIXED_B768 PASS (disabled 0-leak, enabled ph=0, bit62551=0)");
        }
        // Non-vacuous MBU break control: drop 1 cCZ ([9, _, _, 62551]) -> must fail phase != 0!
        {
            let pos = rows.iter().position(|r| r[0] == 9 && r[3] == 62551).expect("find mcx_mbu cCZ");
            let saved = rows.remove(pos);
            let bt = &batches8k[0];
            let mut sx = xof_seeded(b"w9-f18-brk-mbu");
            let mut sim = Simulator::new(620, 65536, &mut sx);
            pack_u256(&bt.a, &q0_256, &mut sim.bits);
            pack_u256(&bt.b, &q256_512, &mut sim.bits);
            pack_u256(&bt.r1, &r_full, &mut sim.qubits);
            pack_u256(&bt.lam, &y_full, &mut sim.qubits);
            pack_u256(&bt.v1, &p_lo, &mut sim.qubits);
            let mut sm = 0u64;
            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
            sim.qubits[619] = sm;
            let mut hmr = Vec::with_capacity(20);
            for (j, &b_id) in eb.iter().enumerate() {
                let mut m = 0u64;
                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                sim.qubits[131 + j] = m;
                hmr.push([12, 131 + j as u16, b_id, NONE]);
            }
            let mut st = SimExecState::new();
            sim_rows(&mut sim, &mut st, &hmr);
            sim_rows(&mut sim, &mut st, &rows);
            let ph_cnt = sim.phase.count_ones();
            assert!(ph_cnt > 0, "BRK-MBU-F18 NOT CAUGHT!");
            eprintln!("  [BRK-MBU] F18_F3_MBU drop 1 cCZ(62551) CAUGHT: ph_err={ph_cnt}/64!");
            rows.insert(pos, saved);
        }
        // Full 8,192-shot paired simulation!
        let rows_ref = &rows[..];
        let b_ref = &batches8k[..];
        let chunk_sz = (128 + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                if lo >= hi { continue; }
                let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("w9-f18-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r1, r_full, &mut sim.qubits);
                        pack_u256(&bt.lam, y_full, &mut sim.qubits);
                        pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr = Vec::with_capacity(20);
                        for (j, &b_id) in eb.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                            sim.qubits[131 + j] = m;
                            hmr.push([12, 131 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                        let gv = unpack_u256(&v_all, &sim.qubits);
                        let gr = unpack_u256(r_full, &sim.qubits);
                        let gy = unpack_u256(y_full, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gy[s] != bt.lam[s] { vb += 1; hm &= !(1u64 << s); }
                        }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        drop(rows);
        assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "F18_F3_MBU anc/ph/cl dirt!");
        let st = run_exact_final_pipeline_stream(|out| {
            set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(5);
            emit_f18_620_ex(out, 40, 57, 13, 32, 43, 34, 18, 32768, 0, 0);
            set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
        });
        DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
        eprintln!(
            "  [W9-F18] F18_y40v57_m32_b43t34_MBU18 | 8192: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M hmr={:5.2}M) | dFIN={:+6.2}M dCCX={:+6.2}M",
            tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q,
            st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr as f64 / 1e6,
            (st.final_ops as f64 / 1e6) - 570.40, (st.final_ccx as f64 / 1e6) - 234.65,
        );
    }

    // 2b. E5_620: y41/v61/m32/b43/t34 + mcx_mbu_cap=16, slices=32768
    {
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        let mut rows = Vec::new();
        set_m6b_tls_overrides(131, 20);
        emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), 41, 61, 32, 43, 34, 16, 32768, 0, 0);
        set_m6b_tls_overrides(0, 0);
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619, "E5_E3_MBU max_q={max_q}");
        let rows_ref = &rows[..];
        let b_ref = &batches8k[..];
        let chunk_sz = (128 + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                if lo >= hi { continue; }
                let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("w9-e5-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r3, r_full, &mut sim.qubits);
                        pack_u256(&bt.y10, y_full, &mut sim.qubits);
                        pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr = Vec::with_capacity(20);
                        for (j, &b_id) in eb.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                            sim.qubits[131 + j] = m;
                            hmr.push([12, 131 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr);
                        sim_rows(&mut sim, &mut st, rows_ref);
                        let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                        let gv = unpack_u256(&v_all, &sim.qubits);
                        let gr = unpack_u256(r_full, &sim.qubits);
                        let gy = unpack_u256(y_full, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] { vb += 1; hm &= !(1u64 << s); }
                        }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        drop(rows);
        assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "E5_E3_MBU anc/ph/cl dirt!");
        let st = run_exact_final_pipeline_stream(|out| {
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(out, 41, 61, 32, 43, 34, 16, 32768, 0, 0);
            set_m6b_tls_overrides(0, 0);
        });
        eprintln!(
            "  [W9-E5]  E5_y41v61_m32_b43t34_MBU16  | 8192: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M hmr={:5.2}M) | dFIN={:+6.2}M dCCX={:+6.2}M",
            tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q,
            st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr as f64 / 1e6,
            (st.final_ops as f64 / 1e6) - 590.04, (st.final_ccx as f64 / 1e6) - 235.29,
        );
    }

    // =========================================================================
    // PART 3: ScanI, ScanBp, E1, Fp17 Low-LAM + mcx_mbu (4,096 PAIRED EACH!)
    // =========================================================================
    eprintln!("\n================ WAVE 9 PART 3: ScanI, ScanBp, E1, Fp17 Low-LAM + mcx_mbu (4,096 PAIRED) ================");
    // 3a. ScanI_620: y41/v57/m32(bm=5)/b43/t34 + WS_MBU=19
    {
        let q256_494: Vec<u16> = (256..494).collect();
        DEV_WS_MCX_MBU_CAP.store(19, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_i_620(&mut |r| rows.push(r), 41, 57, 43, 34, 5);
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619);
        let rows_ref = &rows[..]; let b_ref = &batches4k[..];
        let chunk_sz = (64 + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                if lo >= hi { continue; }
                let (q0_256, q256_512, q256_494) = (&q0_256, &q256_512, &q256_494);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("w9-si-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        let mut u1 = [alloy_primitives::U256::ZERO; 64];
                        for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                        pack_u256(&u1, q0_256, &mut sim.qubits);
                        pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                        let mut hmr = Vec::with_capacity(18);
                        for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[494 + j] = m;
                            hmr.push([12, 494 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                        let gl = unpack_u256(q256_512, &sim.qubits);
                        let gu = unpack_u256(q0_256, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 { if gl[s] != bt.lam[s] || gu[s] != u1[s] { vb += 1; hm &= !(1u64 << s); } }
                        for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        drop(rows);
        assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "ScanI_SI3_MBU dirt!");
        let st = run_exact_final_pipeline_stream(|out| emit_i_620(out, 41, 57, 43, 34, 5));
        eprintln!(
            "  [W9-SI]  ScanI_y41v57_m32_b43t34_MBU19| 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={:4.2}M) | dFIN={:+5.2}M dCCX={:+5.2}M",
            tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
            st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr as f64 / 1e6,
            (st.final_ops as f64 / 1e6) - 149.44, (st.final_ccx as f64 / 1e6) - 59.27,
        );
        DEV_WS_MCX_MBU_CAP.store(0, Ordering::Relaxed);
    }

    // 3b. ScanBp_620: y40/v56/m32(bm=5)/b43/t34 (sp_v=24, V2=6!) + WS_MBU=17
    {
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        DEV_SCAN_ASYM_V2.store(6, Ordering::Relaxed);
        DEV_WS_MCX_MBU_CAP.store(17, Ordering::Relaxed);
        let mut rows = Vec::new();
        emit_bp_620(&mut |r| rows.push(r), 40, 56, 43, 34, 5, 2);
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619);
        let rows_ref = &rows[..]; let b_ref = &batches4k[..];
        let chunk_sz = (64 + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                if lo >= hi { continue; }
                let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                    (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("w9-bp-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                        pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                        pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr = Vec::with_capacity(18);
                        for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[238 + j] = m;
                            hmr.push([12, 238 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                        let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                        let glam = unpack_u256(&lam_all, &sim.qubits);
                        let gr = unpack_u256(q0_131, &sim.qubits);
                        let gv = unpack_u256(q494_619, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 { if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] { vb += 1; hm &= !(1u64 << s); } }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        drop(rows);
        assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "ScanBp_BP3_MBU dirt!");
        let st = run_exact_final_pipeline_stream(|out| emit_bp_620(out, 40, 56, 43, 34, 5, 2));
        eprintln!(
            "  [W9-BP]  ScanBp_y40v56_m32_b43t34_MBU17| 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={:4.2}M) | dFIN={:+5.2}M dCCX={:+5.2}M",
            tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
            st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr as f64 / 1e6,
            (st.final_ops as f64 / 1e6) - 164.33, (st.final_ccx as f64 / 1e6) - 61.66,
        );
        DEV_WS_MCX_MBU_CAP.store(0, Ordering::Relaxed);
        DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    }

    // 3c. E1_620 & Fp17_620: y40/v55/m32(asym=5)/b42/t33 + mcx_mbu_cap=19, slices=4096
    {
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        DEV_E1_FP17_ASYM_MODE.store(5, Ordering::Relaxed);
        for &(tag, is_fp17, base_f, base_c) in &[
            ("E1_y40v55_m32_b42t33_MBU19",   false, 107.61f64, 31.66f64),
            ("Fp17_y40v55_m32_b42t33_MBU19", true,  104.24f64, 31.51f64),
        ] {
            let eb = m6_erase_bits_e1(is_fp17, 17);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(125, 17);
            if is_fp17 { emit_fp17_620_ex(&mut |r| rows.push(r), false, 40, 55, 12, 42, 33, 19, 4096, 0, 0); }
            else       { emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, 40, 55, 12, 42, 33, 19, 4096, 0, 0); }
            set_m6b_tls_overrides(0, 0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..]; let b_ref = &batches4k[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                        (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let mut y_in = [alloy_primitives::U256::ZERO; 64];
                            for s in 0..64 {
                                if is_fp17 {
                                    let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                    let sum = p3.1.overflowing_add(bt.b[s]);
                                    y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                                } else {
                                    let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                                    let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                                    y_in[s] = v1_s.mul_mod(w, p_secp);
                                }
                            }
                            let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
                            let mut sx = xof_seeded(format!("w9-ef-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(v_src, r_full, &mut sim.qubits);
                            pack_u256(&y_in, y_full, &mut sim.qubits);
                            pack_u256(r_src, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(17);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                                sim.qubits[125 + j] = m;
                                hmr.push([12, 125 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                            let gr = unpack_u256(&r_all, &sim.qubits);
                            let gv = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 { if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] { vb += 1; hm &= !(1u64 << s); } }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            let st = run_exact_final_pipeline_stream(|out| {
                set_m6b_tls_overrides(125, 17);
                if is_fp17 { emit_fp17_620_ex(out, false, 40, 55, 12, 42, 33, 19, 4096, 0, 0); }
                else       { emit_e1_scan_d_620_ex(out, false, 40, 55, 12, 42, 33, 19, 4096, 0, 0); }
                set_m6b_tls_overrides(0, 0);
            });
            eprintln!(
                "  [W9-EF]  {:<28} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={:4.2}M) | dFIN={:+5.2}M dCCX={:+5.2}M",
                tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
                st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr as f64 / 1e6,
                (st.final_ops as f64 / 1e6) - base_f, (st.final_ccx as f64 / 1e6) - base_c,
            );
        }
        DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    }

    eprintln!("[DONE] test_wave9_q620_supermerge_lowlam_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave9_q620_purenct_lowlam_cert() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_KCENTER, DEV_E5_RNSY_FAST,
    };
    use super::bigscan_f18_626::{
        emit_f18_620_ex, m6_erase_bits_f18, set_m6_f18_ctr_tls, DEV_F18_ASYM_MODE, DEV_F18_KCENTER,
        DEV_F18_RNSY_W2, DEV_F18_SPV25_FAST,
    };
    use super::cuts_walkscans_e19::{
        emit_b_620_630blk, emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANB_FOLD125_MODE, DEV_SCANB_W3_BREAK,
        DEV_SCANB_W3_MODE, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_KCENTER, DEV_SCANI_ASYM_MODE, DEV_SCANI_PREADD_K0,
        DEV_WS_MCX_MBU_CAP,
    };
    use super::scan_compress_lab::{DEV_SCAN_ASYM_BREAK, DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W1_ENTRY_HMR_E18_620, W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_SCANB_FOLD125_MODE.store(1, Ordering::Relaxed);
    DEV_SCANB_W3_BREAK.store(0, Ordering::Relaxed);
    DEV_F18_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_F18_KCENTER.store(1, Ordering::Relaxed);
    DEV_F18_SPV25_FAST.store(1, Ordering::Relaxed);
    DEV_F18_RNSY_W2.store(0, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_KCENTER.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANBP_KCENTER.store(0, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_PREADD_K0.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2.store(6, Ordering::Relaxed);
    DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
    DEV_WS_MCX_MBU_CAP.store(0, Ordering::Relaxed);

    let curve = secp_curve();
    let p_secp = curve.modulus;
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr = 8usize;

    let batches8k = gen_real_batches(128, b"w9-q620-purenct-lowlam-8192-v3");
    let batches4k = &batches8k[..64];

    // =========================================================================
    // PART 1: ScanB_620 PURE-NCT (Hmr=4) y32/v48/a43 ALL-t30 & HYB-t31/t30 (8,192 PAIRED!)
    // =========================================================================
    eprintln!("\n================ WAVE 9 v3 PART 1: ScanB_620 y32/v48/a43 PURE-NCT (8,192 PAIRED!) ================");
    {
        let q0_131: Vec<u16> = (0..131).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let b_out: Vec<u16> = (238..256).collect();
        let mut dy_s_batches = Vec::with_capacity(128);
        for bt in &batches8k {
            let mut dy_s = [alloy_primitives::U256::ZERO; 64];
            for s in 0..64 { dy_s[s] = mod_sub(bt.y1[s], bt.b[s], p_secp); }
            dy_s_batches.push(dy_s);
        }
        for &(tag, mode) in &[
            ("SB_M18_1366_ALLt30_y32v48a43", 18u8),
            ("SB_M19_1180_ALLt30_y32v48a43", 19u8),
            ("SB_M20_1572_HYBt31_y32v48a43", 20u8),
        ] {
            DEV_SCANB_W3_MODE.store(mode, Ordering::Relaxed);
            let mut rows = Vec::new();
            emit_b_620_630blk(&mut |r| rows.push(r));
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag}: max_q={max_q} > 619!");
            let rows_ref = &rows[..];
            let b_ref = &batches8k[..];
            let dy_ref = &dy_s_batches[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q494_619, b_out) =
                        (&q0_256, &q256_512, &q0_131, &q494_619, &b_out);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi in lo..hi {
                            let bt = &b_ref[bi];
                            let dy_s = &dy_ref[bi];
                            let mut sx = xof_seeded(format!("w9v3-sb-{tag}-{bi}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, q0_131, &mut sim.qubits);
                            pack_u256(dy_s, &q256_512[..238], &mut sim.qubits);
                            pack_u256(&bt.v1, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W1_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if dy_s[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr);
                            sim_rows(&mut sim, &mut st, rows_ref);
                            let got_hi = unpack_u256(b_out, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                let exp_hi = (dy_s[s] >> 238usize) & ((alloy_primitives::U256::from(1) << 18) - alloy_primitives::U256::from(1));
                                if got_hi[s] != exp_hi { vb += 1; hm &= !(1u64 << s); }
                            }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 {
                                if (14400..17060).contains(&b_id) { continue; }
                                if (sim.bits[b_id] & hm) != 0 { cb += 1; }
                            }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag}: anc/ph/cl dirt!");
            if tot.0 <= 25 {
                let st = run_exact_final_pipeline_stream(|out| emit_b_620_630blk(out));
                eprintln!(
                    "  [W9v3-SB] {:<30} | 8192: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M hmr={}) | dFIN={:+6.2}M dCCX={:+6.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
                    (st.final_ops as f64 / 1e6) - 214.71, (st.final_ccx as f64 / 1e6) - 76.50,
                );
            } else {
                eprintln!("  [W9v3-SB] {:<30} | 8192: val={:>3} (est9k={:6.2}) anc=0 ph=0 cl=0 mq={} [SKIP FINAL]",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q);
            }
        }
        DEV_SCANB_W3_MODE.store(6, Ordering::Relaxed);
    }

    // =========================================================================
    // PART 2: F18_620 (f18_ctr=4, Hmr=0) & E5_620 (Hmr=0) PURE-NCT (8,192 PAIRED!)
    // =========================================================================
    eprintln!("\n================ WAVE 9 v3 PART 2: F18_620 (ctr=4) & E5_620 PURE-NCT (Hmr=0, 8,192 PAIRED!) ================");
    {
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_f18(20);
        for &(tag, yc, vc, bi, tw) in &[
            ("F18_y40v58_m32_b43t33_NCT", 40usize, 58usize, 43usize, 33usize),
            ("F18_y40v58_m32_b44t34_NCT", 40usize, 58usize, 44usize, 34usize),
            ("F18_y39v59_m32_b44t34_NCT", 39usize, 59usize, 44usize, 34usize),
        ] {
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
            emit_f18_620_ex(&mut |r| rows.push(r), yc, vc, 13, 32, bi, tw, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag} mq={max_q}");
            let rows_ref = &rows[..]; let b_ref = &batches8k[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi_i in lo..hi {
                            let bt = &b_ref[bi_i];
                            let mut sx = xof_seeded(format!("w9v3-f18-{tag}-{bi_i}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r1, r_full, &mut sim.qubits);
                            pack_u256(&bt.lam, y_full, &mut sim.qubits);
                            pack_u256(&bt.v1, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig1[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v1[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v1[s] || gr[s] != bt.r1[s] || gy[s] != bt.lam[s] { vb += 1; hm &= !(1u64 << s); }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            if tot.0 <= 15 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20); set_m6_f18_ctr_tls(4);
                    emit_f18_620_ex(out, yc, vc, 13, 32, bi, tw, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0); set_m6_f18_ctr_tls(0);
                });
                eprintln!(
                    "  [W9v3-F18] {:<28} | 8192: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M hmr={}) | dFIN={:+6.2}M dCCX={:+6.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
                    (st.final_ops as f64 / 1e6) - 570.40, (st.final_ccx as f64 / 1e6) - 234.65,
                );
            } else {
                eprintln!("  [W9v3-F18] {:<28} | 8192: val={:>3} (est9k={:6.2}) anc=0 ph=0 cl=0 mq={} [SKIP FINAL]",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q);
            }
        }
    }

    // 2b. E5_620 PURE-NCT (Hmr=0)
    {
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        for &(tag, yc, vc, bi, tw) in &[
            ("E5_y40v61_m32_b43t33_NCT",  40usize, 61usize, 43usize, 33usize),
            ("E5_y41v61_m32_b44t34_NCT",  41usize, 61usize, 44usize, 34usize),
            ("E5_y40v62_m32_b44t34_NCT",  40usize, 62usize, 44usize, 34usize),
        ] {
            let mut rows = Vec::new();
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), yc, vc, 32, bi, tw, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619, "{tag} mq={max_q}");
            let rows_ref = &rows[..]; let b_ref = &batches8k[..];
            let chunk_sz = (128 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi_i in lo..hi {
                            let bt = &b_ref[bi_i];
                            let mut sx = xof_seeded(format!("w9v3-e5-{tag}-{bi_i}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, r_full, &mut sim.qubits);
                            pack_u256(&bt.y10, y_full, &mut sim.qubits);
                            pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(20);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                                sim.qubits[131 + j] = m;
                                hmr.push([12, 131 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                            let gv = unpack_u256(&v_all, &sim.qubits);
                            let gr = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 {
                                if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] { vb += 1; hm &= !(1u64 << s); }
                            }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            if tot.0 <= 15 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(131, 20);
                    emit_e5_scan_dp_620_cfg(out, yc, vc, 32, bi, tw, 0, 0, 0, 0);
                    set_m6b_tls_overrides(0, 0);
                });
                eprintln!(
                    "  [W9v3-E5]  {:<28} | 8192: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M hmr={}) | dFIN={:+6.2}M dCCX={:+6.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
                    (st.final_ops as f64 / 1e6) - 590.04, (st.final_ccx as f64 / 1e6) - 235.29,
                );
            } else {
                eprintln!("  [W9v3-E5]  {:<28} | 8192: val={:>3} (est9k={:6.2}) anc=0 ph=0 cl=0 mq={} [SKIP FINAL]",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q);
            }
        }
    }

    // =========================================================================
    // PART 3: ScanI, ScanBp, E1, Fp17 PURE-NCT (Hmr=0, 4,096 PAIRED!)
    // =========================================================================
    eprintln!("\n================ WAVE 9 v3 PART 3: ScanI, ScanBp, E1, Fp17 PURE-NCT (Hmr=0, 4,096 PAIRED!) ================");
    // 3a. ScanI_620 pure-NCT (y41/v57/m32/b43/t34 — ALREADY 0/4096 in 1221!)
    {
        let q256_494: Vec<u16> = (256..494).collect();
        let mut rows = Vec::new();
        emit_i_620(&mut |r| rows.push(r), 41, 57, 43, 34, 5);
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619);
        let rows_ref = &rows[..]; let b_ref = &batches4k[..];
        let chunk_sz = (64 + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                if lo >= hi { continue; }
                let (q0_256, q256_512, q256_494) = (&q0_256, &q256_512, &q256_494);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("w9v3-si-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        let mut u1 = [alloy_primitives::U256::ZERO; 64];
                        for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                        pack_u256(&u1, q0_256, &mut sim.qubits);
                        pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                        let mut hmr = Vec::with_capacity(18);
                        for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[494 + j] = m;
                            hmr.push([12, 494 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                        let gl = unpack_u256(q256_512, &sim.qubits);
                        let gu = unpack_u256(q0_256, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 { if gl[s] != bt.lam[s] || gu[s] != u1[s] { vb += 1; hm &= !(1u64 << s); } }
                        for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        drop(rows);
        assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "ScanI_NCT dirt!");
        let st = run_exact_final_pipeline_stream(|out| emit_i_620(out, 41, 57, 43, 34, 5));
        eprintln!(
            "  [W9v3-SI]  ScanI_y41v57_m32_b43t34_NCT | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={}) | dFIN={:+5.2}M dCCX={:+5.2}M",
            tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
            st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
            (st.final_ops as f64 / 1e6) - 149.44, (st.final_ccx as f64 / 1e6) - 59.27,
        );
    }

    // 3b. ScanBp_620 PURE-NCT (y39/v57/m32/b43/t33 + y38/v58/m32/b44/t34)
    {
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        for &(tag, yc, vc, bi, tw) in &[
            ("ScanBp_y39v57_m32_b43t33_NCT", 39usize, 57usize, 43usize, 33usize),
            ("ScanBp_y38v58_m32_b44t34_NCT", 38usize, 58usize, 44usize, 34usize),
        ] {
            let mut rows = Vec::new();
            emit_bp_620(&mut |r| rows.push(r), yc, vc, bi, tw, 5, 2);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..]; let b_ref = &batches4k[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                        (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi_i in lo..hi {
                            let bt = &b_ref[bi_i];
                            let mut sx = xof_seeded(format!("w9v3-bp-{tag}-{bi_i}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                            pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                            pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                            let glam = unpack_u256(&lam_all, &sim.qubits);
                            let gr = unpack_u256(q0_131, &sim.qubits);
                            let gv = unpack_u256(q494_619, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 { if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] { vb += 1; hm &= !(1u64 << s); } }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            if tot.0 <= 15 {
                let st = run_exact_final_pipeline_stream(|out| emit_bp_620(out, yc, vc, bi, tw, 5, 2));
                eprintln!(
                    "  [W9v3-BP]  {:<28} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={}) | dFIN={:+5.2}M dCCX={:+5.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
                    (st.final_ops as f64 / 1e6) - 164.33, (st.final_ccx as f64 / 1e6) - 61.66,
                );
            } else {
                eprintln!("  [W9v3-BP]  {:<28} | 4096: val={:>3} (est9k={:6.2}) anc=0 ph=0 cl=0 mq={} [SKIP FINAL]",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q);
            }
        }
    }

    // 3c. E1_620 & Fp17_620 PURE-NCT (m64 b41t33 + m32 b43t34, y_cl=39!)
    {
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        for &(tag, is_fp17, asym_m, yc, vc, bi, tw, base_f, base_c) in &[
            ("E1_y39v54_m64_b41t33_NCT",   false, 2u8, 39usize, 54usize, 41usize, 33usize, 107.61f64, 31.66f64),
            ("Fp17_y39v54_m64_b41t33_NCT", true,  2u8, 39usize, 54usize, 41usize, 33usize, 104.24f64, 31.51f64),
            ("E1_y39v55_m32_b43t34_NCT",   false, 5u8, 39usize, 55usize, 43usize, 34usize, 107.61f64, 31.66f64),
            ("Fp17_y39v55_m32_b43t34_NCT", true,  5u8, 39usize, 55usize, 43usize, 34usize, 104.24f64, 31.51f64),
        ] {
            DEV_E1_FP17_ASYM_MODE.store(asym_m, Ordering::Relaxed);
            let eb = m6_erase_bits_e1(is_fp17, 17);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(125, 17);
            if is_fp17 { emit_fp17_620_ex(&mut |r| rows.push(r), false, yc, vc, 12, bi, tw, 0, 0, 0, 0); }
            else       { emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, yc, vc, 12, bi, tw, 0, 0, 0, 0); }
            set_m6b_tls_overrides(0, 0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..]; let b_ref = &batches4k[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                        (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi_i in lo..hi {
                            let bt = &b_ref[bi_i];
                            let mut y_in = [alloy_primitives::U256::ZERO; 64];
                            for s in 0..64 {
                                if is_fp17 {
                                    let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                    let sum = p3.1.overflowing_add(bt.b[s]);
                                    y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                                } else {
                                    let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                                    let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                                    y_in[s] = v1_s.mul_mod(w, p_secp);
                                }
                            }
                            let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
                            let mut sx = xof_seeded(format!("w9v3-ef-{tag}-{bi_i}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(v_src, r_full, &mut sim.qubits);
                            pack_u256(&y_in, y_full, &mut sim.qubits);
                            pack_u256(r_src, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(17);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                                sim.qubits[125 + j] = m;
                                hmr.push([12, 125 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                            let gr = unpack_u256(&r_all, &sim.qubits);
                            let gv = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 { if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] { vb += 1; hm &= !(1u64 << s); } }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            if tot.0 <= 15 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(125, 17);
                    if is_fp17 { emit_fp17_620_ex(out, false, yc, vc, 12, bi, tw, 0, 0, 0, 0); }
                    else       { emit_e1_scan_d_620_ex(out, false, yc, vc, 12, bi, tw, 0, 0, 0, 0); }
                    set_m6b_tls_overrides(0, 0);
                });
                eprintln!(
                    "  [W9v3-EF]  {:<28} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={}) | dFIN={:+5.2}M dCCX={:+5.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
                    (st.final_ops as f64 / 1e6) - base_f, (st.final_ccx as f64 / 1e6) - base_c,
                );
            } else {
                eprintln!("  [W9v3-EF]  {:<28} | 4096: val={:>3} (est9k={:6.2}) anc=0 ph=0 cl=0 mq={} [SKIP FINAL]",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q);
            }
        }
        DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    }

    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    eprintln!("[DONE] test_wave9_q620_purenct_lowlam_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}

#[test]
fn test_wave9_q620_purenct_p3_cert() {
    use super::bigscan_e1_fp17_626::{
        emit_e1_scan_d_620_ex, emit_fp17_620_ex, m6_erase_bits_e1, set_m6b_tls_overrides, DEV_E1_FP17_ASYM_MODE,
    };
    use super::bigscan_e5_626::{
        emit_e5_scan_dp_620_cfg, m6_erase_bits_e5, DEV_E5_ASYM_MODE, DEV_E5_KCENTER, DEV_E5_RNSY_FAST,
    };
    use super::cuts_walkscans_e19::{
        emit_bp_620, emit_i_620, DEV_OPTB_W2_INJ, DEV_SCANBP_ASYM_MODE, DEV_SCANBP_KCENTER,
        DEV_SCANI_ASYM_MODE, DEV_SCANI_PREADD_K0, DEV_WS_MCX_MBU_CAP,
    };
    use super::scan_compress_lab::{DEV_SCAN_ASYM_BREAK, DEV_SCAN_ASYM_V2, DEV_SCAN_ASYM_V2_BREAK};
    use super::walkpair_k5::{W2_ENTRY_HMR_E18_620, W3_ENTRY_HMR_E18_620};
    use super::walkscan_rns::DEV_RNS_Q618_CLIFFS;
    use super::walkscan_vm::{DEV_PRIME_INJECT_W3, DEV_SCAN_PUBLIC_SPILL};
    use super::NONE;
    use crate::sim::{SimExecState, Simulator};
    use opta_helpers::*;

    let t0 = Instant::now();
    DEV_SCAN_PUBLIC_SPILL.store(0, Ordering::Relaxed);
    DEV_OPTB_W2_INJ.store(1, Ordering::Relaxed);
    DEV_PRIME_INJECT_W3.store(1, Ordering::Relaxed);
    DEV_RNS_Q618_CLIFFS.store(1, Ordering::Relaxed);
    DEV_E5_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_E5_KCENTER.store(1, Ordering::Relaxed);
    DEV_E5_RNSY_FAST.store(1, Ordering::Relaxed);
    DEV_SCANBP_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANBP_KCENTER.store(0, Ordering::Relaxed);
    DEV_SCANI_ASYM_MODE.store(1, Ordering::Relaxed);
    DEV_SCANI_PREADD_K0.store(1, Ordering::Relaxed);
    DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2.store(6, Ordering::Relaxed);
    DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
    DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);
    DEV_WS_MCX_MBU_CAP.store(0, Ordering::Relaxed);

    let curve = secp_curve();
    let p_secp = curve.modulus;
    let q0_256: Vec<u16> = (0..256).collect();
    let q256_512: Vec<u16> = (256..512).collect();
    let n_thr = 8usize;
    let batches8k = gen_real_batches(128, b"w9-q620-purenct-lowlam-8192-v3");
    let batches4k = &batches8k[..64];

    // 1. E5_y40v62_m32_b44t34_NCT (8,192 paired, Hmr=0!)
    eprintln!("\n================ WAVE 9 P3: E5_v62 + ScanI + ScanBp + E1 + Fp17 PURE-NCT (Hmr=0!) ================");
    {
        let r_full: Vec<u16> = (0..131).collect();
        let y_full: Vec<u16> = (258..514).collect();
        let p_lo: Vec<u16> = (514..619).collect();
        let eb = m6_erase_bits_e5(20);
        let mut rows = Vec::new();
        set_m6b_tls_overrides(131, 20);
        emit_e5_scan_dp_620_cfg(&mut |r| rows.push(r), 40, 62, 32, 44, 34, 0, 0, 0, 0);
        set_m6b_tls_overrides(0, 0);
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619);
        let rows_ref = &rows[..]; let b_ref = &batches8k[..];
        let chunk_sz = (128 + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(128);
                if lo >= hi { continue; }
                let (q0_256, q256_512, r_full, y_full, p_lo, eb) = (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi_i in lo..hi {
                        let bt = &b_ref[bi_i];
                        let mut sx = xof_seeded(format!("w9p3-e5v62-{bi_i}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        pack_u256(&bt.r3, r_full, &mut sim.qubits);
                        pack_u256(&bt.y10, y_full, &mut sim.qubits);
                        pack_u256(&bt.v3, p_lo, &mut sim.qubits);
                        let mut sm = 0u64;
                        for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                        sim.qubits[619] = sm;
                        let mut hmr = Vec::with_capacity(20);
                        for (j, &b_id) in eb.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.v3[s].bit(105 + j) { m |= 1u64 << s; } }
                            sim.qubits[131 + j] = m;
                            hmr.push([12, 131 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                        let mut v_all = p_lo.clone(); v_all.extend(131..151u16);
                        let gv = unpack_u256(&v_all, &sim.qubits);
                        let gr = unpack_u256(r_full, &sim.qubits);
                        let gy = unpack_u256(y_full, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 {
                            if gv[s] != bt.v3[s] || gr[s] != bt.r3[s] || gy[s] != bt.y10[s] { vb += 1; hm &= !(1u64 << s); }
                        }
                        if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                        for q in 151..258 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        drop(rows);
        assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "E5_y40v62_t34 dirt!");
        let st = run_exact_final_pipeline_stream(|out| {
            set_m6b_tls_overrides(131, 20);
            emit_e5_scan_dp_620_cfg(out, 40, 62, 32, 44, 34, 0, 0, 0, 0);
            set_m6b_tls_overrides(0, 0);
        });
        eprintln!(
            "  [W9p3-E5]  E5_y40v62_m32_b44t34_NCT    | 8192: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:6.2}M hmr={}) | dFIN={:+6.2}M dCCX={:+6.2}M",
            tot.0, tot.0 as f64 * 9024.0 / 8192.0, max_q,
            st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
            (st.final_ops as f64 / 1e6) - 590.04, (st.final_ccx as f64 / 1e6) - 235.29,
        );
    }

    // 2. ScanI_620 PURE-NCT (y41/v57/m32/b43/t34)
    {
        let q256_494: Vec<u16> = (256..494).collect();
        let mut rows = Vec::new();
        emit_i_620(&mut |r| rows.push(r), 41, 57, 43, 34, 5);
        let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
        assert!(max_q <= 619);
        let rows_ref = &rows[..]; let b_ref = &batches4k[..];
        let chunk_sz = (64 + n_thr - 1) / n_thr;
        let tot = std::thread::scope(|sc| {
            let mut hs = Vec::new();
            for t in 0..n_thr {
                let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                if lo >= hi { continue; }
                let (q0_256, q256_512, q256_494) = (&q0_256, &q256_512, &q256_494);
                hs.push(sc.spawn(move || {
                    let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                    for bi in lo..hi {
                        let bt = &b_ref[bi];
                        let mut sx = xof_seeded(format!("w9p3-si-{bi}").as_bytes());
                        let mut sim = Simulator::new(620, 65536, &mut sx);
                        pack_u256(&bt.a, q0_256, &mut sim.bits);
                        pack_u256(&bt.b, q256_512, &mut sim.bits);
                        let mut u1 = [alloy_primitives::U256::ZERO; 64];
                        for s in 0..64 { u1[s] = mod_sub(bt.x1[s], bt.a[s], p_secp); }
                        pack_u256(&u1, q0_256, &mut sim.qubits);
                        pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                        let mut hmr = Vec::with_capacity(18);
                        for (j, &(_, b_id)) in W2_ENTRY_HMR_E18_620.iter().enumerate() {
                            let mut m = 0u64;
                            for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                            sim.qubits[494 + j] = m;
                            hmr.push([12, 494 + j as u16, b_id, NONE]);
                        }
                        let mut st = SimExecState::new();
                        sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                        let gl = unpack_u256(q256_512, &sim.qubits);
                        let gu = unpack_u256(q0_256, &sim.qubits);
                        let mut hm = u64::MAX;
                        for s in 0..64 { if gl[s] != bt.lam[s] || gu[s] != u1[s] { vb += 1; hm &= !(1u64 << s); } }
                        for q in 512..620 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                        pb += (sim.phase & hm).count_ones() as usize;
                        for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                    }
                    (vb, ab, pb, cb)
                }));
            }
            let mut tot = (0, 0, 0, 0);
            for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
            tot
        });
        drop(rows);
        assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "ScanI_NCT dirt!");
        let st = run_exact_final_pipeline_stream(|out| emit_i_620(out, 41, 57, 43, 34, 5));
        eprintln!(
            "  [W9p3-SI]  ScanI_y41v57_m32_b43t34_NCT | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={}) | dFIN={:+5.2}M dCCX={:+5.2}M",
            tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
            st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
            (st.final_ops as f64 / 1e6) - 149.44, (st.final_ccx as f64 / 1e6) - 59.27,
        );
    }

    // 3. ScanBp_620 PURE-NCT (y39/v57/m32/b43/t33 + y38/v58/m32/b44/t34)
    {
        let q0_131: Vec<u16> = (0..131).collect();
        let q256_494: Vec<u16> = (256..494).collect();
        let q494_619: Vec<u16> = (494..619).collect();
        let out_lanes: Vec<u16> = (238..256).collect();
        for &(tag, yc, vc, bi, tw) in &[
            ("ScanBp_y39v57_m32_b43t33_NCT", 39usize, 57usize, 43usize, 33usize),
            ("ScanBp_y38v58_m32_b44t34_NCT", 38usize, 58usize, 44usize, 34usize),
        ] {
            let mut rows = Vec::new();
            emit_bp_620(&mut |r| rows.push(r), yc, vc, bi, tw, 5, 2);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..]; let b_ref = &batches4k[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, q0_131, q256_494, q494_619, out_lanes) =
                        (&q0_256, &q256_512, &q0_131, &q256_494, &q494_619, &out_lanes);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi_i in lo..hi {
                            let bt = &b_ref[bi_i];
                            let mut sx = xof_seeded(format!("w9p3-bp-{tag}-{bi_i}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(&bt.r3, q0_131, &mut sim.qubits);
                            pack_u256(&bt.lam, q256_494, &mut sim.qubits);
                            pack_u256(&bt.v3, q494_619, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if bt.sig3[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(18);
                            for (j, &(_, b_id)) in W3_ENTRY_HMR_E18_620.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if bt.lam[s].bit(238 + j) { m |= 1u64 << s; } }
                                sim.qubits[238 + j] = m;
                                hmr.push([12, 238 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut lam_all = q256_494.clone(); lam_all.extend_from_slice(out_lanes);
                            let glam = unpack_u256(&lam_all, &sim.qubits);
                            let gr = unpack_u256(q0_131, &sim.qubits);
                            let gv = unpack_u256(q494_619, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 { if glam[s] != bt.lam[s] || gr[s] != bt.r3[s] || gv[s] != bt.v3[s] { vb += 1; hm &= !(1u64 << s); } }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 131..238 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            if tot.0 <= 15 {
                let st = run_exact_final_pipeline_stream(|out| emit_bp_620(out, yc, vc, bi, tw, 5, 2));
                eprintln!(
                    "  [W9p3-BP]  {:<28} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={}) | dFIN={:+5.2}M dCCX={:+5.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
                    (st.final_ops as f64 / 1e6) - 164.33, (st.final_ccx as f64 / 1e6) - 61.66,
                );
            } else {
                eprintln!("  [W9p3-BP]  {:<28} | 4096: val={:>3} (est9k={:6.2}) anc=0 ph=0 cl=0 mq={} [SKIP FINAL]",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q);
            }
        }
    }

    // 4. E1_620 & Fp17_620 PURE-NCT (m64 b41t33 + m32 b43t34, y_cl=39!)
    {
        let r_full: Vec<u16> = (0..125).collect();
        let y_full: Vec<u16> = (249..505).collect();
        let p_lo: Vec<u16> = (505..619).collect();
        for &(tag, is_fp17, asym_m, yc, vc, bi, tw, base_f, base_c) in &[
            ("E1_y39v54_m64_b41t33_NCT",   false, 2u8, 39usize, 54usize, 41usize, 33usize, 107.61f64, 31.66f64),
            ("Fp17_y39v54_m64_b41t33_NCT", true,  2u8, 39usize, 54usize, 41usize, 33usize, 104.24f64, 31.51f64),
            ("E1_y39v55_m32_b43t34_NCT",   false, 5u8, 39usize, 55usize, 43usize, 34usize, 107.61f64, 31.66f64),
            ("Fp17_y39v55_m32_b43t34_NCT", true,  5u8, 39usize, 55usize, 43usize, 34usize, 104.24f64, 31.51f64),
        ] {
            DEV_E1_FP17_ASYM_MODE.store(asym_m, Ordering::Relaxed);
            let eb = m6_erase_bits_e1(is_fp17, 17);
            let mut rows = Vec::new();
            set_m6b_tls_overrides(125, 17);
            if is_fp17 { emit_fp17_620_ex(&mut |r| rows.push(r), false, yc, vc, 12, bi, tw, 0, 0, 0, 0); }
            else       { emit_e1_scan_d_620_ex(&mut |r| rows.push(r), false, yc, vc, 12, bi, tw, 0, 0, 0, 0); }
            set_m6b_tls_overrides(0, 0);
            let max_q = rows.iter().filter_map(|&r| super::cuts::row_max_qubit(r)).max().unwrap_or(0);
            assert!(max_q <= 619);
            let rows_ref = &rows[..]; let b_ref = &batches4k[..];
            let chunk_sz = (64 + n_thr - 1) / n_thr;
            let tot = std::thread::scope(|sc| {
                let mut hs = Vec::new();
                for t in 0..n_thr {
                    let lo = t * chunk_sz; let hi = (lo + chunk_sz).min(64);
                    if lo >= hi { continue; }
                    let (q0_256, q256_512, r_full, y_full, p_lo, eb, curve) =
                        (&q0_256, &q256_512, &r_full, &y_full, &p_lo, &eb, &curve);
                    hs.push(sc.spawn(move || {
                        let (mut vb, mut ab, mut pb, mut cb) = (0, 0, 0, 0);
                        for bi_i in lo..hi {
                            let bt = &b_ref[bi_i];
                            let mut y_in = [alloy_primitives::U256::ZERO; 64];
                            for s in 0..64 {
                                if is_fp17 {
                                    let p3 = curve.add(bt.x1[s], bt.y1[s], bt.a[s], bt.b[s]);
                                    let sum = p3.1.overflowing_add(bt.b[s]);
                                    y_in[s] = if sum.1 || sum.0 >= p_secp { sum.0.wrapping_sub(p_secp) } else { sum.0 };
                                } else {
                                    let w = mod_sub(bt.y1[s], bt.b[s], p_secp);
                                    let v1_s = if bt.sig1[s] { mod_sub(alloy_primitives::U256::ZERO, bt.v1[s], p_secp) } else { bt.v1[s] };
                                    y_in[s] = v1_s.mul_mod(w, p_secp);
                                }
                            }
                            let (r_src, v_src, sig_src) = if is_fp17 { (&bt.r3, &bt.v3, &bt.sig3) } else { (&bt.r1, &bt.v1, &bt.sig1) };
                            let mut sx = xof_seeded(format!("w9p3-ef-{tag}-{bi_i}").as_bytes());
                            let mut sim = Simulator::new(620, 65536, &mut sx);
                            pack_u256(&bt.a, q0_256, &mut sim.bits);
                            pack_u256(&bt.b, q256_512, &mut sim.bits);
                            pack_u256(v_src, r_full, &mut sim.qubits);
                            pack_u256(&y_in, y_full, &mut sim.qubits);
                            pack_u256(r_src, p_lo, &mut sim.qubits);
                            let mut sm = 0u64;
                            for s in 0..64 { if sig_src[s] { sm |= 1u64 << s; } }
                            sim.qubits[619] = sm;
                            let mut hmr = Vec::with_capacity(17);
                            for (j, &b_id) in eb.iter().enumerate() {
                                let mut m = 0u64;
                                for s in 0..64 { if r_src[s].bit(114 + j) { m |= 1u64 << s; } }
                                sim.qubits[125 + j] = m;
                                hmr.push([12, 125 + j as u16, b_id, NONE]);
                            }
                            let mut st = SimExecState::new();
                            sim_rows(&mut sim, &mut st, &hmr); sim_rows(&mut sim, &mut st, rows_ref);
                            let mut r_all = p_lo.clone(); r_all.extend(125..142u16);
                            let gr = unpack_u256(&r_all, &sim.qubits);
                            let gv = unpack_u256(r_full, &sim.qubits);
                            let gy = unpack_u256(y_full, &sim.qubits);
                            let mut hm = u64::MAX;
                            for s in 0..64 { if gr[s] != r_src[s] || gv[s] != v_src[s] || gy[s] != y_in[s] { vb += 1; hm &= !(1u64 << s); } }
                            if ((sim.qubits[619] ^ sm) & hm) != 0 { ab += 1; }
                            for q in 142..249 { if (sim.qubits[q] & hm) != 0 { ab += 1; } }
                            pb += (sim.phase & hm).count_ones() as usize;
                            for b_id in 512..65536 { if (sim.bits[b_id] & hm) != 0 { cb += 1; } }
                        }
                        (vb, ab, pb, cb)
                    }));
                }
                let mut tot = (0, 0, 0, 0);
                for h in hs { let r = h.join().unwrap(); tot.0 += r.0; tot.1 += r.1; tot.2 += r.2; tot.3 += r.3; }
                tot
            });
            drop(rows);
            assert_eq!((tot.1, tot.2, tot.3), (0, 0, 0), "{tag} dirt!");
            if tot.0 <= 15 {
                let st = run_exact_final_pipeline_stream(|out| {
                    set_m6b_tls_overrides(125, 17);
                    if is_fp17 { emit_fp17_620_ex(out, false, yc, vc, 12, bi, tw, 0, 0, 0, 0); }
                    else       { emit_e1_scan_d_620_ex(out, false, yc, vc, 12, bi, tw, 0, 0, 0, 0); }
                    set_m6b_tls_overrides(0, 0);
                });
                eprintln!(
                    "  [W9p3-EF]  {:<28} | 4096: val={:>2} (est9k={:5.2}) anc=0 ph=0 cl=0 mq={} | RAW={:6.2}M FINAL={:6.2}M (ccx={:5.2}M hmr={}) | dFIN={:+5.2}M dCCX={:+5.2}M",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q,
                    st.raw_ops as f64 / 1e6, st.final_ops as f64 / 1e6, st.final_ccx as f64 / 1e6, st.final_hmr,
                    (st.final_ops as f64 / 1e6) - base_f, (st.final_ccx as f64 / 1e6) - base_c,
                );
            } else {
                eprintln!("  [W9p3-EF]  {:<28} | 4096: val={:>3} (est9k={:6.2}) anc=0 ph=0 cl=0 mq={} [SKIP FINAL]",
                    tag, tot.0, tot.0 as f64 * 9024.0 / 4096.0, max_q);
            }
        }
        DEV_E1_FP17_ASYM_MODE.store(2, Ordering::Relaxed);
    }

    DEV_SCAN_ASYM_V2.store(2, Ordering::Relaxed);
    eprintln!("[DONE] test_wave9_q620_purenct_p3_cert elapsed = {:.2}s", t0.elapsed().as_secs_f64());
}
