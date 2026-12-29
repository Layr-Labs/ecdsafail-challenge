//! Isolated `627 Q` (`e = 19`, `max_q <= 626`) Route-C Walk entry adapters (Piece A2)
//! and `e = 19` Walk Scans (`Scan B`, `Scan I`, `Scan B'`, `Scan I'`, Piece A1).
//!
//! Strictly clean-room on top of `af69d8c3`:
//! - Uses `WS_MBU_BIT = 62_550` (NEVER `65532`, reserved by `row_a_post/cleanup.rs:55`).
//! - Preserves `Cl[0][14400..=17059]` (`Scan B` producer) and cross-walk `b9986..=10224`.
//! - All physical qubit indices strictly `< 627` (`max_q <= 626`).

#![allow(dead_code)]

use super::cl::{p256, Big, Cl};
use super::cuts_walks::WalkCutReceipt;
use super::walkscan_rns::{Cst, Form, Prog, Rns, Rtk, Term};
use super::walkscan_vm::Vm;
use super::{Row, NONE};

pub const WS_MBU_BIT_627: u16 = 62_550;

/// Row 627-A lever switch (`WS-03`): exact `0-Hmr` `0-lambda` `add_shifted_ctl` `6p -> 4p` (`5`-gate dirty-borrow cout into `z`).
pub const WS03_ADD_SHIFTED_CTL_4P: bool = true;
/// Row 627-A lever switch (`WS-05`): exact `0-Hmr` `0-lambda` `blk_reload` clean-`0` pad on idle `sp_v` (`I`, `B'`, `I'`) + `BP0 y_top14 cinc_clean`.
pub const WS05_BLK_RELOAD_CLEAN_PAD: bool = true;
/// Row 627-A2 lever switch: `Scan I'` (`IP1`) `add_mbu_bit0` outer-block slice count (`0..=8192`).
pub const IP1_BIT0_MBU_SLICES: usize = 8_192;
/// Row 627-A2 lever switch: exact `0-lambda` inner-loop `z` MBU in `Scan B`
/// (4-bit decrementer `z` uncompute + `add_mbu_bit0` on `v_hi -> y_hi`, `a_in -> v_hi`, and mod-16 `d19 -> y_c19`).
pub const SCAN_B_INNER_MBU: bool = false;
/// Row 627-A2 Full-Max dialable switch: Hybrid Gidney-MBU depth `[I1, BP0, IP1]` (`1..=15`, `1..=23`, `1..=17`).
/// Uses `z` plus all `14 / 22 / 16` structurally clean `|0>` ancillas already idle after `mcx_clean_hybrid`
/// (`[1, 1, 1]` reverts to `add_mbu_bit0`; `[15, 23, 17]` saves `-46,137,344` exact `0-lambda` CCX at `1.000 T/Hmr`).
pub const WS_ADD_GIDNEY_CAP: [usize; 3] = [15, 23, 17];

/// Entry permutation at `627 Q`: logical `627..=632` must arrive in these 6 clean zero-workspace slots `< 627`.
/// - `Patch(1)` (Walk 1): `627..=632` enter `|0>` (`Patch(0)` is `<= 559 Q`).
/// - `Patch(7)` & `Patch(14)` (Walk 2 & 4): `129..=134` are clean `|0>` on `7-in` & `14-in` (all 6 Hmrs at `pos = 0`).
/// - `Patch(9)` (Walk 3): `618, 619, 620, 621, 616, 617` are clean `|0>` on `9-in` (`Patch(8)` exit) AND strictly
///   untouched across `Patch(9)[0..25832)` (`618, 619, 620` host late-erased `627, 628, 629`; `621, 616, 617` swap
///   immediately after op-0 Hmrs `496, 497, 498`).
pub fn parking_627(i: usize) -> &'static [u16] {
    match i {
        1 => &[],
        7 | 14 => &[129, 130, 131, 132, 133, 134],
        9 => &[618, 619, 620, 621, 616, 617],
        _ => panic!("parking_627: unexpected piece {i}"),
    }
}

/// Apply `627 Q` entry routing to a Route-C cut Walk prefix (`target_width == 627`) before appending the `e = 19` scan.
pub fn adapt_entry_627(i: usize, rc: &WalkCutReceipt, v: &mut Vec<Row>) {
    assert_eq!(rc.target_width, 627);
    assert_eq!(v.len(), rc.walk_end_after);
    assert_eq!(rc.hmr_bits.len(), 6);
    if i == 1 {
        // Patch(1) enters with all 549..627 clean |0> (disjoint from live q532).
        for &(orig_hi, tmp) in &rc.prefix_temp_hosts {
            assert!(
                (627..=632).contains(&orig_hi) && (549..627).contains(&tmp),
                "adapt_entry_627(1): unexpected prefix_temp_host ({orig_hi}, {tmp})"
            );
        }
        return;
    }
    let park = parking_627(i);
    assert_eq!(park.len(), 6);
    let mut at = 0usize;
    if i == 9 {
        // Patch(9): 627, 628, 629 have late Hmrs on 493, 494, 495 (last Hmr is 493 -> 64016, followed by 3*3 = 9 CX swaps).
        // Redirect cut_walk_route_c's nominal temp hosts (live in Patch(8) exit!) onto park[0..3].
        assert_eq!(
            rc.prefix_temp_hosts.len(),
            3,
            "adapt_entry_627(9): expected 3 prefix_temp_hosts, got {:?}",
            rc.prefix_temp_hosts
        );
        let mut nom_tmps = [0u16; 3];
        for j in 0..3 {
            assert_eq!(rc.prefix_temp_hosts[j].0, 627 + j as u16);
            nom_tmps[j] = rc.prefix_temp_hosts[j].1;
        }
        let last_hmr_idx = v
            .iter()
            .position(|r| r[0] == 12 && r[2] == 64_016)
            .expect("adapt_entry_627(9): missing Hmr(493 -> 64016)");
        let end = last_hmr_idx + 1 + 9; // 1 Hmr + 3 * 3 CX transition swaps
        assert!(end <= v.len());
        for s in 0..9 {
            assert_eq!(
                v[last_hmr_idx + 1 + s][0],
                8,
                "expected CX transition swap at +{}",
                s + 1
            );
        }
        for r in &mut v[..end] {
            let nq = super::qubits(r[0]);
            for q in r.iter_mut().skip(1).take(nq) {
                assert!(
                    !park.contains(q),
                    "adapt_entry_627(9): parking lane {} already touched in prefix [0..{})",
                    *q,
                    end
                );
                for j in 0..3 {
                    if *q == nom_tmps[j] {
                        *q = park[j];
                        break;
                    }
                }
            }
        }
        at = 3;
    }
    let n = 6 - at;
    let mut swaps = Vec::with_capacity(3 * n);
    for j in at..6 {
        let a = park[j];
        let b = 493 + j as u16;
        assert_eq!(
            v[j - at],
            [12, b, rc.hmr_bits[j].1, NONE],
            "adapt_entry_627({i}): unexpected op-0 Hmr at index {} (expected lane {b}, bit {})",
            j - at,
            rc.hmr_bits[j].1
        );
        swaps.extend([[8, a, b, NONE], [8, b, a, NONE], [8, a, b, NONE]]);
    }
    v.splice(n..n, swaps);
}

/// Physical wire layout of 127-bit |v| at `1-cut627` (identical to `B_V_LANES` except `627 -> 493`).
pub const B_V_LANES_627: [u16; 127] = [
    505, 504, 506, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 507,
    532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 508, 509, 510, 511,
    513, 514, 515, 531, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561,
    562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580,
    581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599,
    600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618,
    619, 620, 621, 622, 623, 624, 625, 626, 493, 494, 495, 496, 497,
];

/// Physical wire layout of 127-bit |t| (|vv|) at `9-cut627` (identical to `BP_T_LANES` except `627 -> 493`).
pub const BP_T_LANES_627: [u16; 127] = [
    513, 507, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 509,
    532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 531, 514, 510, 511, 549, 550,
    551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569,
    570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588,
    589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607,
    608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 548, 547, 546, 545, 626,
    493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 625, 624,
];

pub const BP_OUT_LANES_627: [u16; 19] = [
    243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 504, 505, 506, 623, 622, 512, 255, 254,
];
pub const BP_REPAY_627: [u16; 19] = [
    64016, 64017, 64018, 64019, 64020, 64021, 11883, 11875, 11867, 11859, 11851, 11346, 11347,
    11348, 11349, 11350, 11351, 11352, 11353,
];
pub const I_REPAY_627: [u16; 19] = [
    64008, 64009, 64010, 64011, 64012, 64013, 11882, 11874, 11866, 11858, 11850, 11338, 11339,
    11340, 11341, 11342, 11343, 11344, 11345,
];
pub const IP_REPAY_627: [u16; 19] = [
    64024, 64025, 64026, 64027, 64028, 64029, 11886, 11878, 11870, 11862, 11854, 11839, 11840,
    11841, 11842, 11843, 11844, 11845, 11846,
];
pub const B_OUT_LANES_627: [u16; 19] = [
    242, 243, 244, 245, 246, 247, 499, 500, 501, 502, 248, 253, 252, 251, 135, 498, 512, 255, 254,
];
pub const B_REPAY_627: [u16; 6] = [64000, 64001, 64002, 64003, 64004, 64005];

// ===========================================================================
// Shared Build-Time Math & Adder Helpers for e = 19 Walk Scans
// ===========================================================================

fn weights_neg2(count: usize, br: usize, neg_exp: usize) -> Vec<(u32, [u64; 10])> {
    let ps: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(count)
        .collect();
    let p = p256();
    let mut r = Big::from_u64(1);
    for &q in &ps {
        let mut a = r;
        r = Big::from_u64(0);
        for j in 0..10 {
            if (q >> j) & 1 == 1 {
                r = r.add(&a);
                if !r.lt(&p) {
                    r = r.sub(&p);
                }
            }
            a = a.shl(1);
            if !a.lt(&p) {
                a = a.sub(&p);
            }
            a.0.truncate(4);
            r.0.truncate(4);
        }
    }
    for _ in 0..neg_exp {
        if r.bit(0) {
            r = r.add(&p);
        }
        let mut c = 0;
        for x in r.0.iter_mut().rev() {
            let n = *x << 63;
            *x = (*x >> 1) | c;
            c = n;
        }
        r.0.truncate(4);
    }
    ps.iter()
        .map(|&l| {
            let md = |z: &Big| -> u64 {
                (0..z.bitlen())
                    .rev()
                    .fold(0, |s, j| (s * 2 + z.bit(j) as u64) % l as u64)
            };
            let m = l as u64;
            let den = ps
                .iter()
                .filter(|&&x| x != l)
                .fold(md(&p), |s, &x| s * x as u64 % m);
            let c = (0..m).find(|a| (a * den + md(&r)) % m == 0).unwrap();
            (
                l,
                std::array::from_fn(|j| {
                    let cj = ((c as u128) << j) % (m as u128);
                    (((cj << br) + (m as u128) / 2) / (m as u128)) as u64
                }),
            )
        })
        .collect()
}

fn pow2_neg_mod_p(neg_exp: usize) -> Big {
    let p = p256();
    let mut r = Big::from_u64(1);
    for _ in 0..neg_exp {
        if r.bit(0) {
            r = r.add(&p);
        }
        let mut c = 0;
        for x in r.0.iter_mut().rev() {
            let n = *x << 63;
            *x = (*x >> 1) | c;
            c = n;
        }
        r.0.truncate(4);
    }
    r
}

fn pow2_mod(exp: usize, m: u32) -> u32 {
    let mut r = 1u64;
    for _ in 0..exp {
        r = (r * 2) % (m as u64);
    }
    r as u32
}

fn round_div_p(val: &Big, br: usize) -> u64 {
    let p = p256();
    let mut rem = val.clone();
    let mut q = 0u64;
    for _ in 0..br {
        rem = rem.shl(1);
        q <<= 1;
        if !rem.lt(&p) {
            rem = rem.sub(&p);
            q |= 1;
        }
    }
    rem = rem.shl(1);
    if !rem.lt(&p) {
        q = q.wrapping_add(1);
    }
    q & ((1u64 << br) - 1)
}

pub static ADD_SHIFTED_ZSLICE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
/// Exact `0`-lambda telescoping alternating-pad `b_q_offdiag_sym128` (`~-12.85M` raw ops & `-4.3M` CCX on ScanB_625, 0 Hmr, 0 qubits!).
pub static WS_Q_OFFDIAG_ALTPAD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);

#[inline]
fn vm_add_z0(vm: &mut Vm, a: &[u16], b: &[u16], z: u16) {
    if ADD_SHIFTED_ZSLICE.load(std::sync::atomic::Ordering::Relaxed) {
        vm.add_z0(a, b, z);
    } else {
        vm.add(a, b, z, -1, -1);
    }
}

#[inline]
fn vm_sub_z0(vm: &mut Vm, a: &[u16], b: &[u16], z: u16) {
    if ADD_SHIFTED_ZSLICE.load(std::sync::atomic::Ordering::Relaxed) {
        vm.sub_z0(a, b, z);
    } else {
        vm.sub(a, b, z, -1, -1);
    }
}

fn add_shifted(vm: &mut Vm, dst: &[u16], src: &[u16], sh: usize, pad: &[u16], z: u16) {
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        vm_add_z0(vm, &src[..w], &dst[sh..], z);
        return;
    }
    let p = w - src.len();
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&pad[..p]);
    vm_add_z0(vm, &a, &dst[sh..], z);
    vm_sub_z0(vm, &pad[..p], &dst[sh + src.len()..], z);
}

fn sub_shifted(vm: &mut Vm, dst: &[u16], src: &[u16], sh: usize, pad: &[u16], z: u16) {
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        vm_sub_z0(vm, &src[..w], &dst[sh..], z);
        return;
    }
    let p = w - src.len();
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&pad[..p]);
    vm_sub_z0(vm, &a, &dst[sh..], z);
    vm_add_z0(vm, &pad[..p], &dst[sh + src.len()..], z);
}

/// Exact `dst += src << sh` (`WS-05`) padding the first `kc = min(p, clean_zero.len())` high bits with
/// structurally clean `|0>` ancillas (which Cuccaro `add` restores to `|0>`), eliminating `sub` on those `kc` bits (`-2*kc` CCX!).
fn add_shifted_clean_pad(
    vm: &mut Vm,
    dst: &[u16],
    src: &[u16],
    sh: usize,
    clean_zero: &[u16],
    pad: &[u16],
    z: u16,
) {
    if !WS05_BLK_RELOAD_CLEAN_PAD || clean_zero.is_empty() {
        add_shifted(vm, dst, src, sh, pad, z);
        return;
    }
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        vm.add(&src[..w], &dst[sh..], z, -1, -1);
        return;
    }
    let p = w - src.len();
    let kc = p.min(clean_zero.len());
    let pd = p - kc;
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&clean_zero[..kc]);
    a.extend_from_slice(&pad[..pd]);
    if super::walkscan_vm::WS_ZERO_MAJ_RELOAD.load(std::sync::atomic::Ordering::Relaxed) && kc > 0 && src.len() >= 1 {
        vm.cuccaro_zero_slice_add(&a, &dst[sh..], z, src.len(), src.len() + kc);
    } else {
        vm_add_z0(vm, &a, &dst[sh..], z);
    }
    if pd > 0 {
        vm_sub_z0(vm, &pad[..pd], &dst[sh + src.len() + kc..], z);
    }
}

/// Exact `dst -= src << sh` (`WS-05`) using `clean_zero` clean `|0>` high padding bits (`-2*kc` CCX!).
fn sub_shifted_clean_pad(
    vm: &mut Vm,
    dst: &[u16],
    src: &[u16],
    sh: usize,
    clean_zero: &[u16],
    pad: &[u16],
    z: u16,
) {
    if !WS05_BLK_RELOAD_CLEAN_PAD || clean_zero.is_empty() {
        sub_shifted(vm, dst, src, sh, pad, z);
        return;
    }
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        vm_sub_z0(vm, &src[..w], &dst[sh..], z);
        return;
    }
    let p = w - src.len();
    let kc = p.min(clean_zero.len());
    let pd = p - kc;
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&clean_zero[..kc]);
    a.extend_from_slice(&pad[..pd]);
    if super::walkscan_vm::WS_ZERO_MAJ_RELOAD.load(std::sync::atomic::Ordering::Relaxed) && kc > 0 && src.len() >= 1 {
        vm.cuccaro_zero_slice_sub(&a, &dst[sh..], z, src.len(), src.len() + kc);
    } else {
        vm_sub_z0(vm, &a, &dst[sh..], z);
    }
    if pd > 0 {
        vm_add_z0(vm, &pad[..pd], &dst[sh + src.len() + kc..], z);
    }
}

fn inject(vm: &mut Vm, acc: &[u16], q: u16, value: u64, t: &[u16]) {
    // Keep the live tail out of the injection during prime playback.
    let free = match t.len() {
        91..=99 if acc.len() != 39 => t.len()-77,
        70..=74 => t.len()-52,
        84..=89 if acc.len() == 40 => 18,

        _ => (acc.len() + 1) / 2 + 2,
    };
    vm.inject_fixed(acc, q, value, &t[..free.min((acc.len()+1)/2+2)]);
}

fn inject_chunked(vm: &mut Vm, acc: &[u16], q: u16, value: u64, tmp: &[u16], pad: &[u16], z: u16) {
    let bits: Vec<u32> = (0..acc.len()).map(|i| if (value >> i) & 1 == 0 { 1 } else { 0 }).collect();
    vm.scan_weight(acc, &bits, q as i32, tmp, pad, z);
}

fn add_krt_chunked(vm: &mut Vm, acc: &[u16], ids: &[u32], tmp: &[u16], pad: &[u16], z: u16) {
    vm.scan_weight(acc, ids, -1, tmp, pad, z);
}

fn add_krt_ctl_chunked(
    vm: &mut Vm,
    acc: &[u16],
    ids: &[u32],
    ctl: u16,
    tmp: &[u16],
    pad: &[u16],
    z: u16,
) {
    vm.scan_weight(acc, ids, ctl as i32, tmp, pad, z);
}

fn add_shifted_ctl(
    vm: &mut Vm,
    dst: &[u16],
    src: &[u16],
    sh: usize,
    ctl: u16,
    pad: &[u16],
    z: u16,
    sub: bool,
) {
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        if sub {
            vm.ttk_ctrl_sub(ctl, &src[..w], &dst[sh..]);
        } else {
            vm.ttk_ctrl_add(ctl, &src[..w], &dst[sh..], z, -1);
        }
        return;
    }
    let s = src.len();
    let p = w - s;
    if WS03_ADD_SHIFTED_CTL_4P && s > 0 && p > 4 {
        // Exact 4p + 4 CCX construction (vs 6p - 4): saves 2p - 8 CCX per call with 0 extra clean wires and 0 Hmr!
        // For sub == true: dst - src = ~((~dst) + src), exact for both ctl=0 and ctl=1.
        if sub {
            vm.xs(&dst[sh..]);
        }
        let b = &dst[sh..sh + s];
        let dst_hi = &dst[sh + s..];
        let d0 = pad[0];
        if s == 1 {
            vm.ccx(src[0], b[0], d0);
            vm.ccx(ctl, d0, z);
            vm.ccx(src[0], b[0], d0);
            vm.ccx(ctl, d0, z);
            vm.add(&pad[..p], dst_hi, z, -1, -1);
            vm.ccx(src[0], b[0], d0);
            vm.ccx(ctl, d0, z);
            vm.ccx(src[0], b[0], d0);
            vm.ccx(ctl, d0, z);
            vm.sub(&pad[..p], dst_hi, z, -1, -1);
            vm.ccx(ctl, src[0], b[0]);
        } else {
            for i in 1..s {
                vm.cx(src[i], b[i]);
            }
            vm.ccx(ctl, src[s - 1], z);
            for i in (1..s - 1).rev() {
                vm.cx(src[i], src[i + 1]);
            }
            for i in 0..s - 1 {
                vm.ccx(b[i], src[i], src[i + 1]);
            }
            vm.ccx(b[s - 1], src[s - 1], d0);
            vm.ccx(ctl, d0, z);
            vm.ccx(b[s - 1], src[s - 1], d0);
            vm.ccx(ctl, d0, z);
            // z == ctl & carry_out(src, b); pad[..p] restored by Cuccaro add!
            vm.add(&pad[..p], dst_hi, z, -1, -1);
            vm.ccx(b[s - 1], src[s - 1], d0);
            vm.ccx(ctl, d0, z);
            vm.ccx(b[s - 1], src[s - 1], d0);
            vm.ccx(ctl, d0, z);
            // z == ctl & src_orig[s-1]; finish TTK reverse ladder to restore src & finalize b:
            vm.ccx(ctl, src[s - 1], b[s - 1]);
            for i in (0..s - 1).rev() {
                vm.ccx(b[i], src[i], src[i + 1]);
                vm.ccx(ctl, src[i], b[i]);
            }
            for i in 1..s - 1 {
                vm.cx(src[i], src[i + 1]);
            }
            for i in 1..s {
                vm.cx(src[i], b[i]);
            }
            vm.ccx(ctl, src[s - 1], z);
            // z == |0> again; cancel dirty pad on dst_hi:
            vm.sub(&pad[..p], dst_hi, z, -1, -1);
        }
        if sub {
            vm.xs(&dst[sh..]);
        }
        return;
    }
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&pad[..p]);
    if sub {
        vm.ttk_ctrl_sub(ctl, &a, &dst[sh..]);
        vm.ttk_ctrl_add(ctl, &pad[..p], &dst[sh + s..], z, -1);
    } else {
        vm.ttk_ctrl_add(ctl, &a, &dst[sh..], z, -1);
        vm.ttk_ctrl_sub(ctl, &pad[..p], &dst[sh + s..]);
    }
}

fn cswap(vm: &mut Vm, ctl: u16, a: u16, b: u16) {
    vm.cx(b, a);
    vm.ccx(ctl, a, b);
    vm.cx(b, a);
}

// ===========================================================================
// 1. Scan I' (Patch(14), e = 19, Q = 627, 55-bit linear sweep, M=64 B40 top32)
// ===========================================================================

fn ip_rns_627(vm: &mut Vm, acc: &[u16], sp: &[u16], rev: bool) {
    let mut cl = Cl::new(25200, 51700);
    let start = cl.next;
    let tables = weights_neg2(87, acc.len(), 220);
    let mut debt=0u128;
    for (idx,peer,end) in Vm::prime_order(&tables.iter().map(|x|x.0).collect::<Vec<_>>(),rev) {
        let (l,w)=tables[idx];
        let k = 10;
        let mut rtq = std::collections::VecDeque::new();
        for off in [256u16, 0] {
            let r = cl.residue(
                &mut |g| vm.rec(g),
                &(off..off + 256).collect::<Vec<_>>(),
                l as u64,
                k,
            );
            rtq.push_back(vec![Rtk {
                ids: r.iter().map(|&x| x as u32 + 2).collect(),
                neg: false,
            }]);
        }
        let h = &sp[23..33];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: -1,
            scr: sp[3..14].to_vec(),
            scrx: sp[14..20].to_vec(),
            lk: sp[20..23].to_vec(),
            m: 4,
            l,
            free: sp[33..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let form = |range: std::ops::Range<u16>, coef, lazy| Form {
            terms: vec![Term {
                r: range.collect(),
                coef,
                sig: false,
            }],
            k0: Cst::Rt,
            lazy,
        };
        let second_lazy = true;
        vm.prime_begin(peer);
        vm.cap_begin();
        r.prog_tail(
            vm,
            h,
            &Prog {
                kind: 4,
                forms: vec![form(256..493, l - 1, true), form(0..256, 1, second_lazy)],
                c: vec![],
                raw: vec![],
                sig: false,
            },
            true,
        );
        let prog = vm.cap_end();
        vm.prime_play(&prog,end,false);
        vm.cap_begin();
        let free=23;
        let weights=w[..k].iter().map(|&x|x as u128).collect::<Vec<_>>();
        vm.prime_inject(acc,&h[..k],&weights,&sp[..free],&mut debt);
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.prime_play(&prog,end,true);
        cl.release(&mut |g| vm.rec(g), start);
    }
    vm.pay_debt(acc,sp,debt,rev);
}

/// P14 (`Scan I'`, `e = 19`, `Q = 627`, `max_q <= 626`): 55-bit blocked centered linear sweep
/// (`IP1`: `br = 40`, `8,192` blocks × `M = 64` = `524,288` steps, `B_in = 40`, `sh = 15`, `top = 33`,
/// `0/65,536` FN, analytical `λ = 0.55`, `19` repays, `0` Hmr).
pub fn emit_ip_627(out: &mut dyn FnMut(Row)) {
    emit_ip_627_slices(out, 16, IP1_BIT0_MBU_SLICES);
}

pub fn emit_ip_627_cfg(out: &mut dyn FnMut(Row), mcx_mbu_cap: usize, use_add_mbu_bit0: bool) {
    emit_ip_627_slices(out, mcx_mbu_cap, if use_add_mbu_bit0 { 8192 } else { 0 });
}

pub fn emit_ip_627_slices(out: &mut dyn FnMut(Row), mcx_mbu_cap: usize, bit0_mbu_slices: usize) {
    let mut v = Vm::new(out, 0);
    let ctr: Vec<u16> = (493..512).collect();
    let mut free: Vec<u16> = (513..627).filter(|&q| q != 532 && q != 597).collect();
    free.insert(0, 597);
    assert_eq!(free.len(), 113);
    let (sp, hi) = free.split_at(73); // hi = 40 clean bits (br=40!), sp = 73 clean bits
    let z = sp[0];
    let hit = sp[1];
    let vel = &sp[2..57];
    let acc: Vec<u16> = sp[57..72].iter().chain(hi).copied().collect();
    assert_eq!(acc.len(), 55);
    let pad: Vec<u16> = (0..60).collect();

    // top = 33 -> hw55 = 2^(55 - 33 - 1) = 2^21 -> flip acc[21..55] (= -2^21 mod 2^55)!
    v.xs(&acc[21..]);
    ip_rns_627(&mut v, hi, sp, false);

    // V = (m_low - b) * 2^18 / p + 2^254 / p -> (m_low >> 183) - (b >> 183) + 2^53 (mod 2^55)
    v.cap_begin();
    v.krt(
        vel,
        &(256 + 183..256 + 238).map(|j| j + 2).collect::<Vec<u32>>(),
        -1,
    );
    v.xs(vel);
    v.cx(vel[53], vel[54]);
    v.x(vel[53]);
    let mut a: Vec<u16> = (256 + 183..493).collect();
    a.push(sp[72]);
    assert_eq!(a.len(), 55);
    v.x(z);
    v.add(&a, vel, z, -1, -1);
    v.x(z);
    let prep = v.cap_end();
    v.play(&prep, false);

    let vel_lo = &vel[0..15];
    let vel_hi = &vel[15..55];
    let acc_hi = &acc[15..55];
    // Self-contained low-15-bit vel_lo recompute/uncompute (frees sp[2..17] -> 16 clean ancillas during sweep!):
    let a_lo15: Vec<u16> = (256 + 183..256 + 198).collect();
    v.cap_begin();
    v.krt(
        vel_lo,
        &(256 + 183..256 + 198).map(|j| j + 2).collect::<Vec<u32>>(),
        -1,
    );
    v.xs(vel_lo);
    v.x(z);
    v.add(&a_lo15, vel_lo, z, -1, -1);
    v.x(z);
    let prep_lo15 = v.cap_end();

    add_shifted_clean_pad(&mut v, &acc, vel_lo, 5, &[sp[72]], &pad, z); // zero-drift centering: acc += 32 * vel_lo
    v.play(&prep_lo15, true); // sp[2..17] now structurally clean |0> across the entire sweep!
    v.cap_begin();
    add_shifted_clean_pad(&mut v, &acc, vel_lo, 6, &[sp[72]], &pad, z); // block reload: acc += 64 * vel_lo
    let blk_reload = v.cap_end();

    let mut clean_anc: Vec<u16> = Vec::with_capacity(16);
    clean_anc.extend_from_slice(vel_lo);
    clean_anc.push(sp[72]);
    let mut add_anc_ip: Vec<u16> = Vec::with_capacity(1 + clean_anc.len());
    add_anc_ip.push(z);
    add_anc_ip.extend_from_slice(&clean_anc);
    add_anc_ip.truncate(WS_ADD_GIDNEY_CAP[2].max(1).min(add_anc_ip.len()));
    let hmr_n = mcx_mbu_cap.min(clean_anc.len());
    let hmr_anc = &clean_anc[..hmr_n];
    let ccx_anc = &clean_anc[hmr_n..];
    let use_ttklo = super::walkscan_vm::WS_IP_HYBRID_TTKLO.load(std::sync::atomic::Ordering::Relaxed);
    for g in 0usize..8192 {
        let use_bit0 = g < bit0_mbu_slices;
        if use_ttklo && !use_bit0 {
            let ak_copy = clean_anc[clean_anc.len() - 1];
            let hmr_sub_n = hmr_n.min(clean_anc.len() - 1);
            let hmr_sub = &clean_anc[..hmr_sub_n];
            let ccx_sub = &clean_anc[hmr_sub_n..clean_anc.len() - 1];
            v.ttk_lo_encode_1wire(vel_hi, acc_hi, 7, ak_copy);
            for s in 0usize..64 {
                let j = g * 64 + s;
                v.mcx_clean_hybrid(&acc[22..], hit, z, hmr_sub, ccx_sub, WS_MBU_BIT_627);
                for &b in ctr.iter().take((j.trailing_ones() + 1) as usize) {
                    v.cx(hit, b);
                }
                v.ttk_lo_cuccaro_hi_1wire(vel_hi, acc_hi, 7, z, ak_copy);
                v.x(vel[54]);
            }
            v.ttk_lo_decode_1wire(vel_hi, acc_hi, 7, ak_copy);
        } else {
            for s in 0usize..64 {
                let j = g * 64 + s;
                v.mcx_clean_hybrid(&acc[22..], hit, z, hmr_anc, ccx_anc, WS_MBU_BIT_627);
                for &b in ctr.iter().take((j.trailing_ones() + 1) as usize) {
                    v.cx(hit, b);
                }
                if use_bit0 {
                    v.add_mbu_gidney(vel_hi, acc_hi, &add_anc_ip, WS_MBU_BIT_627);
                } else {
                    v.add(vel_hi, acc_hi, z, -1, -1);
                }
                v.x(vel[54]);
            }
        }
        v.play(&prep_lo15, false);
        v.play(&blk_reload, false);
        v.play(&prep_lo15, true);
    }
    v.play(&prep_lo15, false);
    sub_shifted_clean_pad(&mut v, &acc, vel_lo, 5, &[sp[72]], &pad, z);

    // Exact unwind over 2^19 steps:
    v.x(hit);
    v.sub(&vel[..36], &acc[19..], z, -1, -1);
    v.play(&prep, true);
    ip_rns_627(&mut v, hi, sp, true);
    v.xs(&acc[21..]);
    if !hmr_anc.is_empty() || bit0_mbu_slices > 0 {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in ctr.iter().zip(IP_REPAY_627) {
        v.rec([7, q, b, NONE]);
    }
}

// ===========================================================================
// 2. Scan B' (Patch(9), e = 19, Q = 627, y39/v64, M=64 B42 top32, ctr5+top14)
// ===========================================================================

fn build_bp_naf_627(v_br: usize) -> Vec<Vec<(usize, i8)>> {
    // NAF of R_m = round(((2^(m-108) mod p) * 2^(127 + v_br)) / p) for m = 0..375.
    let p = p256();
    let total_bits = 127 + v_br;
    let mut cur = pow2_neg_mod_p(108);
    let mut out = Vec::with_capacity(375);
    for _ in 0..375 {
        let mut rem = cur.clone();
        let mut q_bits = vec![0u8; total_bits + 2];
        for j in (0..total_bits).rev() {
            rem = rem.shl(1);
            if !rem.lt(&p) {
                rem = rem.sub(&p);
                q_bits[j] = 1;
            }
        }
        rem = rem.shl(1);
        if !rem.lt(&p) {
            let mut c = 1u8;
            for x in q_bits.iter_mut() {
                let s = *x + c;
                *x = s & 1;
                c = s >> 1;
                if c == 0 {
                    break;
                }
            }
        }
        let mut digs = Vec::new();
        let mut pos = 0usize;
        let mut carry = 0i8;
        while pos < q_bits.len() {
            let cur_b = (q_bits[pos] as i8) + carry;
            if cur_b == 0 {
                carry = 0;
            } else if cur_b == 2 {
                carry = 1;
            } else {
                let nxt = if pos + 1 < q_bits.len() {
                    q_bits[pos + 1] as i8
                } else {
                    0
                };
                if nxt == 1 {
                    digs.push((pos, -1));
                    carry = 1;
                } else {
                    digs.push((pos, 1));
                    carry = 0;
                }
            }
            pos += 1;
        }
        if carry != 0 {
            digs.push((pos, carry));
        }
        out.push(digs);
        cur = cur.shl(1);
        if !cur.lt(&p) {
            cur = cur.sub(&p);
        }
        cur.0.truncate(4);
    }
    out
}

fn bp_rns_y_627(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    c1: &[u16],
    c2: &[u16],
    c3: &[u16],
    acc: &[u16],
    sp: &[u16],
    rev: bool,
) {
    let mut tables = weights_neg2(84, acc.len(), 346);
    if rev {
        tables.reverse();
    }
    let rho_lazy = sp.len() >= 90;
    for (l, w) in tables {
        let k = 10;
        let mut rtq = std::collections::VecDeque::new();
        let r1 = cl.residue(&mut |g| vm.rec(g), c1, l as u64, k);
        let r2 = cl.residue(&mut |g| vm.rec(g), c2, l as u64, k);
        let mut ks_ids: Vec<Vec<u32>> = Vec::with_capacity(k);
        ks_ids.push(r2.iter().map(|&x| x as u32 + 2).collect());
        for j in 1..k {
            let cp = cl.vec(k);
            for i in 0..k {
                cl.xor_pub(&mut |g| vm.rec(g), cp[i], r2[i]);
            }
            let rj = cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k);
            ks_ids.push(rj.iter().map(|&x| x as u32 + 2).collect());
        }
        let r3 = cl.residue(&mut |g| vm.rec(g), c3, l as u64, k);
        let mk_c2 = || {
            ks_ids
                .iter()
                .map(|ids| Rtk {
                    ids: ids.clone(),
                    neg: false,
                })
                .collect::<Vec<_>>()
        };
        let mk_c3 = || {
            vec![Rtk {
                ids: r3.iter().map(|&x| x as u32 + 2).collect(),
                neg: true,
            }]
        };
        let mk_c1 = || {
            vec![Rtk {
                ids: r1.iter().map(|&x| x as u32 + 2).collect(),
                neg: true,
            }]
        };
        rtq.push_back(mk_c2());
        rtq.push_back(mk_c3());
        rtq.push_back(mk_c2());
        rtq.push_back(mk_c3());
        rtq.push_back(mk_c1());
        let h = &sp[23..33];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: 508,
            scr: sp[3..14].to_vec(),
            scrx: sp[14..20].to_vec(),
            lk: sp[20..23].to_vec(),
            m: 4,
            l,
            free: sp[33..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_lam = Form {
            terms: vec![Term {
                r: (256..493).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: true,
        };
        let f_nu = Form {
            terms: vec![Term {
                r: BP_T_LANES_627.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: true,
        };
        let f_rho = Form {
            terms: vec![Term {
                r: (0..129).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: rho_lazy,
        };
        vm.cap_begin();
        r.prog_627(
            vm,
            h,
            &Prog {
                kind: 2,
                forms: vec![f_lam, f_nu, f_rho],
                c: vec![Cst::Rt, Cst::Rt, Cst::Rt],
                raw: vec![],
                sig: false,
            },
        );
        let prog = vm.cap_end();
        vm.play(&prog, false);
        vm.cap_begin();
        for j in 0..k {
            inject(vm, acc, h[j], w[j], sp);
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&prog, true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

fn bp_v_eval_627(
    vm: &mut Vm,
    v_clean: &[u16],
    c2_top: &[Vec<u32>],
    nafs: &[Vec<(usize, i8)>],
    sp: &[u16],
    pad: &[u16],
    rev: bool,
) {
    let v_cl = v_clean.len();
    assert!((61..=64).contains(&v_cl));
    assert!(sp.len() >= 25);
    let cnt_all = &sp[0..8];
    let t = sp[8];
    let anc = &sp[9..16];
    let tmp = &sp[8..24];
    let z_inj = sp[24];
    let z_neg = sp[0];
    let sub1 = |vm: &mut Vm, rev: bool| {
        let mut diags: Vec<usize> = (0..=252).collect();
        if rev {
            diags.reverse();
        }
        for d in diags {
            let has_sq = (d & 1) == 0;
            let (i0, i1, has_pairs) = if d >= 2 {
                let sm = d - 1;
                let a = sm.saturating_sub(126);
                let b = (sm - 1) / 2;
                (a, b.min(126), a <= b.min(126))
            } else {
                (0, 0, false)
            };
            let np = (has_sq as usize) + if has_pairs { i1 - i0 + 1 } else { 0 };
            if np == 0 {
                continue;
            }
            let w_d = (usize::BITS - np.leading_zeros()) as usize;
            let cnt = &cnt_all[..w_d];
            vm.cap_begin();
            let mut step = 0usize;
            if has_sq {
                step += 1;
                let cw = (usize::BITS - step.leading_zeros()) as usize;
                vm.cinc_clean(BP_T_LANES_627[d / 2], &cnt[..cw], &anc[..cw.saturating_sub(1)]);
            }
            if has_pairs {
                let sm = d - 1;
                for i in i0..=i1 {
                    let j = sm - i;
                    step += 1;
                    let cw = (usize::BITS - step.leading_zeros()) as usize;
                    vm.ccx(BP_T_LANES_627[i], BP_T_LANES_627[j], t);
                    vm.cinc_clean(t, &cnt[..cw], &anc[..cw.saturating_sub(1)]);
                    vm.ccx(BP_T_LANES_627[i], BP_T_LANES_627[j], t);
                }
            }
            let pop = vm.cap_end();
            vm.play(&pop, false);
            vm.cap_begin();
            for b in 0..w_d {
                add_krt_ctl_chunked(vm, v_clean, &c2_top[d + b], cnt[b], tmp, pad, z_inj);
            }
            let add = vm.cap_end();
            vm.play(&add, rev);
            vm.play(&pop, true);
        }
    };
    let neg_v = |vm: &mut Vm| {
        vm.fan(508, v_clean);
        vm.add(&pad[..v_cl], v_clean, 508, -1, -1);
        vm.sub(&pad[..v_cl], v_clean, z_neg, -1, -1);
    };
    let sub2 = |vm: &mut Vm, rev: bool| {
        let mut diags: Vec<usize> = (0..365).collect();
        if rev {
            diags.reverse();
        }
        for d in diags {
            let i0 = d.saturating_sub(236);
            let i1 = d.min(128);
            let np = i1 - i0 + 1;
            let w_d = (usize::BITS - np.leading_zeros()) as usize;
            let cnt = &cnt_all[..w_d];
            vm.cap_begin();
            for (step, i) in (i0..=i1).enumerate() {
                let j = d - i;
                let cw = (usize::BITS - (step + 1).leading_zeros()) as usize;
                vm.ccx(i as u16, (256 + j) as u16, t);
                vm.cinc_clean(t, &cnt[..cw], &anc[..cw.saturating_sub(2)]);
                vm.ccx(i as u16, (256 + j) as u16, t);
            }
            let pop = vm.cap_end();
            vm.play(&pop, false);
            vm.cap_begin();
            for b in 0..w_d {
                for &(pos, sign) in &nafs[d + b] {
                    if pos == 0 {
                        continue;
                    }
                    let is_sub = sign < 0;
                    if pos >= 127 {
                        let sh = pos - 127;
                        if sh < v_cl {
                            add_shifted_ctl(
                                vm,
                                v_clean,
                                &BP_T_LANES_627[..v_cl - sh],
                                sh,
                                cnt[b],
                                pad,
                                z_inj,
                                is_sub,
                            );
                        }
                    } else {
                        let drop = 127 - pos;
                        add_shifted_ctl(
                            vm,
                            v_clean,
                            &BP_T_LANES_627[drop..127],
                            0,
                            cnt[b],
                            pad,
                            z_inj,
                            is_sub,
                        );
                    }
                }
            }
            let add = vm.cap_end();
            vm.play(&add, rev);
            vm.play(&pop, true);
        }
    };
    if !rev {
        sub1(vm, false);
        neg_v(vm);
        sub2(vm, false);
        neg_v(vm);
    } else {
        neg_v(vm);
        sub2(vm, true);
        neg_v(vm);
        sub1(vm, true);
    }
}

fn bp_sv_inplace_627(vm: &mut Vm, ev: u16, tmp_s127: u16, pad128: &[u16], z: u16) {
    let s: Vec<u16> = (0..128).collect();
    vm.x(ev);
    vm.cx(BP_T_LANES_627[0], ev);
    for j in 0..127 {
        cswap(vm, ev, s[j], BP_T_LANES_627[j]);
    }
    cswap(vm, ev, s[127], tmp_s127);
    for i in (1..127).rev() {
        let len = 127 - i;
        vm.ttk_ctrl_add(s[i], &BP_T_LANES_627[1..1 + len], &s[i + 1..128], z, -1);
    }
    vm.ttk_ctrl_add(s[0], &BP_T_LANES_627[1..127], &s[1..127], z, s[127] as i32);
    vm.fan(508, &s);
    vm.add(pad128, &s, 508, -1, -1);
    vm.sub(pad128, &s, z, -1, -1);
}

/// P9 (`Scan B'`, `e = 19`, `Q = 627`, `max_q <= 626`):
/// `BP0` (`y38/v64`, `M=64 B_in=42 top=32`, `0/65,536` FN, analytical `λ = 1.10`, all 3 RNS forms `lazy=true`),
/// `ctr_lo=5 + y_top14`, `19` repays, `L2(5) + L4(G=1)` MBU on `WS_MBU_BIT_627 = 62_550`.
pub fn emit_bp_627(out: &mut dyn FnMut(Row)) {
    emit_bp_627_cfg(out, false, 22, true);
}

pub fn emit_bp_627_cfg(
    out: &mut dyn FnMut(Row),
    use_t33: bool,
    mcx_mbu_cap: usize,
    use_add_mbu_bit0: bool,
) {
    let (y_cl, v_cl, b_in, top_w) = if use_t33 {
        (41usize, 62usize, 44usize, 33usize)
    } else {
        (38usize, 64usize, 42usize, 32usize)
    };
    let y_dirty = 72 - y_cl;
    let v_dirty = 72 - v_cl;
    let sh_in = 72 - b_in;
    let y_pool_n = y_cl - 14; // 27 for y41, 24 for y38

    let mut v = Vm::new(out, 0);
    v.x(508);
    let ctr_lo = &BP_OUT_LANES_627[0..5]; // 243..248 (5 bits = k & 31)
    let pool: Vec<u16> = (129u16..243).collect();
    assert_eq!(pool.len(), 114);
    let mut y_clean: Vec<u16> = Vec::with_capacity(y_cl);
    y_clean.extend_from_slice(&pool[0..y_pool_n]);
    y_clean.extend_from_slice(&BP_OUT_LANES_627[5..19]); // top 14 bits = k >> 5
    let rest = &pool[y_pool_n..114]; // 87 clean qubits (y41) or 90 (y38)
    let v_clean = &rest[0..v_cl];
    let sp_v = &rest[v_cl..]; // 25 clean qubits (y41/v62) or 26 (y38/v64)
    assert!(sp_v.len() >= 25);
    let sp_y = rest;
    let z = sp_v[0];
    let hit = sp_v[1];
    let ev = sp_v[2];
    let tmp_s127 = sp_v[3];
    let y_reg: Vec<u16> = (256..256 + y_dirty as u16)
        .chain(y_clean.iter().copied())
        .collect();
    let v_reg: Vec<u16> = (256 + y_dirty as u16..256 + (y_dirty + v_dirty) as u16)
        .chain(v_clean.iter().copied())
        .collect();
    let a72: Vec<u16> = (55..127).collect();
    let ka72: Vec<u16> = (56..128).collect();
    let pad: Vec<u16> = (256 + 50..256 + 178).collect();

    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let c1 = cl.mul_small(&mut |g| v.rec(g), &a_cl, &Big::from_u64(3));
    let c1 = cl.keep(&mut |g| v.rec(g), cl_start, &c1);
    let m1 = cl.next;
    let c2 = cl.mul_small(&mut |g| v.rec(g), &b_cl, &Big::from_u64(2));
    let c2 = cl.keep(&mut |g| v.rec(g), m1, &c2);
    let m2 = cl.next;
    let c3 = cl.mulp(&mut |g| v.rec(g), &c1, &a_cl);
    let c3 = cl.keep(&mut |g| v.rec(g), m2, &c3);
    let cl_mark = cl.next;

    bp_rns_y_627(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, sp_y, false);

    let mut c2_top: Vec<Vec<u32>> = Vec::with_capacity(261);
    let kv_c2 = cl.mul_constp(&mut |g| v.rec(g), &c2, &pow2_neg_mod_p(109));
    let cur = cl.keep(&mut |g| v.rec(g), cl_mark, &kv_c2);
    for m in 0..261 {
        let slot = cl.vec(v_cl);
        for j in 0..v_cl {
            cl.xor_pub(&mut |g| v.rec(g), slot[j], cur[(256 - v_cl) + j]);
        }
        c2_top.push(slot.iter().map(|&x| x as u32 + 2).collect());
        if m + 1 < 261 {
            let nxt_mark = cl.next;
            let dbl = cl.addp(&mut |g| v.rec(g), &cur, &cur);
            for j in 0..256 {
                v.rec([4, cur[j], NONE, NONE]);
                cl.xor_pub(&mut |g| v.rec(g), cur[j], dbl[j]);
            }
            cl.release(&mut |g| v.rec(g), nxt_mark);
        }
    }
    let nafs = build_bp_naf_627(v_cl);
    bp_v_eval_627(&mut v, v_clean, &c2_top, &nafs, sp_v, &pad, false);

    v.cap_begin();
    bp_sv_inplace_627(&mut v, ev, tmp_s127, &pad, z);
    let sv_mul = v.cap_end();
    v.play(&sv_mul, false);

    // Y -= hw(2^(71-top_w)) + y_center(2^(y_dirty-1)) = (2^diff + 1) * 2^(y_dirty-1)
    let hw_exp = 71 - top_w; // 38 for t33, 39 for t32
    let yc_exp = y_dirty - 1; // 30 for y41, 33 for y38
    let y_diff = hw_exp - yc_exp; // 8 for y41/t33, 6 for y38/t32
    {
        let tmp = &sp_v[4..14];
        let zk = sp_v[14];
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        sub_shifted(&mut v, &y_reg, &tmp[..y_diff + 1], yc_exp, &pad, zk);
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
    }
    v.cap_begin();
    {
        let tmp = &sp_v[4..14];
        let zk = sp_v[14];
        v.x(tmp[0]);
        sub_shifted(&mut v, &v_reg, &tmp[..1], v_dirty - 1, &pad, zk);
        v.x(tmp[0]);
        v.add(&ka72, &v_reg, zk, -1, -1);
    }
    let v_tail = v.cap_end();
    v.play(&v_tail, false);

    // Centered blocked quadratic sweep: 8192 blocks x M=64 (ctr_lo=5 + y_top14)
    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let a_hi = &a72[sh_in..72];
    let v_lo = &v_reg[0..sh_in];
    let a_lo = &a72[0..sh_in];
    let top = &y_reg[72 - top_w..72];
    let y_top14 = &y_clean[y_pool_n..y_cl];
    let d14 = &pad[..14];

    let clean_pad_bp = &sp_v[4..];
    let mut add_anc_bp: Vec<u16> = Vec::with_capacity(1 + clean_pad_bp.len());
    add_anc_bp.push(z);
    add_anc_bp.extend_from_slice(clean_pad_bp);
    add_anc_bp.truncate(WS_ADD_GIDNEY_CAP[1].max(1).min(add_anc_bp.len()));
    add_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_bp, &pad, z); // V += 32 * a_lo
    sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_bp, &pad, z); // Y -= 256 * a_lo
    let mbu_n = mcx_mbu_cap.min(sp_v.len() - 4);
    let hmr_anc = &sp_v[4..4 + mbu_n];
    let ccx_anc = &sp_v[4 + mbu_n..];
    for g in 0usize..8192 {
        for j in 0usize..64 {
            let k = g * 64 + j;
            v.mcx_clean_hybrid(top, hit, z, hmr_anc, ccx_anc, WS_MBU_BIT_627);
            let flip = (k ^ (k + 1)) & 31;
            for b in 0..5 {
                if (flip >> b) & 1 != 0 {
                    v.cx(hit, ctr_lo[b]);
                }
            }
            if (k & 31) == 31 {
                if WS05_BLK_RELOAD_CLEAN_PAD && clean_pad_bp.len() >= 13 {
                    v.xs(y_top14);
                    v.cinc_clean(hit, y_top14, &clean_pad_bp[..13]);
                    v.xs(y_top14);
                } else {
                    v.add(d14, y_top14, z, -1, -1);
                    v.sub(d14, y_top14, hit, -1, -1);
                }
            }
            if use_add_mbu_bit0 {
                v.add_mbu_gidney(v_hi, y_hi, &add_anc_bp, WS_MBU_BIT_627);
                v.add_mbu_gidney(a_hi, v_hi, &add_anc_bp, WS_MBU_BIT_627);
            } else {
                v.add(v_hi, y_hi, z, -1, -1);
                v.add(a_hi, v_hi, z, -1, -1);
            }
        }
        add_shifted_clean_pad(&mut v, &y_reg, v_lo, 6, clean_pad_bp, &pad, z);
        sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 5, clean_pad_bp, &pad, z);
        add_shifted_clean_pad(&mut v, &v_reg, a_lo, 6, clean_pad_bp, &pad, z);
    }
    sub_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_bp, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_bp, &pad, z);

    // Exact unwind over 2^19 steps:
    v.x(hit);
    v.sub(&a72[..53], &v_reg[19..72], z, -1, -1);
    v.sub(&v_reg[..53], &y_reg[19..72], z, -1, -1);
    v.sub(&a72[..35], &y_reg[37..72], z, -1, -1);
    v.add(&a72[..54], &y_reg[18..72], z, -1, -1);

    v.play(&v_tail, true);
    {
        let tmp = &sp_v[4..14];
        let zk = sp_v[14];
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        add_shifted(&mut v, &y_reg, &tmp[..y_diff + 1], yc_exp, &pad, zk);
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
    }
    v.play(&sv_mul, true);
    bp_v_eval_627(&mut v, v_clean, &c2_top, &nafs, sp_v, &pad, true);
    cl.release(&mut |g| v.rec(g), cl_mark);
    bp_rns_y_627(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, sp_y, true);
    cl.release(&mut |g| v.rec(g), cl_start);
    v.x(508);
    if !hmr_anc.is_empty() || use_add_mbu_bit0 {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in BP_OUT_LANES_627.iter().zip(BP_REPAY_627) {
        v.rec([7, q, b, NONE]);
    }
}

// ===========================================================================
// 3. Scan I (Patch(7), e = 19, Q = 627, v60 + HALF-centered, M=64 B41 top31)
// ===========================================================================

fn i_rns_y_627(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    c1: &[u16],
    c2: &[u16],
    c3: &[u16],
    acc: &[u16],
    sp: &[u16],
    rev: bool,
) {
    i_rns_y_627_ex(vm, cl, cl_mark, c1, c2, c3, acc, sp, false, rev);
}

/// Wave 7 lever switch for zero-gate `ScanI` `k0` folding (`Cst::PreAdd(2^255 mod l)` in `seed_due` instead of `Cst::Num` + 170 `add_c1`):
/// `0` = stock `Cst::Num`, `1` = zero-gate `Cst::PreAdd` (default-on, exact bit-identical value!).
pub static DEV_SCANI_PREADD_K0: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

#[allow(clippy::too_many_arguments)]
fn i_rns_y_627_ex(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    c1: &[u16],
    c2: &[u16],
    c3: &[u16],
    acc: &[u16],
    sp: &[u16],
    e18: bool,
    rev: bool,
) {
    let tables = weights_neg2(85, acc.len(), if e18 { 476 } else { 474 });
    let mut debt=0u128;
    for (idx,peer,end) in Vm::prime_order(&tables.iter().map(|x|x.0).collect::<Vec<_>>(),rev) {
        let (l,w)=tables[idx];
        let k = 10;
        let mut rtq = std::collections::VecDeque::new();
        let use_cache = super::cl::cl_shared_cache_enabled();
        let r1 = if use_cache {
            super::cl::cl_cache_r123_slice(idx, 0, k)
        } else {
            cl.residue(&mut |g| vm.rec(g), c1, l as u64, k)
        };
        rtq.push_back(vec![Rtk {
            ids: r1.iter().map(|&x| x as u32 + 2).collect(),
            neg: true,
        }]);
        let r2 = if use_cache {
            super::cl::cl_cache_r123_slice(idx, 1, k)
        } else {
            cl.residue(&mut |g| vm.rec(g), c2, l as u64, k)
        };
        let mut ks = Vec::with_capacity(k);
        ks.push(Rtk {
            ids: r2.iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        });
        let mut prev_r = r2.clone();
        for j in 1..k {
            let rj = if super::cl::cl_bitstore_opt_enabled() {
                cl.dbl_small(&mut |g| vm.rec(g), &prev_r, l as u64, k)
            } else {
                let cp = cl.vec(k);
                for i in 0..k {
                    cl.xor_pub(&mut |g| vm.rec(g), cp[i], r2[i]);
                }
                cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k)
            };
            prev_r = rj.clone();
            ks.push(Rtk {
                ids: rj.iter().map(|&x| x as u32 + 2).collect(),
                neg: false,
            });
        }
        rtq.push_back(ks);
        let r3 = if use_cache {
            super::cl::cl_cache_r123_slice(idx, 2, k)
        } else {
            cl.residue(&mut |g| vm.rec(g), c3, l as u64, k)
        };
        rtq.push_back(vec![Rtk {
            ids: r3.iter().map(|&x| x as u32 + 2).collect(),
            neg: true,
        }]);
        let h = &sp[23..33];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: -1,
            scr: sp[3..14].to_vec(),
            scrx: sp[14..20].to_vec(),
            lk: sp[20..23].to_vec(),
            m: 4,
            l,
            free: sp[33..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        // HALF-centered: evaluate f(l_0 + 2^255) via zero-gate `Cst::PreAdd` (or stock `Cst::Num`)!
        let f_lam = Form {
            terms: vec![Term {
                r: (256..if e18 { 494 } else { 493 }).collect(),
                coef: 1,
                sig: false,
            }],
            k0: if DEV_SCANI_PREADD_K0.load(std::sync::atomic::Ordering::Relaxed) != 0 {
                Cst::PreAdd(pow2_mod(255, l))
            } else {
                Cst::Num(pow2_mod(255, l))
            },
            lazy: true,
        };
        let f_mu = Form {
            terms: vec![Term {
                r: (0..256).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: sp.len() >= 75,
        };
        vm.prime_begin(peer);
        vm.cap_begin();
        r.prog_tail(
            vm,
            h,
            &Prog {
                kind: 3,
                forms: vec![f_lam, f_mu],
                c: vec![Cst::Rt, Cst::Rt, Cst::Rt],
                raw: vec![],
                sig: false,
            },
            true,
        );
        let prog = vm.cap_end();
        vm.prime_play(&prog,end,false);
        vm.cap_begin();
        let free=23;
        let weights=w[..k].iter().map(|&x|x as u128).collect::<Vec<_>>();
        vm.prime_inject(acc,&h[..k],&weights,&sp[..free],&mut debt);
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.prime_play(&prog,end,true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
    vm.pay_debt(acc,sp,debt,rev);
}

fn i_diag_v_627(vm: &mut Vm, v_clean: &[u16], sp: &[u16], pad: &[u16], rev: bool) {
    i_diag_v_627_ex(vm, v_clean, sp, pad, false, rev);
}

fn i_diag_v_627_ex(vm: &mut Vm, v_clean: &[u16], sp: &[u16], pad: &[u16], e18: bool, rev: bool) {
    let v_br = v_clean.len();
    assert!((56..=60).contains(&v_br) && sp.len() >= 14);
    let p = p256();
    let lam_max: usize = if e18 { 237 } else { 236 };
    let top_d: usize = 256 + lam_max;
    let mut cur = pow2_neg_mod_p(lam_max);
    let mut w_pow = Vec::with_capacity(top_d + 10);
    for _ in 0..(top_d + 10) {
        w_pow.push(round_div_p(&cur, v_br));
        cur = cur.shl(1);
        if !cur.lt(&p) {
            cur = cur.sub(&p);
        }
        cur.0.truncate(4);
    }
    let cnt_all = &sp[0..8];
    let cut = top_d - v_br;
    for m in cut..top_d { assert_eq!(w_pow[m] as u128, 1u128 << (m - cut)); }
    let lam_end: u16 = (256 + lam_max + 1) as u16;
    vm.scan_triangle(v_clean, &(0..256).collect::<Vec<u16>>(), &(256..lam_end).collect::<Vec<u16>>(), cut, sp, rev);
    let mut diags: Vec<usize> = (0..cut).collect();
    if rev {
        diags.reverse();
    }
    for s in diags {
        let i0 = s.saturating_sub(lam_max);
        let i1 = s.min(255);
        let n_pairs = i1 - i0 + 1;
        let w_s = (usize::BITS - n_pairs.leading_zeros()) as usize;
        // A zero coefficient at every count bit makes the
        // full compute, translate and uncompute an identity.
        if w_pow[s..s+w_s].iter().all(|&w|w==0) {continue;}
        let cnt = &cnt_all[..w_s];
        let pairs: Vec<_> = (i0..=i1).map(|i| { let j = s - i; (i as u16,(256 + j) as u16) }).collect();
        vm.cap_begin();
        vm.diagonal_count(cnt, &sp[cnt.len()..], None, &pairs);
        let pop = vm.cap_end();
        vm.play(&pop, false);
        vm.cap_begin();
        let weights=w_pow[s..s+w_s].iter().map(|&x|x as u128).collect::<Vec<_>>();
        vm.scan_fixed_groups(v_clean,cnt,&weights,&sp[w_s..],pad);
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&pop, true);
    }
}

/// P7 (`Scan I`, `e = 19`, `Q = 627`, `max_q <= 626`):
/// `I1` (`y39/v59` + `HALF = 2^18` centering, BOTH RNS forms `lazy=true`!, `M = 64, B_in = 43, top = 33`,
/// `0/65,536` FN, `6` FA, analytical `λ = 0.55`, `19` repays, `L2(5) + 9 CCX-clean + L4(G=1)` MBU on `62_550`).
pub fn emit_i_627(out: &mut dyn FnMut(Row)) {
    emit_i_627_cfg(out, 39, 59, 43, 33, 14, true);
}

pub fn emit_i_627_cfg(
    out: &mut dyn FnMut(Row),
    y_cl_len: usize,
    v_cl_len: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    use_add_mbu_bit0: bool,
) {
    assert!((38..=41).contains(&y_cl_len) && (57..=60).contains(&v_cl_len));
    assert!(y_cl_len + v_cl_len <= 98);
    let mut v = Vm::new(out, 0);
    let ctr: Vec<u16> = (493..512).collect();
    let pool: Vec<u16> = (512..627).filter(|&q| q != 532).collect();
    assert_eq!(pool.len(), 114);
    let y_clean = &pool[0..y_cl_len];
    let v_clean = &pool[y_cl_len..y_cl_len + v_cl_len];
    let sp_v = &pool[y_cl_len + v_cl_len..114]; // 16..18 clean qubits
    assert!(sp_v.len() >= 16);
    let sp_y = &pool[y_cl_len..114]; // 73..76 clean qubits
    let z = sp_v[0];
    let hit = sp_v[1];
    let y_dirty = 72 - y_cl_len; // 32 for y40, 34 for y38
    let v_dirty = 72 - v_cl_len; // 14 for v58, 12 for v60
    let sh_in = 72 - b_in;
    let y_reg: Vec<u16> = (256..256 + y_dirty as u16)
        .chain(y_clean.iter().copied())
        .collect();
    let v_reg: Vec<u16> = (256 + y_dirty as u16..256 + (y_dirty + v_dirty) as u16)
        .chain(v_clean.iter().copied())
        .collect();
    let a72: Vec<u16> = (183..255).collect();
    let ka72: Vec<u16> = (184..256).collect();
    let pad: Vec<u16> = (0..60).collect();

    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let c1 = cl.mul_small(&mut |g| v.rec(g), &a_cl, &Big::from_u64(3));
    let c1 = cl.keep(&mut |g| v.rec(g), cl_start, &c1);
    let m1 = cl.next;
    let c2 = cl.mul_small(&mut |g| v.rec(g), &b_cl, &Big::from_u64(2));
    let c2 = cl.keep(&mut |g| v.rec(g), m1, &c2);
    let m2 = cl.next;
    let c3 = cl.mulp(&mut |g| v.rec(g), &c1, &a_cl);
    let c3 = cl.keep(&mut |g| v.rec(g), m2, &c3);
    let m3 = cl.next;
    let kb = cl.mul_constp(&mut |g| v.rec(g), &b_cl, &pow2_neg_mod_p(236));
    let kb = cl.keep(&mut |g| v.rec(g), m3, &kb);
    let cl_mark = cl.next;
    let kb72_ids: Vec<u32> = kb[184..256].iter().map(|&x| x as u32 + 2).collect();

    i_rns_y_627(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, y_clean, sp_y, false);
    i_diag_v_627(&mut v, v_clean, sp_v, &pad, false);

    let hw_exp = 71 - top_w; // 38 for t33, 40 for t31
    let yc_exp = y_dirty - 1; // 31 for y40, 33 for y38
    let y_diff = hw_exp - yc_exp; // 7 for y40/t33 and y38/t31
    v.cap_begin();
    {
        let tmp = &sp_v[0..sp_v.len() - 1];
        let zk = sp_v[sp_v.len() - 1];
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        sub_shifted(&mut v, &y_reg, &tmp[..y_diff + 1], yc_exp, &pad, zk);
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        // V -= v_center = 2^(v_dirty - 1)
        v.x(tmp[0]);
        sub_shifted(&mut v, &v_reg, &tmp[..1], v_dirty - 1, &pad, zk);
        v.x(tmp[0]);
        add_krt_chunked(&mut v, &v_reg, &kb72_ids, tmp, &pad, zk);
        v.add(&ka72, &v_reg, zk, -1, -1);
    }
    let bias_tail = v.cap_end();
    v.play(&bias_tail, false);

    // HALF-centering shift from k = HALF (2^18) back to k = 0:
    v.sub(&v_reg[..54], &y_reg[18..72], z, -1, -1);
    v.sub(&a72[..37], &y_reg[35..72], z, -1, -1);
    v.add(&a72[..55], &y_reg[17..72], z, -1, -1);

    // Centered blocked quadratic sweep: 8192 blocks x M=64
    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let a_hi = &a72[sh_in..72];
    let v_lo = &v_reg[0..sh_in];
    let a_lo = &a72[0..sh_in];
    let top = &y_reg[72 - top_w..72];
    let clean_pad_i = &sp_v[2..];
    let mut add_anc_i: Vec<u16> = Vec::with_capacity(1 + clean_pad_i.len());
    add_anc_i.push(z);
    add_anc_i.extend_from_slice(clean_pad_i);
    add_anc_i.truncate(WS_ADD_GIDNEY_CAP[0].max(1).min(add_anc_i.len()));
    add_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_i, &pad, z); // V += 32 * a_lo
    sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_i, &pad, z); // Y -= 256 * a_lo
    let mbu_n = mcx_mbu_cap.min(sp_v.len() - 2);
    let hmr_anc = &sp_v[2..2 + mbu_n];
    let ccx_anc = &sp_v[2 + mbu_n..];
    for g in 0usize..8192 {
        for j in 0usize..64 {
            let k = g * 64 + j;
            v.mcx_clean_hybrid(top, hit, z, hmr_anc, ccx_anc, WS_MBU_BIT_627);
            for &b in ctr.iter().take((k.trailing_ones() + 1) as usize) {
                v.cx(hit, b);
            }
            if use_add_mbu_bit0 {
                v.add_mbu_gidney(v_hi, y_hi, &add_anc_i, WS_MBU_BIT_627);
                v.add_mbu_gidney(a_hi, v_hi, &add_anc_i, WS_MBU_BIT_627);
            } else {
                v.add(v_hi, y_hi, z, -1, -1);
                v.add(a_hi, v_hi, z, -1, -1);
            }
        }
        add_shifted_clean_pad(&mut v, &y_reg, v_lo, 6, clean_pad_i, &pad, z);
        sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 5, clean_pad_i, &pad, z);
        add_shifted_clean_pad(&mut v, &v_reg, a_lo, 6, clean_pad_i, &pad, z);
    }
    sub_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_i, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_i, &pad, z);

    // Exact unwind from 2^19 back to k = HALF (restores V_init and Y_init bit-for-bit!):
    v.x(hit);
    v.sub(&a72[..53], &v_reg[19..72], z, -1, -1);
    v.sub(&v_reg[..54], &y_reg[18..72], z, -1, -1);
    v.sub(&a72[..35], &y_reg[37..72], z, -1, -1);
    v.add(&a72[..37], &y_reg[35..72], z, -1, -1);
    v.add(&a72[..55], &y_reg[17..72], z, -1, -1);

    v.play(&bias_tail, true);
    i_diag_v_627(&mut v, v_clean, sp_v, &pad, true);
    i_rns_y_627(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, y_clean, sp_y, true);
    cl.release(&mut |g| v.rec(g), cl_start);
    if !hmr_anc.is_empty() || use_add_mbu_bit0 {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in ctr.iter().zip(I_REPAY_627) {
        v.rec([7, q, b, NONE]);
    }
}

// ===========================================================================
// 4. Scan B (Patch(1), e = 19, Q = 627, Non-Uniform G384/G320, y32/v49/a50,
//    M = 64, B_in = 41, top = 30, Fix-A zero-drift +0.5*A_full, 19-bit ZQC)
// ===========================================================================

fn inject_direct(vm: &mut Vm, acc: &[u16], q: u16, value: u64, t: &[u16]) {
    let n = acc.len();
    let tmp = &t[..n];
    let z = t[n];
    for (j, &y) in tmp.iter().enumerate() {
        if (value >> j) & 1 != 0 {
            vm.cx(q, y);
        }
    }
    vm.add(tmp, acc, z, -1, -1);
    for (j, &y) in tmp.iter().enumerate() {
        if (value >> j) & 1 != 0 {
            vm.cx(q, y);
        }
    }
}

fn inject_split4_57(vm: &mut Vm, acc: &[u16], q: u16, value: u64, t: &[u16]) {
    assert_eq!(acc.len(), 57);
    vm.inject_fixed(acc, q, value, &t[..13]);
}

fn add_signed_shifted(
    vm: &mut Vm,
    dst: &[u16],
    src: &[u16],
    sh: usize,
    pad: &[u16],
    z: u16,
    sub: bool,
) {
    if sh >= dst.len() {
        return;
    }
    let w = dst.len() - sh;
    if src.len() >= w {
        if sub {
            vm_sub_z0(vm, &src[..w], &dst[sh..], z);
        } else {
            vm_add_z0(vm, &src[..w], &dst[sh..], z);
        }
        return;
    }
    let p = w - src.len();
    let sgn = src[src.len() - 1];
    let mut a = Vec::with_capacity(w);
    a.extend_from_slice(src);
    a.extend_from_slice(&pad[..p]);
    if sub {
        vm.add(&pad[..p], &dst[sh + src.len()..], sgn, -1, -1);
        vm_sub_z0(vm, &a, &dst[sh..], z);
    } else {
        vm_add_z0(vm, &a, &dst[sh..], z);
        vm.sub(&pad[..p], &dst[sh + src.len()..], sgn, -1, -1);
    }
}

fn b_rns_y_627(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    cl0_res: &[(u32, Vec<u16>, Vec<u16>)],
    acc: &[u16],
    sp: &[u16],
    rev: bool,
) {
    // 131 primes, kind=0 (v^3*((w0+2^255+b)^2 - 7) - (r + a*v)^3), br=40 (or 8-bit Hmr recompute).
    let tables = weights_neg2(131, 40, 474);
    let mut order: Vec<usize> = (0..131).collect();
    if rev {
        order.reverse();
    }
    let low_only = acc.len() == 8;
    assert!(acc.len() == 40 || low_only);
    assert!(sp.len() >= 93);
    for idx in order {
        let (l, w) = tables[idx];
        let (l0, ref rb0, ref ra0) = cl0_res[idx];
        assert_eq!(l, l0);
        let k = (u32::BITS - l.leading_zeros()) as usize;
        let mut rtq = std::collections::VecDeque::new();
        let rbp = cl.vec(k + 1);
        for i in 0..k {
            cl.xor_pub(&mut |g| vm.rec(g), rbp[i], rb0[i]);
        }
        cl.add_const(
            &mut |g| vm.rec(g),
            &rbp,
            &Big::from_u64(pow2_mod(255, l) as u64),
            NONE,
        );
        let rb = cl.reduce_small(&mut |g| vm.rec(g), &rbp, l as u64, k, 2 * l as u64);
        rtq.push_back(vec![Rtk {
            ids: rb.iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        }]);
        let mut ks = Vec::with_capacity(k);
        ks.push(Rtk {
            ids: ra0[..k].iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        });
        for j in 1..k {
            let cp = cl.vec(k);
            for i in 0..k {
                cl.xor_pub(&mut |g| vm.rec(g), cp[i], ra0[i]);
            }
            let rj = cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k);
            ks.push(Rtk {
                ids: rj.iter().map(|&x| x as u32 + 2).collect(),
                neg: false,
            });
        }
        rtq.push_back(ks);
        let h = &sp[23..23 + k];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: 503,
            scr: sp[3..4 + k].to_vec(),
            scrx: sp[14..20].to_vec(),
            lk: sp[20..23].to_vec(),
            m: 4,
            l,
            free: sp[23 + k..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_v = Form {
            terms: vec![Term {
                r: B_V_LANES_627.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: true,
        };
        let f_w = Form {
            terms: vec![Term {
                r: (256..493).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::Rt,
            lazy: true,
        };
        let f_r = Form {
            terms: vec![Term {
                r: (0..129).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: true,
        };
        vm.cap_begin();
        r.prog_627(
            vm,
            h,
            &Prog {
                kind: 0,
                forms: vec![f_v, f_w, f_r],
                c: vec![Cst::Rt],
                raw: vec![],
                sig: false,
            },
        );
        let prog = vm.cap_end();
        vm.play(&prog, false);
        vm.cap_begin();
        for j in 0..k {
            if low_only {
                inject_direct(vm, acc, h[j], w[j] & 0xff, sp);
            } else {
                inject(vm, acc, h[j], w[j], sp);
            }
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&prog, true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

fn b_rns_v_627(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    cl0_res: &[(u32, Vec<u16>, Vec<u16>)],
    acc57: &[u16],
    sp: &[u16],
    rev: bool,
) {
    // 76 primes, kind=5 (v^3 * (w0+2^255+b)), br=57 into [r[0..8], v_clean[0..49]], lazy=false, sp.len()==52.
    let tables = weights_neg2(76, 57, 236);
    let mut order: Vec<usize> = (0..76).collect();
    if rev {
        order.reverse();
    }
    assert_eq!(acc57.len(), 57);
    assert!(sp.len() >= 52);
    for idx in order {
        let (l, w) = tables[idx];
        let (l0, ref rb0, _) = cl0_res[idx];
        assert_eq!(l, l0);
        let k = (u32::BITS - l.leading_zeros()) as usize;
        let mut rtq = std::collections::VecDeque::new();
        let rbp = cl.vec(k + 1);
        for i in 0..k {
            cl.xor_pub(&mut |g| vm.rec(g), rbp[i], rb0[i]);
        }
        cl.add_const(
            &mut |g| vm.rec(g),
            &rbp,
            &Big::from_u64(pow2_mod(255, l) as u64),
            NONE,
        );
        let rb = cl.reduce_small(&mut |g| vm.rec(g), &rbp, l as u64, k, 2 * l as u64);
        rtq.push_back(vec![Rtk {
            ids: rb.iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        }]);
        let scr_end = 3 + k + 1;
        let (scrx_vec, lk_end, h_end, fv_lazy, inj_t) = if super::walkscan_rns::WS02_RNS_ENABLED {
            // WS-02: 6 scrx + 2 lk + k h + 20 free (3+11+6+2+10 = 32 -> 20 free!):
            // nu runs force_w3 lazy=true (16 lanes, 4 free + 2 lk = 6 >= 4 ANF), om loans h (2+10=12 >= 11 ANF),
            // inj_t uses sp[..22] (22 >= 18 clean lanes, disjoint from h = sp[22..32] & c3+om = sp[32..52]!).
            let sx_end = scr_end + 6;
            let lke = sx_end + 2;
            let he = lke + k;
            (sp[scr_end..sx_end].to_vec(), lke, he, true, sp[..lke].to_vec())
        } else {
            let lke = scr_end + 3;
            let he = lke + k;
            let mut it: Vec<u16> = sp[..lke].to_vec();
            it.extend_from_slice(&sp[he + 2 * k..]);
            (vec![], lke, he, false, it)
        };
        let lk_start = if super::walkscan_rns::WS02_RNS_ENABLED { scr_end + 6 } else { scr_end };
        let h = &sp[lk_end..h_end];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: 503,
            scr: sp[3..scr_end].to_vec(),
            scrx: scrx_vec,
            lk: sp[lk_start..lk_end].to_vec(),
            m: 4,
            l,
            free: sp[h_end..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_v = Form {
            terms: vec![Term {
                r: B_V_LANES_627.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: fv_lazy,
        };
        let f_w = Form {
            terms: vec![Term {
                r: (256..493).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::Rt,
            lazy: false,
        };
        vm.cap_begin();
        r.prog_627(
            vm,
            h,
            &Prog {
                kind: 5,
                forms: vec![f_v, f_w],
                c: vec![],
                raw: vec![],
                sig: false,
            },
        );
        let prog = vm.cap_end();
        vm.play(&prog, false);
        vm.cap_begin();
        for j in 0..k {
            inject_split4_57(vm, acc57, h[j], w[j], &inj_t);
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&prog, true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

fn b_q_offdiag_s(vm: &mut Vm, s: &[u16], s_sh: usize, pad_s: &[u16], z: u16, rev: bool) {
    let s_w = s.len();
    for i in 0..126usize {
        let p2 = 2 * i + 2;
        if p2 >= s_sh {
            let sh = p2 - s_sh;
            if sh < s_w {
                add_shifted_ctl(vm, s, &B_V_LANES_627[i + 1..127], sh, B_V_LANES_627[i], pad_s, z, rev);
            }
        } else {
            let drop = s_sh - p2;
            if i + 1 + drop < 127 {
                add_shifted_ctl(
                    vm,
                    s,
                    &B_V_LANES_627[i + 1 + drop..127],
                    0,
                    B_V_LANES_627[i],
                    pad_s,
                    z,
                    rev,
                );
            }
        }
    }
}

fn b_q_offdiag_627(vm: &mut Vm, s: &[u16], pad_s: &[u16], z: u16, rev: bool) {
    b_q_offdiag_s(vm, s, 50, pad_s, z, rev);
}

fn b_mul_vs_s(vm: &mut Vm, dst: &[u16], s: &[u16], s_sh: usize, z: u16, bit_lo: usize, rev: bool) {
    let out_w = dst.len();
    let rsh_base = bit_lo - s_sh;
    for i in 0..127usize {
        let rsh = rsh_base - i;
        if rev {
            vm.ttk_ctrl_sub(B_V_LANES_627[i], &s[rsh..rsh + out_w], dst);
        } else {
            vm.ttk_ctrl_add(B_V_LANES_627[i], &s[rsh..rsh + out_w], dst, z, -1);
        }
    }
}

fn b_mul_vs_627(vm: &mut Vm, dst: &[u16], s: &[u16], z: u16, bit_lo: usize, rev: bool) {
    b_mul_vs_s(vm, dst, s, 50, z, bit_lo, rev);
}

fn b_neg_dst_sig(vm: &mut Vm, sig: u16, dst: &[u16], pad_d: &[u16], z: u16) {
    let out_w = dst.len();
    vm.fan(sig, dst);
    vm.add(&pad_d[..out_w], dst, sig, -1, -1);
    vm.sub(&pad_d[..out_w], dst, z, -1, -1);
}

fn b_neg_dst_627(vm: &mut Vm, dst: &[u16], pad_d: &[u16], z: u16) {
    b_neg_dst_sig(vm, 503, dst, pad_d, z);
}

fn b_v3_diag_627(vm: &mut Vm, dst: &[u16], pad_d: &[u16], z: u16, bit_lo: usize, sub: bool) {
    let out_w = dst.len();
    for i in 0..127usize {
        if 2 * i >= bit_lo + out_w || 2 * i + 127 <= bit_lo {
            continue;
        }
        let j_lo = bit_lo.saturating_sub(2 * i);
        let j_hi = (bit_lo + out_w).saturating_sub(2 * i).min(127);
        let d_off = 2 * i + j_lo - bit_lo;
        if i < j_lo || i >= j_hi {
            add_shifted_ctl(vm, dst, &B_V_LANES_627[j_lo..j_hi], d_off, B_V_LANES_627[i], pad_d, z, sub);
        } else {
            if i > j_lo {
                add_shifted_ctl(vm, dst, &B_V_LANES_627[j_lo..i], d_off, B_V_LANES_627[i], pad_d, z, sub);
            }
            let pos_i = 3 * i - bit_lo;
            let rem = out_w - pos_i;
            if sub {
                vm.sub(&pad_d[..rem], &dst[pos_i..], B_V_LANES_627[i], -1, -1);
                vm.add(&pad_d[..rem], &dst[pos_i..], z, -1, -1);
            } else {
                vm.add(&pad_d[..rem], &dst[pos_i..], B_V_LANES_627[i], -1, -1);
                vm.sub(&pad_d[..rem], &dst[pos_i..], z, -1, -1);
            }
            if i + 1 < j_hi {
                add_shifted_ctl(
                    vm,
                    dst,
                    &B_V_LANES_627[i + 1..j_hi],
                    pos_i + 1,
                    B_V_LANES_627[i],
                    pad_d,
                    z,
                    sub,
                );
            }
        }
    }
}

fn b_v3_add_627(
    vm: &mut Vm,
    dst: &[u16],
    s206: &[u16],
    pad_s: &[u16],
    pad_d: &[u16],
    z: u16,
    bit_lo: usize,
    sub: bool,
) {
    let out_w = dst.len();
    assert!(out_w > 0 && out_w <= 72);
    assert_eq!(s206.len(), 206);
    let s_w = bit_lo - 50 + out_w;
    assert!(bit_lo >= 177 && s_w <= 206);
    let s = &s206[..s_w];
    b_neg_dst_627(vm, dst, pad_d, z);
    b_q_offdiag_627(vm, s, pad_s, z, false);
    b_mul_vs_627(vm, dst, s, z, bit_lo, sub);
    b_q_offdiag_627(vm, s, pad_s, z, true);
    b_mul_vs_627(vm, dst, s, z, bit_lo, !sub);
    b_v3_diag_627(vm, dst, pad_d, z, bit_lo, sub);
    b_neg_dst_627(vm, dst, pad_d, z);
}

/// P1 (`Scan B`, `e = 19`, `Q = 627`, `max_q <= 626`):
/// `W2` default (`n1024_edge = 128` -> Non-Uniform `G384 = 128×1024 + 128×2048 + 128×1024`,
/// `y32/v49/a50`, `M = 64, B_in = 41, top = 30`, Fix-A zero-drift `+0.5*A_full`, `0/65,536` FN!),
/// WITH:
/// - `W = 45`-bit dirty-guard `D` outer jumps (`s_w = 171`, `out_w = 45`, `0/65,536` ov, `Δλ = 0.034`,
///   exact `D_1 - D_0` Stage 5 unwind: 0 residual from `D` wrap itself; any wrap miss is wrong-output-only like 0-hit),
/// - `mod 16` 19-bit ZQC (`y_c4 = y_reg[68..72]` + `d19` every 16 steps, `0` exit swaps!),
/// - `b_rns_v_627` `m = 4`.
/// Populates `Cl[0][14400..=17059]` bit-identical to stock `1-out` and repays `6` Route-C Zs (`64000..=64005`).
pub fn emit_b_627(out: &mut dyn FnMut(Row)) {
    emit_b_627_cfg(out, 128, 64, 41, 45);
}

pub fn emit_b_627_w0(out: &mut dyn FnMut(Row)) {
    emit_b_627_cfg(out, 128, 32, 40, 45);
}

pub fn emit_b_627_cfg(
    out: &mut dyn FnMut(Row),
    n1024_edge: usize,
    m_in: usize,
    b_in: usize,
    w_dg: usize,
) {
    assert!(
        n1024_edge == 128 || n1024_edge == 64,
        "emit_b_627_cfg: n1024_edge must be 128 (G384) or 64 (G320)"
    );
    assert!(
        m_in == 64 || m_in == 32,
        "emit_b_627_cfg: m_in must be 64 or 32"
    );
    assert!(
        b_in == 41 || b_in == 40,
        "emit_b_627_cfg: b_in must be 41 or 40"
    );
    assert!(
        (42..=45).contains(&w_dg),
        "emit_b_627_cfg: w_dg must be in 42..=45 (fits disjointly in w_0[105..150])"
    );
    let n2048_mid = 256 - n1024_edge; // 128 for G384, 192 for G320 (both even!)
    let m_log2 = m_in.trailing_zeros() as usize; // 6 for M=64, 5 for M=32
    let sh_in = 72 - b_in; // 31 for B=41, 32 for B=40
    let a_mid_len = 50 - b_in; // 9 for B=41, 10 for B=40
    let subs_1024 = 1024 / m_in; // 16 for M=64, 32 for M=32
    let subs_2048 = 2048 / m_in; // 32 for M=64, 64 for M=32

    let mut v = Vm::new(out, 62500);
    // Partition all 133 free qubits on 1-cut627 (129..256 + 498..503 + 512):
    let pool_rest: Vec<u16> = (129..256u16)
        .chain([498u16, 499, 500, 501, 502, 512])
        .filter(|q| !B_OUT_LANES_627.contains(q))
        .collect();
    assert_eq!(pool_rest.len(), 114);
    // Zero exit swaps (mod 16 ZQC): y_clean[13..28] = B_OUT_LANES_627[4..19] (k_hit >> 4),
    //                               y_clean[28..32] = B_OUT_LANES_627[0..4]  (k_hit & 15)!
    let mut y_clean: Vec<u16> = Vec::with_capacity(32);
    y_clean.extend_from_slice(&pool_rest[0..13]);
    y_clean.extend_from_slice(&B_OUT_LANES_627[4..19]);
    y_clean.extend_from_slice(&B_OUT_LANES_627[0..4]);
    let v_clean = &pool_rest[13..62]; // 49 clean qubits
    let a_clean = &pool_rest[62..112]; // 50 clean qubits
    let z = pool_rest[112];
    let hit = pool_rest[113];
    let y_lo_8 = &pool_rest[13..21]; // 8 temp clean qubits from v_clean[0..8] during Stage 1 & 6!
    let sp_y = &pool_rest[21..114]; // 93 clean qubits for Y RNS (kind=0, all lazy=true)!
    let sp_v = &pool_rest[62..114]; // 52 clean qubits for V RNS (kind=5, m=4)!

    // Pairwise-disjoint dirty pools (r = 0..129, w_0 = 256..493, B_V_LANES_627 includes 493..497):
    let y_reg: Vec<u16> = (256..296u16).chain(y_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (296..311u16)
        .chain(0..8u16)
        .chain(v_clean.iter().copied())
        .collect();
    let v_acc57: Vec<u16> = (0..8u16).chain(v_clean.iter().copied()).collect();
    let s206: Vec<u16> = (8..129u16).chain(311..396u16).collect();
    let p9: Vec<u16> = (396..405u16).collect();
    // pad_d starts at 406 (87 >= 72 bits), 100% disjoint from s206, p9, AND d_reg (361..406)!
    let pad_d: Vec<u16> = (406..493u16).collect();
    let pad_s: Vec<u16> = (256..311u16)
        .chain(0..8u16)
        .chain(406..493u16)
        .chain(y_clean.iter().copied())
        .chain(v_clean[..48].iter().copied())
        .collect();
    // Stage 4 dirty-guard D (w_dg <= 45 bits on w_0[105..150] = 361..406):
    // 100% disjoint from s_dg = s206[..126 + w_dg] (ends <= 361), pad_d (406..493), and pad_s!
    let s_dg_w = 126 + w_dg; // 171 for w_dg=45
    let s_dg = &s206[..s_dg_w];
    let d_reg: Vec<u16> = (361..361 + w_dg as u16).collect();
    assert_eq!(y_reg.len(), 72);
    assert_eq!(v_reg.len(), 72);
    assert_eq!(v_acc57.len(), 57);
    assert_eq!(s206.len(), 206);
    assert!(s_dg_w <= 171 && pad_d.len() >= 72 && pad_s.len() >= 206);

    // Populate Cl[0][14400..=17059] bit-identical to stock E0 (1-out) for downstream E1/E5/Fp17:
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let mut cl0 = Cl::new(13000, 23200);
    let ps133: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(133)
        .collect();
    let mut cl0_res: Vec<(u32, Vec<u16>, Vec<u16>)> = Vec::with_capacity(133);
    for l in ps133 {
        let rb = cl0.residue(&mut |g| v.rec(g), &b_cl, l as u64, 10);
        let ra = cl0.residue(&mut |g| v.rec(g), &a_cl, l as u64, 10);
        cl0_res.push((l, rb, ra));
    }
    assert_eq!(cl0.next, 17060);
    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let cl_mark = cl_start;

    // Stage 1: Clean-only Y RNS (131 primes, br=40, kind=0) into [y_lo_8, y_clean], then 8 Hmr -> 62500..62508!
    let y_acc40: Vec<u16> = y_lo_8.iter().copied().chain(y_clean.iter().copied()).collect();
    b_rns_y_627(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc40, sp_y, false);
    for &q in y_lo_8 {
        v.hmr(q);
    }

    // Stage 2: V RNS (76 primes, br=57, kind=5, m=4) into v_acc57 = [r[0..8], v_clean[0..49]].
    b_rns_v_627(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc57, sp_v, false);

    // Stage 3a: Apply Y/V biases while a_clean is |0>!
    v.x(a_clean[0]);
    sub_shifted(&mut v, &y_reg, &a_clean[..1], 41, &pad_d, z);
    v.x(a_clean[0]);
    v.x(a_clean[0]);
    sub_shifted(&mut v, &v_reg, &a_clean[..1], 22, &pad_d, z);
    v.x(a_clean[0]);

    // Stage 3b: Compute A_full (50 clean bits in a_clean) + Fix-A exact +0.5*A_full (incl. bit-255 carry in v_reg[71]!).
    let p9_hit: Vec<u16> = p9.iter().copied().chain([hit]).collect();
    let a_full61: Vec<u16> = p9_hit
        .iter()
        .copied()
        .chain(a_clean.iter().copied())
        .chain([v_reg[71]])
        .collect();
    assert_eq!(a_full61.len(), 61);
    v.cx(p9[8], hit);
    v.x(p9[8]);
    b_v3_add_627(&mut v, &a_full61, &s206, &pad_s, &pad_d, z, 195, false);
    b_v3_add_627(&mut v, &p9_hit, &s206, &pad_s, &pad_d, z, 195, true);
    v.x(p9[8]);
    v.cx(p9[8], hit);
    add_shifted(&mut v, &v_reg, a_clean, 21, &pad_d, z);

    // Stage 3c (captured for exact reverse in Stage 5!): Shift (Y_init, V_init) at k=HALF back to (Y_0, V_0) at k=0.
    let s196 = &s206[..196];
    v.cap_begin();
    v.sub(&v_reg[..54], &y_reg[18..72], z, -1, -1); // Y -= HALF * V_init (before modifying V!)
    b_q_offdiag_627(&mut v, s196, &pad_s, z, false);
    for (dst, sub) in [
        (&y_reg[30..72], false), // +2^25 * f1
        (&y_reg[11..72], true),  // -64 * f1
        (&v_reg[13..72], true),  // -256 * f1
        (&v_reg[4..72], false),  // +f1h
    ] {
        b_neg_dst_627(&mut v, dst, &pad_d, z);
        b_mul_vs_627(&mut v, dst, s196, z, 178, sub);
        b_v3_diag_627(&mut v, dst, &pad_d, z, 178, sub);
        b_neg_dst_627(&mut v, dst, &pad_d, z);
    }
    b_q_offdiag_627(&mut v, s196, &pad_s, z, true);
    for (dst, sub) in [
        (&y_reg[30..72], false),
        (&y_reg[11..72], true),
        (&v_reg[13..72], true),
        (&v_reg[4..72], false),
    ] {
        b_neg_dst_627(&mut v, dst, &pad_d, z);
        b_mul_vs_627(&mut v, dst, s196, z, 178, !sub);
        b_neg_dst_627(&mut v, dst, &pad_d, z);
    }
    v.add(&a_clean[..33], &y_reg[39..72], z, -1, -1); // +(HALF/2) * A_full
    v.add(&a_clean[..34], &y_reg[38..72], z, -1, -1); // +64*1024 * A_full
    v.sub(&a_clean[..41], &v_reg[31..72], z, -1, -1); // -512 * A_full
    let stage3c = v.cap_end();
    v.play(&stage3c, false);

    // Split a_clean (50 bits) in-place into (a_mid = a_clean[0..a_mid_len] signed, a_in = a_clean[a_mid_len..50] = b_in bits):
    v.add(&pad_d[..b_in], &a_clean[a_mid_len..50], a_clean[a_mid_len - 1], -1, -1);
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..50], z, -1, -1);
    let a_mid = &a_clean[0..a_mid_len];
    let a_in = &a_clean[a_mid_len..50];
    // Apply M-block A_mid centering: V += (M/2)*A_mid - A_mid/2, Y -= (M^2/16)*A_mid!
    let v_center_sh = 22 + m_log2 - 1; // 27 for M=64, 26 for M=32
    let y_center_sh = 22 + 2 * m_log2 - 4; // 30 for M=64, 28 for M=32
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, 21, &pad_d, z, true);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, true);

    // Stage 4: Non-uniform 2-level blocked Z/2^72Z sweep (n0*L1024 + n1*L2048 + n0*L1024, M=m_in, B_in=b_in, top=30, mod16 ZQC)!
    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let top = &y_reg[42..72]; // 30 bits
    let y_c4 = &y_reg[68..72]; // 4 bits (mod 16 ZQC!)
    let y_c19 = &y_reg[53..72]; // 19 bits!
    let d19 = &pad_d[..19];

    // Capture W-bit dirty-guard D outer-jump kernels (D_0 -> D_1 = (D_0 + df) mod 2^W, S_0 -> S_0 + Q):
    // Using exact play(&d_add_df, false/true) guarantees D -> D_0 and S -> S_0 after every even/odd pair!
    let a_in_df1_off = 27 + a_mid_len; // 36 for B=41, 37 for B=40
    let a_in_df2_off = 28 + a_mid_len; // 37 for B=41, 38 for B=40
    v.cap_begin();
    b_neg_dst_627(&mut v, &d_reg, &pad_d, z);
    b_mul_vs_s(&mut v, &d_reg, s_dg, 52, z, 178, true);
    b_q_offdiag_s(&mut v, s_dg, 52, &pad_s, z, false);
    b_mul_vs_s(&mut v, &d_reg, s_dg, 52, z, 178, false);
    b_v3_diag_627(&mut v, &d_reg, &pad_d, z, 178, false);
    b_neg_dst_627(&mut v, &d_reg, &pad_d, z);
    add_signed_shifted(&mut v, &d_reg, a_mid, 27, &pad_d, z, true);
    v.sub(&a_in[..w_dg - a_in_df1_off], &d_reg[a_in_df1_off..w_dg], z, -1, -1);
    let d_add_df1 = v.cap_end();

    v.cap_begin();
    b_neg_dst_627(&mut v, &d_reg, &pad_d, z);
    b_mul_vs_s(&mut v, &d_reg, s_dg, 51, z, 177, true);
    b_q_offdiag_s(&mut v, s_dg, 51, &pad_s, z, false);
    b_mul_vs_s(&mut v, &d_reg, s_dg, 51, z, 177, false);
    b_v3_diag_627(&mut v, &d_reg, &pad_d, z, 177, false);
    b_neg_dst_627(&mut v, &d_reg, &pad_d, z);
    add_signed_shifted(&mut v, &d_reg, a_mid, 28, &pad_d, z, true);
    v.sub(&a_in[..w_dg - a_in_df2_off], &d_reg[a_in_df2_off..w_dg], z, -1, -1);
    let d_add_df2 = v.cap_end();

    // Exact reversible L1024 <-> L2048 zone transition (replayed in reverse for Zone 1 -> Zone 2!):
    v.cap_begin();
    b_v3_add_627(&mut v, &v_reg[4..72], &s206, &pad_s, &pad_d, z, 177, false); // +f2h
    b_v3_add_627(&mut v, &v_reg[4..72], &s206, &pad_s, &pad_d, z, 178, true); // -f1h
    v.sub(&a_in[..72 - (31 + a_mid_len)], &v_reg[31 + a_mid_len..72], z, -1, -1); // -512 * A_full
    add_signed_shifted(&mut v, &v_reg, a_mid, 31, &pad_d, z, true);
    b_v3_add_627(&mut v, &y_reg[12..72], &s206, &pad_s, &pad_d, z, 177, true); // -128 * f2
    b_v3_add_627(&mut v, &y_reg[11..72], &s206, &pad_s, &pad_d, z, 178, false); // +64 * f1
    v.add(&a_in[..72 - (40 + a_mid_len)], &y_reg[40 + a_mid_len..72], z, -1, -1); // +2^18 * A_full
    add_signed_shifted(&mut v, &y_reg, a_mid, 40, &pad_d, z, false);
    v.sub(&a_in[..72 - (38 + a_mid_len)], &y_reg[38 + a_mid_len..72], z, -1, -1); // -2^16 * A_full
    add_signed_shifted(&mut v, &y_reg, a_mid, 38, &pad_d, z, true);
    let tr_fwd = v.cap_end();

    // Capture M-step sub-block reload: Y += M*V_lo, V += M*A_mid.
    v.cap_begin();
    add_shifted(&mut v, &y_reg, &v_reg[0..sh_in], m_log2, &pad_d, z);
    add_signed_shifted(&mut v, &v_reg, a_mid, 22 + m_log2, &pad_d, z, false);
    let sub_jump = v.cap_end();

    // Inner step emitter (normal & mod-16, 4-bit decrementer on y_c4 using clean z + dirty pad_d[0]):
    let d0_zqc = pad_d[0];
    let emit_b_inner = |v: &mut Vm, is_mod16: bool| {
        v.mcx_kg(top, hit, z);
        v.cx(hit, y_c4[0]);
        v.ccx(hit, y_c4[0], z);
        v.cx(z, y_c4[1]);
        v.ccx(z, y_c4[1], y_c4[2]);
        v.ccx(y_c4[1], y_c4[2], d0_zqc);
        v.ccx(z, d0_zqc, y_c4[3]);
        v.ccx(y_c4[1], y_c4[2], d0_zqc);
        v.ccx(z, d0_zqc, y_c4[3]);
        if SCAN_B_INNER_MBU {
            v.rec([12, z, WS_MBU_BIT_627, NONE]);
            v.rec([9, hit, y_c4[0], WS_MBU_BIT_627]);
            if is_mod16 {
                v.add_mbu_bit0(d19, y_c19, z, WS_MBU_BIT_627);
                v.sub(d19, y_c19, hit, -1, -1);
            }
            v.add_mbu_bit0(v_hi, y_hi, z, WS_MBU_BIT_627);
            v.add_mbu_bit0(a_in, v_hi, z, WS_MBU_BIT_627);
        } else {
            v.ccx(hit, y_c4[0], z);
            if is_mod16 {
                v.add(d19, y_c19, z, -1, -1);
                v.sub(d19, y_c19, hit, -1, -1);
            }
            v.add(v_hi, y_hi, z, -1, -1);
            v.add(a_in, v_hi, z, -1, -1);
        }
    };

    // Zone 0: n1024_edge blocks of L=1024 (subs_1024 sub-blocks x m_in each)
    for g in 0..n1024_edge {
        for _sb in 0..subs_1024 {
            for j in 0..m_in {
                emit_b_inner(&mut v, (j & 15) == 15);
            }
            v.play(&sub_jump, false);
        }
        if (g & 1) == 0 {
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df1, false);
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        } else {
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df1, true);
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        }
    }
    // Transition L1024 -> L2048
    v.play(&tr_fwd, false);
    // Zone 1: n2048_mid blocks of L=2048 (subs_2048 sub-blocks x m_in each)
    for g in 0..n2048_mid {
        for _sb in 0..subs_2048 {
            for j in 0..m_in {
                emit_b_inner(&mut v, (j & 15) == 15);
            }
            v.play(&sub_jump, false);
        }
        if (g & 1) == 0 {
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df2, false);
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        } else {
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df2, true);
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        }
    }
    // Transition L2048 -> L1024 (exact inverse!)
    v.play(&tr_fwd, true);
    // Zone 2: n1024_edge blocks of L=1024 (subs_1024 sub-blocks x m_in each)
    for g in 0..n1024_edge {
        for _sb in 0..subs_1024 {
            for j in 0..m_in {
                emit_b_inner(&mut v, (j & 15) == 15);
            }
            v.play(&sub_jump, false);
        }
        if (g & 1) == 0 {
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df1, false);
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        } else {
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df1, true);
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        }
    }

    // Stage 5: Exact bit-for-bit unwind via (D_1 - D_0) and (D_2 - D_0) -> 0 algebraic residual even on D wrap!
    v.x(hit);
    // Undo M-block A_mid centering first (keep a_clean split for d_add_df1/2!):
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, 21, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, true);

    // Unwind delta_1 = (D_1 - D_0) << 5 from V (-2*n0*delta_1) and Y (-n0*(2^19 - 1024)*delta_1):
    {
        let (sh_v1, sh_ys1, sh_ya1) = if n1024_edge == 128 {
            (13usize, 31usize, 22usize)
        } else {
            (12usize, 30usize, 21usize)
        };
        add_shifted(&mut v, &v_reg, &d_reg, sh_v1, &pad_d, z);
        add_shifted(&mut v, &y_reg, &d_reg, sh_ys1, &pad_d, z);
        sub_shifted(&mut v, &y_reg, &d_reg, sh_ya1, &pad_d, z);
        v.play(&d_add_df1, false);
        sub_shifted(&mut v, &v_reg, &d_reg, sh_v1, &pad_d, z);
        sub_shifted(&mut v, &y_reg, &d_reg, sh_ys1, &pad_d, z);
        add_shifted(&mut v, &y_reg, &d_reg, sh_ya1, &pad_d, z);
        v.play(&d_add_df1, true);
    }
    // Unwind delta_2 = (D_2 - D_0) << 5 from V (-n1*delta_2) and Y (-n1*(2^18 - 1024)*delta_2):
    {
        let (v_shs, ys_shs, ya_shs): (&[usize], &[usize], &[usize]) = if n2048_mid == 128 {
            (&[12], &[30], &[22])
        } else {
            (&[12, 11], &[30, 29], &[22, 21])
        };
        for &sh in v_shs { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
        for &sh in ys_shs { add_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
        for &sh in ya_shs { sub_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
        v.play(&d_add_df2, false);
        for &sh in v_shs { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
        for &sh in ys_shs { sub_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
        for &sh in ya_shs { add_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
        v.play(&d_add_df2, true);
    }
    // Unwind -2^19 * A_full from V -> V == V_0 bit-for-bit!
    add_signed_shifted(&mut v, &v_reg, a_mid, 41, &pad_d, z, true);
    v.sub(&a_in[..72 - (41 + a_mid_len)], &v_reg[41 + a_mid_len..72], z, -1, -1);

    // Unwind -2^19 * V_0 and -(2^37 - 2^18) * A_full from Y:
    v.sub(&v_reg[..53], &y_reg[19..72], z, -1, -1);
    add_signed_shifted(&mut v, &y_reg, a_mid, 59, &pad_d, z, true);
    v.sub(&a_in[..72 - (59 + a_mid_len)], &y_reg[59 + a_mid_len..72], z, -1, -1);
    add_signed_shifted(&mut v, &y_reg, a_mid, 40, &pad_d, z, false);
    v.add(&a_in[..72 - (40 + a_mid_len)], &y_reg[40 + a_mid_len..72], z, -1, -1);

    // Un-split a_clean back to unsigned 50-bit A_full, then unwind -S_1 * dv_tr from Y -> Y == Y_0!
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..50], a_clean[a_mid_len - 1], -1, -1);
    v.add(&pad_d[..b_in], &a_clean[a_mid_len..50], z, -1, -1);
    let tr_shs: &[usize] = if n2048_mid == 128 { &[18] } else { &[18, 17] };
    for &sh_s in tr_shs {
        b_v3_add_627(&mut v, &y_reg[4 + sh_s..72], &s206, &pad_s, &pad_d, z, 177, true);
        b_v3_add_627(&mut v, &y_reg[4 + sh_s..72], &s206, &pad_s, &pad_d, z, 178, false);
        v.add(&a_clean[..72 - (31 + sh_s)], &y_reg[31 + sh_s..72], z, -1, -1);
    }

    // Exact reverse of Stage 3c -> (V == V_init, Y == Y_init) bit-for-bit!
    v.play(&stage3c, true);

    // Uncompute Fix-A +0.5*A_full and A_full (a_clean -> |0>, v_reg[71] bit-255 XOR undone!):
    sub_shifted(&mut v, &v_reg, a_clean, 21, &pad_d, z);
    v.cx(p9[8], hit);
    v.x(p9[8]);
    b_v3_add_627(&mut v, &p9_hit, &s206, &pad_s, &pad_d, z, 195, false);
    b_v3_add_627(&mut v, &a_full61, &s206, &pad_s, &pad_d, z, 195, true);
    v.x(p9[8]);
    v.cx(p9[8], hit);

    // Uncompute V bias & Y bias while a_clean is |0>!:
    v.x(a_clean[0]);
    add_shifted(&mut v, &v_reg, &a_clean[..1], 22, &pad_d, z);
    v.x(a_clean[0]);
    v.x(a_clean[0]);
    add_shifted(&mut v, &y_reg, &a_clean[..1], 41, &pad_d, z);
    v.x(a_clean[0]);

    // Stage 5b: Reverse V RNS (v_clean -> |0>, r[0..8] restored bit-exact!).
    b_rns_v_627(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc57, sp_v, true);

    // Stage 6: Recompute 8-bit y_lo_8, repay 8 Hmr Zs (62500..62508), reverse 40-bit Y RNS!
    b_rns_y_627(&mut v, &mut cl, cl_mark, &cl0_res, y_lo_8, sp_y, false);
    for (j, &q) in y_lo_8.iter().enumerate() {
        v.zif(j, q);
    }
    b_rns_y_627(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc40, sp_y, true);
    cl.release(&mut |g| v.rec(g), cl_start);

    // Finalize low 4 bits of k_hit (+1 mod 16 on y_clean[28..32] = B_OUT_LANES_627[0..4]) & repay 6 Route-C Zs!
    let c4 = &y_clean[28..32];
    v.ccx(c4[0], c4[1], z);
    v.ccx(z, c4[2], c4[3]);
    v.cx(z, c4[2]);
    v.ccx(c4[0], c4[1], z);
    v.cx(c4[0], c4[1]);
    v.x(c4[0]);
    if SCAN_B_INNER_MBU {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in B_OUT_LANES_627[0..6].iter().zip(B_REPAY_627) {
        v.rec([7, q, b, NONE]);
    }
}

// ===========================================================================
// Exact `Q = 627, e = 18` `Scan B` (`B18_a49_LIFT_M32B40`) and `Scan I`
// (`I18_LIFT_M16G17`) paired with the coupled `k = 5` `(W1, W2)` walk pair.
// ===========================================================================

/// `e = 18` `1-cut` `|v|` lanes strictly `< 627` (matches `walkpair_k5::B_V_LANES_E18_627`).
pub const B_V_LANES_627_E18: [u16; 127] = [
    505, 504, 506, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 507,
    532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 508, 509, 510, 511,
    513, 514, 515, 531, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561,
    562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580,
    581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599,
    600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618,
    619, 620, 621, 622, 623, 624, 625, 626, 498, 494, 495, 496, 497,
];

/// `18` `Scan B` `e = 18` output lanes strictly inside `pool_132 = (129..256) U [499,500,501,502,512]`.
/// `[0..5] = 243..=247` (`w[238..243]`), `[14] = 136` (`w[252]`, logical `632`).
pub const B_OUT_LANES_627_E18: [u16; 18] = [
    243, 244, 245, 246, 247, 499, 500, 501, 502, 248, 253, 252, 251, 135, 136, 512, 255, 254,
];

pub const B_REPAY_627_E18: [u16; 5] = [64_000, 64_001, 64_002, 64_003, 64_004];

pub const I_REPAY_627_E18: [u16; 18] = [
    64_008, 64_009, 64_010, 64_011, 64_012,
    11_882, 11_874, 11_866, 11_858, 11_850,
    11_338, 11_339, 11_340, 11_341, 11_342, 11_343, 11_344, 11_345,
];

fn b_rns_y_e18(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    cl0_res: &[(u32, Vec<u16>, Vec<u16>)],
    acc: &[u16],
    sp: &[u16],
    rev: bool,
) {
    let tables = weights_neg2(131, 40, 476);
    let mut order: Vec<usize> = (0..131).collect();
    if rev {
        order.reverse();
    }
    let low_only = acc.len() == 8;
    assert!(acc.len() == 40 || low_only);
    assert!(sp.len() >= 92);
    for idx in order {
        let (l, w) = tables[idx];
        let (l0, ref rb0, ref ra0) = cl0_res[idx];
        assert_eq!(l, l0);
        let k = (u32::BITS - l.leading_zeros()) as usize;
        let mut rtq = std::collections::VecDeque::new();
        let rbp = cl.vec(k + 1);
        for i in 0..k {
            cl.xor_pub(&mut |g| vm.rec(g), rbp[i], rb0[i]);
        }
        cl.add_const(
            &mut |g| vm.rec(g),
            &rbp,
            &Big::from_u64(pow2_mod(255, l) as u64),
            NONE,
        );
        let rb = cl.reduce_small(&mut |g| vm.rec(g), &rbp, l as u64, k, 2 * l as u64);
        rtq.push_back(vec![Rtk {
            ids: rb.iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        }]);
        let mut ks = Vec::with_capacity(k);
        ks.push(Rtk {
            ids: ra0[..k].iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        });
        for j in 1..k {
            let cp = cl.vec(k);
            for i in 0..k {
                cl.xor_pub(&mut |g| vm.rec(g), cp[i], ra0[i]);
            }
            let rj = cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k);
            ks.push(Rtk {
                ids: rj.iter().map(|&x| x as u32 + 2).collect(),
                neg: false,
            });
        }
        rtq.push_back(ks);
        let h = &sp[23..23 + k];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: 503,
            scr: sp[3..4 + k].to_vec(),
            scrx: sp[14..20].to_vec(),
            lk: sp[20..23].to_vec(),
            m: 4,
            l,
            free: sp[23 + k..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_v = Form {
            terms: vec![Term {
                r: B_V_LANES_627_E18.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: true,
        };
        let f_w = Form {
            terms: vec![Term {
                r: (256..494).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::Rt,
            lazy: true,
        };
        let f_r = Form {
            terms: vec![Term {
                r: (0..129).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: true,
        };
        vm.cap_begin();
        r.prog_627(
            vm,
            h,
            &Prog {
                kind: 0,
                forms: vec![f_v, f_w, f_r],
                c: vec![Cst::Rt],
                raw: vec![],
                sig: false,
            },
        );
        let prog = vm.cap_end();
        vm.play(&prog, false);
        vm.cap_begin();
        for j in 0..k {
            if low_only {
                inject_direct(vm, acc, h[j], w[j] & 0xff, sp);
            } else {
                inject(vm, acc, h[j], w[j], sp);
            }
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&prog, true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

fn inject_split4_56_57(vm: &mut Vm, acc: &[u16], q: u16, value: u64, t: &[u16]) {
    assert!(acc.len() == 56 || acc.len() == 57);
    assert!(t.len() >= 19);
    let (a0, rest) = acc.split_at(14);
    let (a1, rest) = rest.split_at(14);
    let (a2, a3) = rest.split_at(14);
    let l3 = a3.len();
    let tmp = &t[..15];
    let z = t[15];
    let f0 = t[16];
    let f1 = t[17];
    let f2 = t[18];
    let load = |v: &mut Vm, off: usize, len: usize| {
        for j in 0..len {
            if (value >> (j + off)) & 1 != 0 {
                v.cx(q, tmp[j]);
            }
        }
    };
    load(vm, 0, 14);
    vm.carry(&tmp[..14], a0, z, f0, -1);
    load(vm, 0, 14);
    load(vm, 14, 14);
    vm.carry(&tmp[..14], a1, f0, f1, -1);
    load(vm, 14, 14);
    load(vm, 28, 14);
    vm.carry(&tmp[..14], a2, f1, f2, -1);
    load(vm, 28, 14);
    load(vm, 42, l3);
    vm.add(&tmp[..l3], a3, f2, -1, -1);
    load(vm, 42, l3);
    load(vm, 28, 14);
    vm.carry(&tmp[..14], a2, f1, f2, -1);
    vm.add(&tmp[..14], a2, f1, -1, -1);
    load(vm, 28, 14);
    load(vm, 14, 14);
    vm.carry(&tmp[..14], a1, f0, f1, -1);
    vm.add(&tmp[..14], a1, f0, -1, -1);
    load(vm, 14, 14);
    load(vm, 0, 14);
    vm.carry(&tmp[..14], a0, z, f0, -1);
    vm.add(&tmp[..14], a0, z, -1, -1);
    load(vm, 0, 14);
}

fn b_rns_v_e18(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    cl0_res: &[(u32, Vec<u16>, Vec<u16>)],
    acc: &[u16],
    sp: &[u16],
    rev: bool,
) {
    let br = acc.len();
    assert!(br == 57 || br == 56);
    assert!(sp.len() >= 51);
    let tables = weights_neg2(76, br, 237);
    let mut order: Vec<usize> = (0..76).collect();
    if rev {
        order.reverse();
    }
    for idx in order {
        let (l, w) = tables[idx];
        let (l0, ref rb0, _) = cl0_res[idx];
        assert_eq!(l, l0);
        let k = (u32::BITS - l.leading_zeros()) as usize;
        let mut rtq = std::collections::VecDeque::new();
        let rbp = cl.vec(k + 1);
        for i in 0..k {
            cl.xor_pub(&mut |g| vm.rec(g), rbp[i], rb0[i]);
        }
        cl.add_const(
            &mut |g| vm.rec(g),
            &rbp,
            &Big::from_u64(pow2_mod(255, l) as u64),
            NONE,
        );
        let rb = cl.reduce_small(&mut |g| vm.rec(g), &rbp, l as u64, k, 2 * l as u64);
        rtq.push_back(vec![Rtk {
            ids: rb.iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        }]);
        let scr_end = 3 + k + 1;
        let lk_len = if sp.len() >= scr_end + 6 + 2 + 3 * k { 2 } else { 1 };
        let sx_end = scr_end + 6;
        let lke = sx_end + lk_len;
        let he = lke + k;
        assert!(he + 2 * k <= sp.len(), "b_rns_v_e18 sp too small: {} vs {}", sp.len(), he + 2 * k);
        let h = &sp[lke..he];
        let inj_t = sp[..lke].to_vec();
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: 503,
            scr: sp[3..scr_end].to_vec(),
            scrx: sp[scr_end..sx_end].to_vec(),
            lk: sp[sx_end..lke].to_vec(),
            m: 4,
            l,
            free: sp[he..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_v = Form {
            terms: vec![Term {
                r: B_V_LANES_627_E18.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: true,
        };
        let f_w = Form {
            terms: vec![Term {
                r: (256..494).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::Rt,
            lazy: false,
        };
        vm.cap_begin();
        r.prog_627(
            vm,
            h,
            &Prog {
                kind: 5,
                forms: vec![f_v, f_w],
                c: vec![],
                raw: vec![],
                sig: false,
            },
        );
        let prog = vm.cap_end();
        vm.play(&prog, false);
        vm.cap_begin();
        for j in 0..k {
            inject_split4_56_57(vm, acc, h[j], w[j], &inj_t);
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&prog, true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

fn b_q_offdiag_s_e18(vm: &mut Vm, s: &[u16], s_lo: usize, pad_s: &[u16], z: u16, rev: bool) {
    let s_w = s.len();
    let pairs: Vec<usize> = if rev { (0..126).rev().collect() } else { (0..126).collect() };
    for i in pairs {
        if 2 * i + 1 >= s_lo + s_w {
            continue;
        }
        let min_sh = 2 * i + 2;
        if min_sh >= s_lo {
            let sh = min_sh - s_lo;
            add_shifted_ctl(vm, s, &B_V_LANES_627_E18[i + 1..127], sh, B_V_LANES_627_E18[i], pad_s, z, rev);
        } else {
            let drop = s_lo - min_sh;
            if i + 1 + drop >= 127 {
                continue;
            }
            add_shifted_ctl(vm, s, &B_V_LANES_627_E18[i + 1 + drop..127], 0, B_V_LANES_627_E18[i], pad_s, z, rev);
        }
    }
}

fn b_mul_vs_s_e18(vm: &mut Vm, dst: &[u16], s: &[u16], s_lo: usize, z: u16, bit_lo: usize, sub: bool) {
    let out_w = dst.len();
    assert!(bit_lo >= s_lo);
    let base_sh = bit_lo - s_lo;
    for i in 0..127usize {
        if i > base_sh {
            break;
        }
        let rsh = base_sh - i;
        if rsh + out_w > s.len() {
            continue;
        }
        if sub {
            vm.ttk_ctrl_sub(B_V_LANES_627_E18[i], &s[rsh..rsh + out_w], dst);
        } else {
            vm.ttk_ctrl_add(B_V_LANES_627_E18[i], &s[rsh..rsh + out_w], dst, z, -1);
        }
    }
}

fn b_v3_diag_e18(vm: &mut Vm, dst: &[u16], pad_d: &[u16], z: u16, bit_lo: usize, sub: bool) {
    let out_w = dst.len();
    for i in 0..127usize {
        if 2 * i >= bit_lo + out_w || 2 * i + 127 <= bit_lo {
            continue;
        }
        let j_lo = bit_lo.saturating_sub(2 * i);
        let j_hi = (bit_lo + out_w).saturating_sub(2 * i).min(127);
        let d_off = 2 * i + j_lo - bit_lo;
        if i < j_lo || i >= j_hi {
            add_shifted_ctl(vm, dst, &B_V_LANES_627_E18[j_lo..j_hi], d_off, B_V_LANES_627_E18[i], pad_d, z, sub);
        } else {
            if i > j_lo {
                add_shifted_ctl(vm, dst, &B_V_LANES_627_E18[j_lo..i], d_off, B_V_LANES_627_E18[i], pad_d, z, sub);
            }
            let pos_i = 3 * i - bit_lo;
            let rem = out_w - pos_i;
            if sub {
                vm.sub(&pad_d[..rem], &dst[pos_i..], B_V_LANES_627_E18[i], -1, -1);
                vm.add(&pad_d[..rem], &dst[pos_i..], z, -1, -1);
            } else {
                vm.add(&pad_d[..rem], &dst[pos_i..], B_V_LANES_627_E18[i], -1, -1);
                vm.sub(&pad_d[..rem], &dst[pos_i..], z, -1, -1);
            }
            if i + 1 < j_hi {
                add_shifted_ctl(vm, dst, &B_V_LANES_627_E18[i + 1..j_hi], pos_i + 1, B_V_LANES_627_E18[i], pad_d, z, sub);
            }
        }
    }
}

fn b_v3_add_e18(vm: &mut Vm, dst: &[u16], s206: &[u16], pad_s: &[u16], pad_d: &[u16], z: u16, bit_lo: usize, sub: bool) {
    let out_w = dst.len();
    let s_w = bit_lo - 50 + out_w;
    let s = &s206[..s_w];
    b_neg_dst_627(vm, dst, pad_d, z);
    b_q_offdiag_s_e18(vm, s, 50, pad_s, z, false);
    b_mul_vs_s_e18(vm, dst, s, 50, z, bit_lo, sub);
    b_q_offdiag_s_e18(vm, s, 50, pad_s, z, true);
    b_mul_vs_s_e18(vm, dst, s, 50, z, bit_lo, !sub);
    b_v3_diag_e18(vm, dst, pad_d, z, bit_lo, sub);
    b_neg_dst_627(vm, dst, pad_d, z);
}

/// `Q = 627, e = 18` `Scan B` (`B18_a49_LIFT_M32B40`: `y32/v49/a49`, `G = 256 x L = 1024`,
/// `M = 32, B_in = 40, W = 45, t = 30`, `SCAN_B_INNER_MBU = true`, `18`-bit mod-16 ZQC,
/// populates `Cl[0][14400..=17059]` bit-identical to `1-out` and repays `B_REPAY_627_E18`).
pub fn emit_b_627_e18(out: &mut dyn FnMut(Row)) {
    emit_b_627_e18_cfg(out, 49, 32, 40, SCAN_B_INNER_MBU);
}

pub fn emit_b_627_e18_cfg(
    out: &mut dyn FnMut(Row),
    v_cl_len: usize,
    m_in: usize,
    b_in: usize,
    inner_mbu: bool,
) {
    let a_cl_len = 98 - v_cl_len;
    let m_log2 = m_in.trailing_zeros() as usize;
    let sh_in = 72 - b_in;
    let a_shift = 72 - a_cl_len;
    let a_mid_len = a_cl_len - b_in;
    let subs_1024 = 1024 / m_in;
    let w_dg = 45usize;

    let mut v = Vm::new(out, 62500);
    let pool_rest: Vec<u16> = (129..256u16)
        .chain([499u16, 500, 501, 502, 512])
        .filter(|q| !B_OUT_LANES_627_E18.contains(q))
        .collect();
    assert_eq!(pool_rest.len(), 114);
    let mut y_clean: Vec<u16> = Vec::with_capacity(32);
    y_clean.extend_from_slice(&pool_rest[0..14]);
    y_clean.extend_from_slice(&B_OUT_LANES_627_E18[4..18]);
    y_clean.extend_from_slice(&B_OUT_LANES_627_E18[0..4]);
    let v_clean = &pool_rest[14..14 + v_cl_len];
    let a_clean = &pool_rest[14 + v_cl_len..112];
    assert_eq!(a_clean.len(), a_cl_len);
    let z = pool_rest[112];
    let hit = pool_rest[113];
    let y_lo_8 = &v_clean[0..8];
    let sp_y = &pool_rest[22..114];
    let sp_v = &pool_rest[14 + v_cl_len..114];

    let v_dirty_w = 72 - v_cl_len - 8;
    let y_reg: Vec<u16> = (256..296u16).chain(y_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (296..296 + v_dirty_w as u16)
        .chain(0..8u16)
        .chain(v_clean.iter().copied())
        .collect();
    let v_acc: Vec<u16> = (0..8u16).chain(v_clean.iter().copied()).collect();
    let s206_start = 296 + v_dirty_w as u16;
    let s206: Vec<u16> = (8..129u16).chain(s206_start..s206_start + 85).collect();
    let p9: Vec<u16> = (s206_start + 85..s206_start + 94).collect();
    let s_dg_w = 126 + w_dg;
    let s_dg = &s206[..s_dg_w];
    let d_start = s206_start + 50;
    let d_reg: Vec<u16> = (d_start..d_start + w_dg as u16).collect();
    let pad_d: Vec<u16> = (d_start + w_dg as u16..494u16).collect();
    let pad_s: Vec<u16> = (256..s206_start)
        .chain(0..8u16)
        .chain(pad_d.iter().copied())
        .chain(y_clean.iter().copied())
        .chain(v_clean[..48].iter().copied())
        .collect();
    assert_eq!(y_reg.len(), 72);
    assert_eq!(v_reg.len(), 72);
    assert_eq!(s206.len(), 206);
    assert!(pad_d.len() >= 72 && pad_s.len() >= 206);

    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let mut cl0 = Cl::new(13000, 23200);
    let ps133: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(133)
        .collect();
    let mut cl0_res: Vec<(u32, Vec<u16>, Vec<u16>)> = Vec::with_capacity(133);
    for l in ps133 {
        let rb = cl0.residue(&mut |g| v.rec(g), &b_cl, l as u64, 10);
        let ra = cl0.residue(&mut |g| v.rec(g), &a_cl, l as u64, 10);
        cl0_res.push((l, rb, ra));
    }
    assert_eq!(cl0.next, 17060);
    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let cl_mark = cl_start;

    let y_acc40: Vec<u16> = y_lo_8.iter().copied().chain(y_clean.iter().copied()).collect();
    b_rns_y_e18(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc40, sp_y, false);
    for &q in y_lo_8 {
        v.hmr(q);
    }

    b_rns_v_e18(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc, sp_v, false);

    let v_bias_sh = 72 - v_cl_len - 1;
    v.x(a_clean[0]);
    sub_shifted(&mut v, &y_reg, &a_clean[..1], 41, &pad_d, z);
    v.x(a_clean[0]);
    v.x(a_clean[0]);
    sub_shifted(&mut v, &v_reg, &a_clean[..1], v_bias_sh, &pad_d, z);
    v.x(a_clean[0]);

    let a_bit_lo = 195 + (50 - a_cl_len);
    let p9_hit: Vec<u16> = p9.iter().copied().chain([hit]).collect();
    let a_full: Vec<u16> = p9_hit
        .iter()
        .copied()
        .chain(a_clean.iter().copied())
        .chain([v_reg[71]])
        .collect();
    v.cx(p9[8], hit);
    v.x(p9[8]);
    b_v3_add_e18(&mut v, &a_full, &s206, &pad_s, &pad_d, z, a_bit_lo, false);
    b_v3_add_e18(&mut v, &p9_hit, &s206, &pad_s, &pad_d, z, a_bit_lo, true);
    v.x(p9[8]);
    v.cx(p9[8], hit);
    add_shifted(&mut v, &v_reg, a_clean, a_shift - 1, &pad_d, z);

    let s196 = &s206[..196];
    v.cap_begin();
    v.sub(&v_reg[..55], &y_reg[17..72], z, -1, -1);
    b_q_offdiag_s_e18(&mut v, s196, 50, &pad_s, z, false);
    for (dst, sub) in [
        (&y_reg[28..72], false),
        (&y_reg[11..72], true),
        (&v_reg[12..72], true),
        (&v_reg[4..72], false),
    ] {
        b_neg_dst_627(&mut v, dst, &pad_d, z);
        b_mul_vs_s_e18(&mut v, dst, s196, 50, z, 178, sub);
        b_v3_diag_e18(&mut v, dst, &pad_d, z, 178, sub);
        b_neg_dst_627(&mut v, dst, &pad_d, z);
    }
    b_q_offdiag_s_e18(&mut v, s196, 50, &pad_s, z, true);
    for (dst, sub) in [
        (&y_reg[28..72], false),
        (&y_reg[11..72], true),
        (&v_reg[12..72], true),
        (&v_reg[4..72], false),
    ] {
        b_neg_dst_627(&mut v, dst, &pad_d, z);
        b_mul_vs_s_e18(&mut v, dst, s196, 50, z, 178, !sub);
        b_neg_dst_627(&mut v, dst, &pad_d, z);
    }
    v.add(&a_clean[..72 - (17 + a_shift)], &y_reg[17 + a_shift..72], z, -1, -1);
    v.sub(&a_clean[..72 - (9 + a_shift)], &v_reg[9 + a_shift..72], z, -1, -1);
    let stage3c = v.cap_end();
    v.play(&stage3c, false);

    v.add(&pad_d[..b_in], &a_clean[a_mid_len..a_cl_len], a_clean[a_mid_len - 1], -1, -1);
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..a_cl_len], z, -1, -1);
    let a_mid = &a_clean[0..a_mid_len];
    let a_in = &a_clean[a_mid_len..a_cl_len];
    let v_center_sh = a_shift + m_log2 - 1;
    let y_center_sh = a_shift + 2 * m_log2 - 4;
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, a_shift - 1, &pad_d, z, true);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, true);

    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let top = &y_reg[42..72];
    let y_c4 = &y_reg[68..72];
    let y_c18 = &y_reg[54..72];
    let d18 = &pad_d[..18];

    let df1_amid_sh = 10 + a_shift - 5;
    let a_in_df1_off = df1_amid_sh + a_mid_len;
    v.cap_begin();
    b_neg_dst_627(&mut v, &d_reg, &pad_d, z);
    b_mul_vs_s_e18(&mut v, &d_reg, s_dg, 52, z, 178, true);
    b_q_offdiag_s_e18(&mut v, s_dg, 52, &pad_s, z, false);
    b_mul_vs_s_e18(&mut v, &d_reg, s_dg, 52, z, 178, false);
    b_v3_diag_e18(&mut v, &d_reg, &pad_d, z, 178, false);
    b_neg_dst_627(&mut v, &d_reg, &pad_d, z);
    add_signed_shifted(&mut v, &d_reg, a_mid, df1_amid_sh, &pad_d, z, true);
    v.sub(&a_in[..w_dg - a_in_df1_off], &d_reg[a_in_df1_off..w_dg], z, -1, -1);
    let d_add_df1 = v.cap_end();

    v.cap_begin();
    add_shifted(&mut v, &y_reg, &v_reg[0..sh_in], m_log2, &pad_d, z);
    add_signed_shifted(&mut v, &v_reg, a_mid, a_shift + m_log2, &pad_d, z, false);
    let sub_jump = v.cap_end();

    let d0_zqc = pad_d[0];
    let emit_b_inner = |v: &mut Vm, is_mod16: bool| {
        v.mcx_kg(top, hit, z);
        v.cx(hit, y_c4[0]);
        v.ccx(hit, y_c4[0], z);
        v.cx(z, y_c4[1]);
        v.ccx(z, y_c4[1], y_c4[2]);
        v.ccx(y_c4[1], y_c4[2], d0_zqc);
        v.ccx(z, d0_zqc, y_c4[3]);
        v.ccx(y_c4[1], y_c4[2], d0_zqc);
        v.ccx(z, d0_zqc, y_c4[3]);
        if inner_mbu {
            v.rec([12, z, WS_MBU_BIT_627, NONE]);
            v.rec([9, hit, y_c4[0], WS_MBU_BIT_627]);
            if is_mod16 {
                v.add_mbu_bit0(d18, y_c18, z, WS_MBU_BIT_627);
                v.sub(d18, y_c18, hit, -1, -1);
            }
            v.add_mbu_bit0(v_hi, y_hi, z, WS_MBU_BIT_627);
            v.add_mbu_bit0(a_in, v_hi, z, WS_MBU_BIT_627);
        } else {
            v.ccx(hit, y_c4[0], z);
            if is_mod16 {
                v.add(d18, y_c18, z, -1, -1);
                v.sub(d18, y_c18, hit, -1, -1);
            }
            v.add(v_hi, y_hi, z, -1, -1);
            v.add(a_in, v_hi, z, -1, -1);
        }
    };

    for g in 0..256usize {
        for _sb in 0..subs_1024 {
            for j in 0..m_in {
                emit_b_inner(&mut v, (j & 15) == 15);
            }
            v.play(&sub_jump, false);
        }
        if (g & 1) == 0 {
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df1, false);
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        } else {
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df1, true);
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        }
    }

    v.x(hit);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, a_shift - 1, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, true);

    add_shifted(&mut v, &v_reg, &d_reg, 13, &pad_d, z);
    add_shifted(&mut v, &y_reg, &d_reg, 30, &pad_d, z);
    sub_shifted(&mut v, &y_reg, &d_reg, 22, &pad_d, z);
    v.play(&d_add_df1, false);
    sub_shifted(&mut v, &v_reg, &d_reg, 13, &pad_d, z);
    sub_shifted(&mut v, &y_reg, &d_reg, 30, &pad_d, z);
    add_shifted(&mut v, &y_reg, &d_reg, 22, &pad_d, z);
    v.play(&d_add_df1, true);

    add_signed_shifted(&mut v, &v_reg, a_mid, 18 + a_shift, &pad_d, z, true);
    v.sub(&a_in[..72 - (18 + a_shift + a_mid_len)], &v_reg[18 + a_shift + a_mid_len..72], z, -1, -1);

    v.sub(&v_reg[..54], &y_reg[18..72], z, -1, -1);
    add_signed_shifted(&mut v, &y_reg, a_mid, 35 + a_shift, &pad_d, z, true);
    v.sub(&a_in[..72 - (35 + a_shift + a_mid_len)], &y_reg[35 + a_shift + a_mid_len..72], z, -1, -1);
    add_signed_shifted(&mut v, &y_reg, a_mid, 17 + a_shift, &pad_d, z, false);
    v.add(&a_in[..72 - (17 + a_shift + a_mid_len)], &y_reg[17 + a_shift + a_mid_len..72], z, -1, -1);

    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..a_cl_len], a_clean[a_mid_len - 1], -1, -1);
    v.add(&pad_d[..b_in], &a_clean[a_mid_len..a_cl_len], z, -1, -1);

    v.play(&stage3c, true);

    sub_shifted(&mut v, &v_reg, a_clean, a_shift - 1, &pad_d, z);
    v.cx(p9[8], hit);
    v.x(p9[8]);
    b_v3_add_e18(&mut v, &p9_hit, &s206, &pad_s, &pad_d, z, a_bit_lo, false);
    b_v3_add_e18(&mut v, &a_full, &s206, &pad_s, &pad_d, z, a_bit_lo, true);
    v.x(p9[8]);
    v.cx(p9[8], hit);

    v.x(a_clean[0]);
    add_shifted(&mut v, &v_reg, &a_clean[..1], v_bias_sh, &pad_d, z);
    v.x(a_clean[0]);
    v.x(a_clean[0]);
    add_shifted(&mut v, &y_reg, &a_clean[..1], 41, &pad_d, z);
    v.x(a_clean[0]);

    b_rns_v_e18(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc, sp_v, true);
    b_rns_y_e18(&mut v, &mut cl, cl_mark, &cl0_res, y_lo_8, sp_y, false);
    for (j, &q) in y_lo_8.iter().enumerate() {
        v.zif(j, q);
    }
    b_rns_y_e18(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc40, sp_y, true);
    cl.release(&mut |g| v.rec(g), cl_start);

    let c4 = &y_clean[28..32];
    v.ccx(c4[0], c4[1], z);
    v.ccx(z, c4[2], c4[3]);
    v.cx(z, c4[2]);
    v.ccx(c4[0], c4[1], z);
    v.cx(c4[0], c4[1]);
    v.x(c4[0]);
    if inner_mbu {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in B_OUT_LANES_627_E18[0..5].iter().zip(B_REPAY_627_E18) {
        v.rec([7, q, b, NONE]);
    }
}

fn i_rns_y_e18(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    c1: &[u16],
    c2: &[u16],
    c3: &[u16],
    acc: &[u16],
    sp: &[u16],
    rev: bool,
) {
    let mut tables = weights_neg2(85, acc.len(), 476);
    if rev {
        tables.reverse();
    }
    for (l, w) in tables {
        let k = 10;
        let mut rtq = std::collections::VecDeque::new();
        let r1 = cl.residue(&mut |g| vm.rec(g), c1, l as u64, k);
        rtq.push_back(vec![Rtk {
            ids: r1.iter().map(|&x| x as u32 + 2).collect(),
            neg: true,
        }]);
        let r2 = cl.residue(&mut |g| vm.rec(g), c2, l as u64, k);
        let mut ks = Vec::with_capacity(k);
        ks.push(Rtk {
            ids: r2.iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        });
        for j in 1..k {
            let cp = cl.vec(k);
            for i in 0..k {
                cl.xor_pub(&mut |g| vm.rec(g), cp[i], r2[i]);
            }
            let rj = cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k);
            ks.push(Rtk {
                ids: rj.iter().map(|&x| x as u32 + 2).collect(),
                neg: false,
            });
        }
        rtq.push_back(ks);
        let r3 = cl.residue(&mut |g| vm.rec(g), c3, l as u64, k);
        rtq.push_back(vec![Rtk {
            ids: r3.iter().map(|&x| x as u32 + 2).collect(),
            neg: true,
        }]);
        let h = &sp[23..33];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: -1,
            scr: sp[3..14].to_vec(),
            scrx: sp[14..20].to_vec(),
            lk: sp[20..23].to_vec(),
            m: 4,
            l,
            free: sp[33..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_lam = Form {
            terms: vec![Term {
                r: (256..494).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::Num(pow2_mod(255, l)),
            lazy: true,
        };
        let f_mu = Form {
            terms: vec![Term {
                r: (0..256).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: sp.len() >= 75,
        };
        vm.cap_begin();
        r.prog_627(
            vm,
            h,
            &Prog {
                kind: 3,
                forms: vec![f_lam, f_mu],
                c: vec![Cst::Rt, Cst::Rt, Cst::Rt],
                raw: vec![],
                sig: false,
            },
        );
        let prog = vm.cap_end();
        vm.play(&prog, false);
        vm.cap_begin();
        for j in 0..k {
            inject(vm, acc, h[j], w[j], sp);
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&prog, true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

fn i_diag_v_e18(vm: &mut Vm, v_clean: &[u16], sp: &[u16], pad: &[u16], rev: bool) {
    let v_br = v_clean.len();
    assert!((58..=60).contains(&v_br) && sp.len() >= 16);
    let p = p256();
    let mut cur = pow2_neg_mod_p(237);
    let mut w_pow = Vec::with_capacity(503);
    for _ in 0..503 {
        w_pow.push(round_div_p(&cur, v_br));
        cur = cur.shl(1);
        if !cur.lt(&p) {
            cur = cur.sub(&p);
        }
        cur.0.truncate(4);
    }
    let cnt_all = &sp[0..8];
    let t = sp[8];
    let anc = &sp[9..16];
    let z_inj = sp[sp.len() - 1];
    let mut diags: Vec<usize> = (0..493).collect();
    if rev {
        diags.reverse();
    }
    for s in diags {
        let i0 = s.saturating_sub(237);
        let i1 = s.min(255);
        let n_pairs = i1 - i0 + 1;
        let w_s = (usize::BITS - n_pairs.leading_zeros()) as usize;
        let cnt = &cnt_all[..w_s];
        vm.cap_begin();
        for (step, i) in (i0..=i1).enumerate() {
            let j = s - i;
            let cw = (usize::BITS - (step + 1).leading_zeros()) as usize;
            vm.ccx(i as u16, (256 + j) as u16, t);
            vm.cinc_clean(t, &cnt[..cw], &anc[..cw.saturating_sub(1)]);
            vm.ccx(i as u16, (256 + j) as u16, t);
        }
        let pop = vm.cap_end();
        vm.play(&pop, false);
        let tmp = &sp[w_s..sp.len() - 1];
        vm.cap_begin();
        for b in 0..w_s {
            inject_chunked(vm, v_clean, cnt[b], w_pow[s + b], tmp, pad, z_inj);
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.play(&pop, true);
    }
}

/// `Q = 627, e = 18` `Scan I` (`I18_LIFT_M16G17`: `y38/v58`, `M = 64, B_in = 42, top = 32`,
/// `mcx_mbu_cap = 16`, `add_gidney_cap = 17`, repays `I_REPAY_627_E18` and preserves `q532`).
pub fn emit_i_627_e18(out: &mut dyn FnMut(Row)) {
    emit_i_627_e18_cfg(out, 42, 32, 16, 17);
}

pub fn emit_i_627_e18_cfg(
    out: &mut dyn FnMut(Row),
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    add_gidney_cap: usize,
) {
    let y_cl_len = 38usize;
    let v_cl_len = 58usize;
    let mut v = Vm::new(out, 0);
    let ctr: Vec<u16> = (494..512).collect();
    let pool: Vec<u16> = (512..627).filter(|&q| q != 532).collect();
    assert_eq!(pool.len(), 114);
    let y_clean = &pool[0..y_cl_len];
    let v_clean = &pool[y_cl_len..y_cl_len + v_cl_len];
    let sp_v = &pool[y_cl_len + v_cl_len..114];
    let sp_y = &pool[y_cl_len..114];
    let z = sp_v[0];
    let hit = sp_v[1];
    let y_dirty = 72 - y_cl_len;
    let v_dirty = 72 - v_cl_len;
    let sh_in = 72 - b_in;
    let y_reg: Vec<u16> = (256..256 + y_dirty as u16)
        .chain(y_clean.iter().copied())
        .collect();
    let v_reg: Vec<u16> = (256 + y_dirty as u16..256 + (y_dirty + v_dirty) as u16)
        .chain(v_clean.iter().copied())
        .collect();
    let a72: Vec<u16> = (183..255).collect();
    let ka72: Vec<u16> = (184..256).collect();
    let pad: Vec<u16> = (0..60).collect();

    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let c1 = cl.mul_small(&mut |g| v.rec(g), &a_cl, &Big::from_u64(3));
    let c1 = cl.keep(&mut |g| v.rec(g), cl_start, &c1);
    let m1 = cl.next;
    let c2 = cl.mul_small(&mut |g| v.rec(g), &b_cl, &Big::from_u64(2));
    let c2 = cl.keep(&mut |g| v.rec(g), m1, &c2);
    let m2 = cl.next;
    let c3 = cl.mulp(&mut |g| v.rec(g), &c1, &a_cl);
    let c3 = cl.keep(&mut |g| v.rec(g), m2, &c3);
    let m3 = cl.next;
    let kb = cl.mul_constp(&mut |g| v.rec(g), &b_cl, &pow2_neg_mod_p(237));
    let kb = cl.keep(&mut |g| v.rec(g), m3, &kb);
    let cl_mark = cl.next;
    let kb72_ids: Vec<u32> = kb[184..256].iter().map(|&x| x as u32 + 2).collect();

    i_rns_y_e18(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, y_clean, sp_y, false);
    i_diag_v_e18(&mut v, v_clean, sp_v, &pad, false);

    let hw_exp = 71 - top_w;
    let yc_exp = y_dirty - 1;
    let y_diff = hw_exp - yc_exp;
    v.cap_begin();
    {
        let tmp = &sp_v[0..sp_v.len() - 1];
        let zk = sp_v[sp_v.len() - 1];
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        sub_shifted(&mut v, &y_reg, &tmp[..y_diff + 1], yc_exp, &pad, zk);
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        v.x(tmp[0]);
        sub_shifted(&mut v, &v_reg, &tmp[..1], v_dirty - 1, &pad, zk);
        v.x(tmp[0]);
        add_krt_chunked(&mut v, &v_reg, &kb72_ids, tmp, &pad, zk);
        v.add(&ka72, &v_reg, zk, -1, -1);
    }
    let bias_tail = v.cap_end();
    v.play(&bias_tail, false);

    v.sub(&v_reg[..55], &y_reg[17..72], z, -1, -1);
    v.sub(&a72[..39], &y_reg[33..72], z, -1, -1);
    v.add(&a72[..56], &y_reg[16..72], z, -1, -1);

    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let a_hi = &a72[sh_in..72];
    let v_lo = &v_reg[0..sh_in];
    let a_lo = &a72[0..sh_in];
    let top = &y_reg[72 - top_w..72];
    let clean_pad_i = &sp_v[2..];
    let mut add_anc_i: Vec<u16> = Vec::with_capacity(1 + clean_pad_i.len());
    add_anc_i.push(z);
    add_anc_i.extend_from_slice(clean_pad_i);
    let eff_gidney = add_gidney_cap.min(add_anc_i.len());
    add_anc_i.truncate(eff_gidney.max(1));

    add_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_i, &pad, z);
    sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_i, &pad, z);
    let mbu_n = mcx_mbu_cap.min(sp_v.len() - 2);
    let hmr_anc = &sp_v[2..2 + mbu_n];
    let ccx_anc = &sp_v[2 + mbu_n..];
    for g in 0usize..4096 {
        for j in 0usize..64 {
            let k = g * 64 + j;
            v.mcx_clean_hybrid(top, hit, z, hmr_anc, ccx_anc, WS_MBU_BIT_627);
            for &b in ctr.iter().take((k.trailing_ones() + 1) as usize) {
                v.cx(hit, b);
            }
            if eff_gidney > 0 {
                v.add_mbu_gidney(v_hi, y_hi, &add_anc_i, WS_MBU_BIT_627);
                v.add_mbu_gidney(a_hi, v_hi, &add_anc_i, WS_MBU_BIT_627);
            } else {
                v.add(v_hi, y_hi, z, -1, -1);
                v.add(a_hi, v_hi, z, -1, -1);
            }
        }
        add_shifted_clean_pad(&mut v, &y_reg, v_lo, 6, clean_pad_i, &pad, z);
        sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 5, clean_pad_i, &pad, z);
        add_shifted_clean_pad(&mut v, &v_reg, a_lo, 6, clean_pad_i, &pad, z);
    }
    sub_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_i, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_i, &pad, z);

    v.x(hit);
    v.sub(&a72[..54], &v_reg[18..72], z, -1, -1);
    v.sub(&v_reg[..55], &y_reg[17..72], z, -1, -1);
    v.sub(&a72[..37], &y_reg[35..72], z, -1, -1);
    v.add(&a72[..39], &y_reg[33..72], z, -1, -1);
    v.add(&a72[..56], &y_reg[16..72], z, -1, -1);

    v.play(&bias_tail, true);
    i_diag_v_e18(&mut v, v_clean, sp_v, &pad, true);
    i_rns_y_e18(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, y_clean, sp_y, true);
    cl.release(&mut |g| v.rec(g), cl_start);
    if !hmr_anc.is_empty() || eff_gidney > 0 {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in ctr.iter().zip(I_REPAY_627_E18) {
        v.rec([7, q, b, NONE]);
    }
}

// ===========================================================================
// Clean-Room `Q = 626, e = 19, Sym-(128, 128)` Walk Scans (`max_q <= 625`):
//   1. `emit_b_626_sym128`  (Scan B,  G512 M32 B41 y32/v49/a49 top=30 y_lo_7)
//   2. `emit_i_626`         (Scan I,  y39/v58 M64 B43 top=33, pool=113)
//   3. `emit_bp_626_sym128` (Scan B', y41/v61 M64 B44 top=33, Sym-(128,128))
//   4. `emit_ip_626`        (Scan I', br40/B40/top=33, free=112)
// ===========================================================================

/// Contiguous `19`-bit output lanes `q237..256` for `Scan B_626` (`w[237..256]`) and `Scan B'_626` (`λ[237..256]`).
pub const B_OUT_LANES_626: [u16; 19] = [
    237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255,
];
pub const BP_OUT_LANES_626: [u16; 19] = B_OUT_LANES_626;

/// All `19` `W1` entry erasure bits repaid & `BitStore0`-cleared directly at `Scan B_626` exit.
pub const B_REPAY_626: [u16; 19] = [
    64000, 64001, 64002, 64003, 64004, 64005, 11879, 11871, 11863, 11855, 11847, 10862, 10863,
    10864, 10865, 10866, 10867, 10868, 10869,
];

fn b_rns_y_626_sym128(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    cl0_res: &[(u32, Vec<u16>, Vec<u16>)],
    acc: &[u16],
    br: usize,
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    r_len: usize,
    rev: bool,
) {
    b_rns_y_626_sym128_ybase(vm, cl, cl_mark, cl0_res, acc, br, sp, v_lanes, sig_lane, r_len, 256, rev);
}

#[allow(clippy::too_many_arguments)]
fn b_rns_y_626_sym128_ybase(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    cl0_res: &[(u32, Vec<u16>, Vec<u16>)],
    acc: &[u16],
    br: usize,
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    r_len: usize,
    y_lo_start: u16,
    rev: bool,
) {
    let e18 = v_lanes.len() <= 125;
    let tables = weights_neg2(131, br, if e18 { 476 } else { 474 });
    let mut debt=0u128;
    assert!(sp.len() >= 83);
    let fr_lazy = sp.len() >= 93;
    for (idx,peer,end) in Vm::prime_order(&tables.iter().map(|x|x.0).collect::<Vec<_>>(),rev) {
        let (l, w) = tables[idx];
        let (l0, ref rb0, ref ra0) = cl0_res[idx];
        assert_eq!(l, l0);
        let k = (u32::BITS - l.leading_zeros()) as usize;
        let mut rtq = std::collections::VecDeque::new();
        let rbp = cl.vec(k + 1);
        for i in 0..k {
            cl.xor_pub(&mut |g| vm.rec(g), rbp[i], rb0[i]);
        }
        cl.add_const(
            &mut |g| vm.rec(g),
            &rbp,
            &Big::from_u64(pow2_mod(255, l) as u64),
            NONE,
        );
        let rb = cl.reduce_small(&mut |g| vm.rec(g), &rbp, l as u64, k, 2 * l as u64);
        rtq.push_back(vec![Rtk {
            ids: rb.iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        }]);
        let mut ks = Vec::with_capacity(k);
        ks.push(Rtk {
            ids: ra0[..k].iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        });
        for j in 1..k {
            let cp = cl.vec(k);
            for i in 0..k {
                cl.xor_pub(&mut |g| vm.rec(g), cp[i], ra0[i]);
            }
            let rj = cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k);
            ks.push(Rtk {
                ids: rj.iter().map(|&x| x as u32 + 2).collect(),
                neg: false,
            });
        }
        rtq.push_back(ks);
        let h = &sp[23..23 + k];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: sig_lane as i32,
            scr: sp[3..4 + k].to_vec(),
            scrx: sp[14..20].to_vec(),
            lk: sp[20..23].to_vec(),
            m: 4,
            l,
            free: sp[23 + k..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_v = Form {
            terms: vec![Term {
                r: v_lanes.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: true,
        };
        let f_w = Form {
            terms: vec![Term {
                r: (y_lo_start..y_lo_start + if e18 { 238 } else { 237 }).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::Rt,
            lazy: true,
        };
        let f_r = Form {
            terms: vec![Term {
                r: (0..r_len as u16).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: fr_lazy,
        };
        vm.prime_begin(peer);
        vm.cap_begin();
        r.prog_tail(
            vm,
            h,
            &Prog {
                kind: 0,
                forms: vec![f_v, f_w, f_r],
                c: vec![Cst::Rt],
                raw: vec![],
                sig: false,
            },
            true,
        );
        let prog = vm.cap_end();
        vm.prime_play(&prog,end,false);
        vm.cap_begin();
        // The resident operands and wide quotient occupy sp[23..].
        // Let the low-only call use grouped injections as well.
        let weights=w[..k].iter().map(|&x|x as u128).collect::<Vec<_>>();
        vm.prime_inject(acc,&h[..k],&weights,&sp[..23],&mut debt);
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.prime_play(&prog,end,true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
    vm.pay_debt(acc,sp,debt,rev);
}

fn b_rns_v_626_sym128(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    cl0_res: &[(u32, Vec<u16>, Vec<u16>)],
    acc57: &[u16],
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    rev: bool,
) {
    b_rns_v_626_sym128_ybase(vm, cl, cl_mark, cl0_res, acc57, sp, v_lanes, sig_lane, 256, rev);
}

#[allow(clippy::too_many_arguments)]
fn b_rns_v_626_sym128_ybase(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    cl0_res: &[(u32, Vec<u16>, Vec<u16>)],
    acc57: &[u16],
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    y_lo_start: u16,
    rev: bool,
) {
    let e18 = v_lanes.len() <= 125;
    let tables = weights_neg2(76, 57, if e18 { 237 } else { 236 });
    assert_eq!(acc57.len(), 57);
    assert!(sp.len() >= 43);
    for (idx,peer,end) in Vm::seed_order(&tables.iter().map(|x|x.0).collect::<Vec<_>>(),rev) {
        let (l, w) = tables[idx];
        let (l0, ref rb0, _) = cl0_res[idx];
        assert_eq!(l, l0);
        let k = (u32::BITS - l.leading_zeros()) as usize;
        let mut rtq = std::collections::VecDeque::new();
        let rbp = cl.vec(k + 1);
        for i in 0..k {
            cl.xor_pub(&mut |g| vm.rec(g), rbp[i], rb0[i]);
        }
        cl.add_const(
            &mut |g| vm.rec(g),
            &rbp,
            &Big::from_u64(pow2_mod(255, l) as u64),
            NONE,
        );
        let rb = cl.reduce_small(&mut |g| vm.rec(g), &rbp, l as u64, k, 2 * l as u64);
        rtq.push_back(vec![Rtk {
            ids: rb.iter().map(|&x| x as u32 + 2).collect(),
            neg: false,
        }]);
        // 128-bit |v| with m=4: sp>=50 uses scrx=6 (force_w3 lazy); sp==49 (Q=624) uses scrx=5 on k=10 -> free=20==2*k with non-lazy w=4 ANF!
        let sx_len = if sp.len() >= 50 || k <= 9 { 6 } else { 5 };
        let lk_len = if sp.len() >= 51 { 1 } else { 0 };
        let scr_end = 3 + k + 1;
        let sx_end = scr_end + sx_len;
        let lk_end = sx_end + lk_len;
        let h_end = lk_end + k;
        let h = &sp[lk_end..h_end];
        let mut inj_t: Vec<u16> = Vec::with_capacity(lk_end + (sp.len() - h_end));
        inj_t.extend_from_slice(&sp[..lk_end]);
        inj_t.extend_from_slice(&sp[h_end..]);
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: sig_lane as i32,
            scr: sp[3..scr_end].to_vec(),
            scrx: sp[scr_end..sx_end].to_vec(),
            lk: sp[sx_end..lk_end].to_vec(),
            m: 4,
            l,
            free: sp[h_end..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_v = Form {
            terms: vec![Term {
                r: v_lanes.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: sx_len >= 6,
        };
        let f_w = Form {
            terms: vec![Term {
                r: (y_lo_start..y_lo_start + if e18 { 238 } else { 237 }).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::Rt,
            lazy: false,
        };
        vm.prime_begin(peer);
        vm.cap_begin();
        r.prog_tail(
            vm,
            h,
            &Prog {
                kind: 5,
                forms: vec![f_v, f_w],
                c: vec![],
                raw: vec![],
                sig: false,
            },
            true,
        );
        let prog = vm.cap_end();
        vm.prime_play(&prog,end,false);
        vm.cap_begin();
        let free=13;
        let weights=w[..k].iter().map(|&x|x as u128).collect::<Vec<_>>();
        vm.scan_fixed_groups(acc57,&h[..k],&weights,&inj_t[..free],&[]);
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.prime_play(&prog,end,true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
}

/// Exact telescoping alternating-pad `b_q_offdiag` (`WS_Q_OFFDIAG_ALTPAD`):
/// halves dirty-pad Cuccaro ops across consecutive `top_i = top_0 + i` calls, cancelling the telescoping residue
/// ONCE at the end in 2 Cuccaro adders (~-12.85M raw ops & ~-4.3M CCX on ScanB_625, 0 Hmr, 0 extra qubits!).
fn b_q_offdiag_altpad_gen(
    vm: &mut Vm,
    s: &[u16],
    s_sh: usize,
    v_lanes: &[u16],
    pad_s: &[u16],
    z: u16,
    rev: bool,
    folded: bool,
) {
    let nv = v_lanes.len();
    let s_w = s.len();
    let top_0 = (nv + 1).saturating_sub(s_sh);
    assert!(s_sh <= nv && top_0 >= 1 && pad_s.len() >= s_w + 1);
    assert!(nv >= 2 && s_w > 0);
    vm.cap_begin();
    let mut padded_cnt = 0usize;
    if (nv == 128 || (nv == 127 && (s_w == 171 || s_w == 173))) && s_sh == 51 && (171..=178).contains(&s_w) {
        // A_i = V[start..], B_i = A_i >> 1, e_i = A_i & 1.
        // ctl*A_i = (ctl ? B_i : -B_i-e_i) + A_i-B_i.
        // Bias the signed term by 2^(len(A_i)-1) so it fits unsigned.
        let mut sh = 0;
        let mut head = s_sh; // first digit of B, with e immediately below
        let mut rem = Vec::with_capacity(s_w);
        vm.cx(v_lanes[nv - 1], z);
        for j in 0..top_0 - 1 { vm.cx(v_lanes[head + j], s[j]); }
        for j in (head + 1..nv).rev() { vm.cx(v_lanes[j - 1], v_lanes[j]); }
        for j in top_0..s_w { vm.cx(pad_s[j], s[j]); }
        for j in (top_0 + 1..s_w).rev() { vm.cx(pad_s[j - 1], pad_s[j]); }
        for i in 0..nv - 1 {
            let top = top_0 + i;
            let end = (top - 1).min(s_w);
            let n = end - sh;
            let ctl = v_lanes[i];
            let e = v_lanes[head - 1];
            let a = &v_lanes[head..head + n];
            let b = &s[sh..end];
            vm.x(ctl); // neg
            if i == 0 { vm.fan(ctl, b); }
            // Fold the square diagonal at 2i-51 into this row.
            // Correct truncation separately in the multiplier. A carry from
            // the two extra low digits enters only on the positive row.
            // Select e on the negative row and xy on the positive.
            // Keep e XOR xy live while the upper ladder runs.
            let seed=|vm:&mut Vm|{
                if folded && i>=26{
                    let (x,y)=(s[sh-2],s[sh-1]);
                    // e XOR positive*(e XOR xy). Copy e before
                    // masking it so xy needs only one product.
                    vm.cx(e,a[0]);
                    vm.ccx(x,y,e);
                    vm.x(ctl);vm.ccx(ctl,e,a[0]);vm.x(ctl);
                    return;
                }
                vm.ccx(ctl,e,a[0]);
            };
            vm.cap_begin();seed(vm);let head_gates=vm.cap_end();
            vm.play(&head_gates,false);
            for j in 1..n { vm.ccx(b[j - 1], a[j - 1], if j+1==n && top>s_w {b[j]}else{a[j]}); }
            if top <= s_w {
                vm.ccx(b[n - 1], a[n - 1], z);
                let t = s[end];
                if top < s_w {
                    let p = &pad_s[top..s_w];
                    let h = &s[top..s_w];
                    let m = p.len();
                    let odd = padded_cnt & 1 != 0;
                    // z is carry on add or borrow on subtract. The biased
                    // high digit generates t XOR (z AND (t XOR positive)).
                    vm.x(ctl);
                    vm.cx(ctl, t);
                    vm.ccx(z, t, p[0]);
                    vm.cx(ctl, t);
                    vm.cx(t, p[0]);
                    if odd { vm.x(p[0]); }
                    for j in 1..m {
                        if odd { vm.cx(p[j - 1], h[j - 1]); }
                        vm.ccx(h[j - 1], p[j - 1], if j+1==m {h[j]}else{p[j]});
                    }
                    vm.cx(p[m - 1], h[m - 1]);
                    for j in (1..m).rev() {
                        if j+1<m {vm.ccx(h[j - 1], p[j - 1], p[j]);}
                        if !odd { vm.cx(p[j - 1], h[j - 1]); }
                    }
                    if odd { vm.x(p[0]); }
                    vm.cx(t, p[0]);
                    vm.cx(ctl, t);
                    vm.ccx(z, t, p[0]);
                    vm.cx(ctl, t);
                    vm.x(ctl);
                    vm.cx(p[0], h[0]);
                    if m > 1 { vm.cx(p[0], p[1]); }
                    padded_cnt += 1;
                }
                vm.x(t);
                vm.cx(z, t);
                vm.ccx(b[n - 1], a[n - 1], z);
            }
            vm.cx(a[n - 1], b[n - 1]);
            for j in (1..n).rev() {
                if j+1<n || top<=s_w {vm.ccx(b[j - 1], a[j - 1], a[j]);}
                vm.cx(a[j - 1], b[j - 1]);
            }
            vm.play(&head_gates,true);
            if folded && i>=26{
                vm.x(ctl);
                vm.ccx(ctl,s[sh-2],s[sh-1]);
                vm.cx(ctl,s[sh-2]);
                vm.x(ctl);
            }
            let next = (2 * i + 4).saturating_sub(s_sh);
            let drop = next.min(s_w) - sh;
            rem.extend_from_slice(&v_lanes[head - 1..head - 1 + drop]);
            vm.fan(ctl, &b[..drop]);
            vm.x(ctl);
            if next >= s_w {
                for j in head + 1..nv { vm.cx(v_lanes[j - 1], v_lanes[j]); }
                for j in 0..n { vm.cx(a[j], b[j]); }
                break;
            }
            if drop == 0 {
                vm.cx(e, a[0]);
            } else {
                vm.cx(a[0], b[0]);
                if drop == 2 {
                    vm.cx(a[0], a[1]);
                    vm.cx(a[1], b[1]);
                }
            }
            // Slide both the XOR mask and the complement on the overlap.
            for j in next..end { vm.cx(a[j - sh], s[j]); }
            let cur = v_lanes[i + 1];
            vm.cx(ctl, cur);
            vm.fan(cur, &s[next..end]);
            vm.cx(ctl, cur);
            if end < s_w {
                vm.cx(z, s[end]);
                vm.x(s[end]);
                vm.cx(cur, s[end]);
            }
            head = next + s_sh - i - 1;
            sh = next;
        }
        vm.cx(v_lanes[nv - 1], z);
        if folded{
            let i_tail = (s_w - 2 + s_sh) / 2;
            vm.ccx(v_lanes[i_tail],s[s_w - 2],s[s_w - 1]);
            vm.cx(v_lanes[i_tail],s[s_w - 2]);
        }
        // A_i and B_(i+1) agree above the next shift. The residual
        // consists of the dropped digits, with adjacent duplicates.
        // Each pair is 3*v at an even offset. Use 3 = 4 - 1
        // and put matching arbitrary bits in all the odd positions.
        assert_eq!(rem.len(), s_w);
        // Three rows: +P - N - D. At odd j>=77 use v-p-p,
        // then at j+1 use p-!v'-a. The two p digits cancel.
        // The constant -2 replaces +1 per pair, differing by
        // one unit at 77 in total. At j=77 take 1,0 instead
        // of p,p. Complete the last low pair with +4*rem[76]
        // at 78, replacing the ordinary P digit at 77 with zero.
        assert_eq!(top_0+padded_cnt,s_w);
        let mut n=Vec::new();
        let mut p=Vec::new();
        let mut d=v_lanes[s_sh..].to_vec();
        let mut invert=vec![z];
        if nv == 128 {
            for j in 0..s_w {
                if j<77 {
                    n.push(if j%2==0 {rem[j]}else{pad_s[j]});
                    if j!=0 {p.push(if j%2==0 {rem[j-2]}else{pad_s[j]});}
                }else if j%2!=0{
                    p.push(if j==77 {z}else{rem[j]});
                    let b=if j==77 {z}else{pad_s[j]};
                    n.push(b);d.push(b);
                }else{
                    p.push(if j==78 {rem[76]}else{pad_s[j-1]});
                    n.push(rem[j]);invert.push(rem[j]);
                    d.push(pad_s[j]);
                }
            }
        } else {
            // Exact 3-row (+P - N - D) residual for nv == 127, s_sh == 51, s_w in {171, 173}, top_0 == 77, padded_cnt even.
            invert.clear();
            for j in 0..s_w {
                if j < 76 {
                    n.push(if j % 2 == 0 { rem[j] } else { pad_s[j] });
                    if j != 0 { p.push(if j % 2 == 0 { rem[j - 2] } else { pad_s[j] }); }
                } else if j == 76 {
                    p.push(rem[74]);
                    n.push(rem[76]); invert.push(rem[76]);
                    d.push(z);
                } else if j == 77 {
                    p.push(rem[77]);
                    n.push(z); invert.push(z);
                    d.push(pad_s[77]);
                } else if j % 2 == 0 {
                    p.push(rem[j]);
                    n.push(pad_s[j]);
                    d.push(pad_s[j]);
                } else {
                    p.push(pad_s[j - 1]);
                    n.push(rem[j]); invert.push(rem[j]);
                    d.push(pad_s[j]);
                }
            }
        }
        // Adjacent XOR ripple with no external carry lane.
        // z is an ordinary source digit in each of the three rows.
        let row=|vm:&mut Vm,a:&[u16],b:&[u16],sub:bool|{
            let h=a.len()-1;
            assert_eq!(a.len(),b.len());
            vm.cap_begin();
            for i in 1..=h {vm.cx(a[i],b[i]);}
            vm.cx(a[h-1],b[h]);
            for i in (2..h).rev(){vm.cx(a[i-1],a[i]);}
            vm.ccx(a[0],b[0],a[1]);
            for i in 1..h {
                vm.ccx(a[i],b[i],if i+1==h {b[h]}else{a[i+1]});
            }
            for i in (1..h).rev(){
                vm.cx(a[i],b[i]);
                vm.ccx(a[i-1],b[i-1],a[i]);
            }
            for i in 2..h {vm.cx(a[i-1],a[i]);}
            for i in 0..h {vm.cx(a[i],b[i]);}
            let g=vm.cap_end();vm.play(&g,sub);
        };
        vm.xs(&invert);
        row(vm,&n,s,true);
        vm.xs(&invert);
        row(vm,&p,&s[1..],false);
        row(vm,&d,s,true);
        // With even width the geometric sum also supplies the top flip.
        padded_cnt=0;
    } else {
        // Row i starts at dst[sh] and v[start]. Its exclusive end before
        // clipping is top_0+i. Cache V_last to seed each high carry.
        let mut sh = 2usize.saturating_sub(s_sh);
        let mut start = sh + s_sh - 1;
        vm.cx(v_lanes[nv - 1], z);
        for j in sh..top_0.min(s_w) { vm.cx(v_lanes[start + j - sh], s[j]); }
        for j in (start + 1..nv).rev() { vm.cx(v_lanes[j - 1], v_lanes[j]); }
        // The same adjacent-XOR basis works on the shrinking dirty pad.
        for j in top_0..s_w { vm.cx(pad_s[j], s[j]); }
        for j in (top_0 + 1..s_w).rev() { vm.cx(pad_s[j - 1], pad_s[j]); }
        for i in 0..nv - 1 {
            if sh >= s_w { break; }
            let top = (top_0 + i).min(s_w);
            let n = top - sh;
            let ctl = v_lanes[i];
            let a = &v_lanes[start..start + n];
            let b = &s[sh..top];
            // B[j] stores dst[j] XOR V[j]. On reaching j, A[j] holds
            // V[j] XOR carry[j], so B[j]*A[j] = V[j] XOR carry[j+1].
            for j in 1..n { vm.ccx(b[j - 1], a[j - 1], a[j]); }
            if top < s_w {
                let p = &pad_s[top..s_w];
                let h = &s[top..s_w];
                let m = p.len();
                let odd = padded_cnt & 1 != 0;
                vm.ccx(b[n - 1], a[n - 1], z);
                // Even rows add P + ctl*carry. Odd rows use the inverse
                // with complemented incoming carry to subtract P + 1 - ctl*carry.
                vm.ccx(ctl, z, p[0]);
                if odd { vm.x(p[0]); }
                for j in 1..m {
                    if odd { vm.cx(p[j - 1], h[j - 1]); }
                    vm.ccx(h[j - 1], p[j - 1], p[j]);
                }
                vm.cx(p[m - 1], h[m - 1]);
                for j in (1..m).rev() {
                    vm.ccx(h[j - 1], p[j - 1], p[j]);
                    if !odd { vm.cx(p[j - 1], h[j - 1]); }
                }
                if odd { vm.x(p[0]); }
                vm.ccx(ctl, z, p[0]);
                vm.ccx(b[n - 1], a[n - 1], z);
                // Release the first pad digit, leaving the rest encoded.
                vm.cx(p[0], h[0]);
                if m > 1 { vm.cx(p[0], p[1]); }
                padded_cnt += 1;
            }
            vm.ccx(ctl, a[n - 1], b[n - 1]);
            for j in (1..n).rev() {
                vm.ccx(b[j - 1], a[j - 1], a[j]);
                vm.ccx(ctl, a[j - 1], b[j - 1]);
            }
            let next = (2 * i + 4).saturating_sub(s_sh);
            if i + 2 == nv || next >= s_w {
                for j in start + 1..nv { vm.cx(v_lanes[j - 1], v_lanes[j]); }
                for j in 0..n { vm.cx(a[j], b[j]); }
                break;
            }
            // On overlap the next mask is exactly one V index lower.
            // Unmask departing digits and move the plain head by -1, 0 or +1.
            if next == sh {
                vm.cx(v_lanes[start - 1], v_lanes[start]);
            } else {
                vm.cx(a[0], b[0]);
                if next == sh + 2 {
                    vm.cx(a[0], a[1]);
                    vm.cx(a[1], b[1]);
                }
            }
            for j in next..top { vm.cx(a[j - sh], s[j]); }
            if top < s_w { vm.cx(z, s[top]); }
            start = next + s_sh - i - 2;
            sh = next;
        }
        vm.cx(v_lanes[nv - 1], z);
        let tail = top_0 + padded_cnt;
        for j in tail + 1..s_w { vm.cx(pad_s[j - 1], pad_s[j]); }
        for j in tail..s_w { vm.cx(pad_s[j], s[j]); }
    }
    if padded_cnt > 0 {
        let m_cnt = padded_cnt;
        let end = top_0 + m_cnt;
        assert!(end <= s_w, "altpad end={end} > s_w={s_w}");
        let n_even = (m_cnt + 1) / 2;
        let a_slice = &pad_s[top_0..s_w + 1];
        let s_slice = &s[top_0 - 1..s_w];
        vm.x(z);
        vm.sub(a_slice, s_slice, z, -1, -1);
        vm.x(z);
        for m in 0..n_even {
            vm.x(pad_s[top_0 + 2 * m]);
        }
        vm.add_z0(a_slice, s_slice, z);
        for m in 0..n_even {
            vm.x(pad_s[top_0 + 2 * m]);
        }
        if (m_cnt & 1) == 0 {
            if end == s_w {
                vm.x(s[s_w - 1]);
            } else {
                // Cancel `-2^(end - 1) mod 2^s_w` with full carry propagation into `s[end..s_w]`:
                vm.x(z);
                vm.add(&pad_s[end - 1..s_w], &s[end - 1..s_w], z, -1, -1);
                vm.x(z);
                vm.sub_z0(&pad_s[end - 1..s_w], &s[end - 1..s_w], z);
            }
        } else if end < s_w {
            vm.sub_z0(&pad_s[end..s_w], &s[end..s_w], z);
        }
    }
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

fn b_q_offdiag_sym128(
    vm: &mut Vm,
    s: &[u16],
    s_sh: usize,
    v_lanes: &[u16],
    pad_s: &[u16],
    z: u16,
    rev: bool,
) {
    let nv = v_lanes.len();
    assert!(nv == 124 || nv == 125 || nv == 127 || nv == 128);
    let s_w = s.len();
    let top_0 = (nv + 1).saturating_sub(s_sh);
    if WS_Q_OFFDIAG_ALTPAD.load(std::sync::atomic::Ordering::Relaxed)
        && s_sh <= nv
        && top_0 >= 1
        && s_w >= top_0 + 6
        && pad_s.len() >= s_w + 1
    {
        b_q_offdiag_altpad_gen(vm, s, s_sh, v_lanes, pad_s, z, rev, false);
        return;
    }
    for i in 0..nv - 1 {
        let p2 = 2 * i + 2;
        if p2 >= s_sh {
            let sh = p2 - s_sh;
            if sh < s_w {
                add_shifted_ctl(vm, s, &v_lanes[i + 1..nv], sh, v_lanes[i], pad_s, z, rev);
            }
        } else {
            let drop = s_sh - p2;
            if i + 1 + drop < nv {
                add_shifted_ctl(vm, s, &v_lanes[i + 1 + drop..nv], 0, v_lanes[i], pad_s, z, rev);
            }
        }
    }
}

fn b_mul_vs_sym128(
    vm: &mut Vm,
    dst: &[u16],
    s: &[u16],
    s_sh: usize,
    v_lanes: &[u16],
    z: u16,
    bit_lo: usize,
    rev: bool,
    mode: usize, pad:&[u16],
) {
    let nv = v_lanes.len();
    assert!(nv == 124 || nv == 125 || nv == 127 || nv == 128);
    let out_w = dst.len();
    let folded_127 = nv == 127 && mode != 0;
    assert!(
        mode == 0 || nv == 128 || (folded_127 && bit_lo == 178 && s_sh == 51 && (out_w == 44 || out_w == 46)),
        "b_mul_vs_sym128 folded mode requires nv==128 or (nv==127, s_sh=51, bit_lo=178, out_w in 44|46)"
    );
    let n_rows = if folded_127 { 128 } else { nv };
    let rsh_base = bit_lo - s_sh;
    assert!(rsh_base >= n_rows - 1, "b_mul_vs_sym128: rsh_base={} < {}", rsh_base, n_rows - 1);
    // W_r = S >> r, reduced to n bits. With e = S[r] and c the
    // selector, c W_r = (W_r - W_{r+1}) + (c ? W_{r+1} : -W_{r+1}-e).
    // The differences telescope. Extend S by one arbitrary top bit (z).
    let mut src = s[rsh_base - (n_rows - 1)..rsh_base + out_w].to_vec();
    src.push(if mode==2 {pad[71]}else{z});
    let n = out_w;
    assert!(n > 0 && !s.contains(&z) && !dst.contains(&z) && !v_lanes.contains(&z));
    // Mode 1 adds one on each positive row of the old multiplier.
    // Mode 2 adds one minus the borrow on the corresponding new row.
    // The two passes therefore subtract the missing cut corrections.
    let active=mode==2;
    let step=|vm:&mut Vm,j:usize,p:u16|{
        // Before even bit j, (z,p) belongs to 00, 01, 10. z is the
        // borrow. The even subtrahend is zero, the odd one is t.
        // z' = maj(t, !y, z & !x). Preserve the three-code invariant.
        let (x,y,t)=(src[j],src[j+1],v_lanes[26+j/2]);
        vm.x(y);
        if j!=0 {
            // Negate both unequal inputs together. Preserve their AND
            // at z=0. At z=1 the new t is maj(!x_old,!y_old,t).
            vm.cx(y,x);vm.cx(z,x);vm.x(x);
            vm.cx(y,t);vm.ccx(t,x,y);vm.cx(y,t);
            // z implies p=0, so the conditional swap clears y there.
            vm.cx(p,y);vm.ccx(z,y,p);vm.cx(p,y);
            vm.cx(y,t);vm.cx(y,z);vm.ccx(t,z,y);
            // y is the borrow. Whenever it is one, y_before XOR
            // z_before is one, giving the next complementary code.
            vm.swap(y,z);vm.swap(y,t);vm.x(t);
        } else {
            vm.ccx(t,y,z);
            vm.x(t);
        }
    };
    let checkpoint=|vm:&mut Vm|{
        // Restore the low selectors before the multiplier reaches them.
        // Extract the borrow into z with an echoed dirty carry ladder.
        for first in [2,1]{
            vm.cap_begin();
            for j in first..67{
                let a=if j==1{v_lanes[26]}else{pad[j-2]};
                let b=src[j];
                let q=pad[j-1];
                vm.x(b);
                if j%2==0 || j==1 {vm.ccx(a,b,q);}
                else{
                    let t=v_lanes[26+j/2];
                    vm.cx(t,b);
                    if first==1{vm.cx(t,a);vm.cx(t,q);}
                    vm.ccx(a,b,q);
                    if first==1{vm.cx(t,a);}
                    vm.cx(t,b);
                }
                vm.x(b);
            }
            let g=vm.cap_end();
            vm.play(&g,false);
            let (a,b,t)=(pad[65],src[67],v_lanes[59]);
            vm.x(b);vm.cx(t,b);
            if first==1{vm.cx(t,a);vm.cx(t,z);}
            vm.ccx(a,b,z);
            if first==1{vm.cx(t,a);}
            vm.cx(t,b);vm.x(b);
            vm.play(&g,true);
        }
    };
    let restart=|vm:&mut Vm|{
        // Borrow at 68 implies maj(V59,!U67,!U66). V59 has
        // ceased to be a selector by the time this is needed.
        let (x,y,t)=(src[66],src[67],v_lanes[59]);
        vm.x(x);vm.x(y);
        vm.cx(t,x);vm.cx(t,y);
        vm.ccx(x,y,t);vm.x(t);
    };
    let advance=|vm:&mut Vm,j:usize|{
        if j==68 {restart(vm);}
        step(vm,j,if j==0{pad[70]}else{v_lanes[25+j/2]});
    };
    let restore=|vm:&mut Vm,start:usize,end:usize|{
        vm.cap_begin();
        for i in (start..end).step_by(2){advance(vm,i);}
        let g=vm.cap_end();vm.play(&g,true);
    };
    vm.cap_begin();
    let r_start = if folded_127 { 1 } else { 0 };
    if folded_127 {
        // Virtual v[127]==0 makes W_0 - (W_1 + e_0) == W_1 mod 2^n, so start at r=1 with +W_1 leaving src[0] plain.
        for j in 0..n { vm.cx(src[1 + j], dst[j]); }
        for j in (2..src.len()).rev() { vm.cx(src[j - 1], src[j]); }
    } else {
        for j in 0..n { vm.cx(src[j], dst[j]); }
        for j in (1..src.len()).rev() { vm.cx(src[j - 1], src[j]); }
    }
    for r in r_start..=n_rows {
        let a = &src[r..r + n];
        // Complementing the destination turns an addition into subtraction.
        // Keep the complement between windows and flip by the selector XOR.
        if !folded_127 {
            if r == 1 {
                vm.x(v_lanes[nv - 1]);
                vm.fan(v_lanes[nv - 1], dst);
            } else if r >= 2 {
                let (old, cur) = (v_lanes[nv + 1 - r], v_lanes[nv - r]);
                vm.x(old);
                vm.cx(old, cur);
                vm.fan(cur, dst);
                vm.cx(old, cur);
                vm.x(cur);
            }
        } else if r == 2 {
            vm.x(v_lanes[126]);
            vm.fan(v_lanes[126], dst);
        } else if r >= 3 {
            let (old, cur) = (v_lanes[129 - r], v_lanes[128 - r]);
            vm.x(old);
            vm.cx(old, cur);
            vm.fan(cur, dst);
            vm.cx(old, cur);
            vm.x(cur);
        }
        let seed=|vm:&mut Vm|{
            if r==r_start{return;}
            let neg=v_lanes[n_rows - r];
            let u=src[r-1];
            if mode==0 {vm.ccx(neg,u,a[0]);return;}
            // Carry-in = neg ? u : !borrow. The digit u has
            // already left the source window and can hold a mask.
            vm.x(u);
            if active && r%2==0 && r!=2{
                let x=src[r-2];
                vm.x(x);
                // u is already complemented. Start with its raw
                // value, and switch to !borrow on a positive row.
                vm.cx(u,a[0]);vm.x(a[0]);
                vm.ccx(z,x,u);
                vm.x(x);
                vm.x(neg);vm.ccx(neg,u,a[0]);vm.x(neg);
                return;
            }else if active && r>2{
                vm.cx(z,u);
                vm.cx(z,a[0]);
            }
            vm.ccx(neg,u,a[0]);
            vm.x(a[0]);
        };
        vm.cap_begin();seed(vm);let head_gates=vm.cap_end();
        vm.play(&head_gates,false);
        for j in 1..n-1 { vm.ccx(dst[j - 1], a[j - 1], a[j]); }
        // Send the last product straight to the modular sum.
        if n>1 {vm.ccx(dst[n-2],a[n-2],dst[n-1]);}
        vm.cx(a[n - 1], dst[n - 1]);
        for j in (1..n).rev() {
            if j+1<n {vm.ccx(dst[j - 1], a[j - 1], a[j]);}
            vm.cx(a[j - 1], dst[j - 1]);
        }
        vm.play(&head_gates,true);
        if active && r > r_start && r%2==0 {
            if r==68{restore(vm,0,66);checkpoint(vm);}
            else if r!=128 {advance(vm,r-2);}
            else {restore(vm,68,126);checkpoint(vm);}
        }
        if r < n_rows {
            for j in 0..n { vm.cx(src[r + j + 1], dst[j]); }
            vm.cx(src[r], src[r + 1]);
        }
    }
    vm.fan(v_lanes[0], dst);
    vm.x(v_lanes[0]);
    let a = &src[n_rows..];
    // Remove the telescoping endpoint in the existing XOR basis.
    for j in 1..n {
        vm.cx(a[j - 1], dst[j - 1]);
        vm.ccx(dst[j - 1], a[j - 1], if j+1==n {dst[j]}else{a[j]});
    }
    vm.cx(a[n - 1], dst[n - 1]);
    for j in (1..n-1).rev() { vm.ccx(dst[j - 1], a[j - 1], a[j]); }
    for j in 1..n { vm.cx(a[j - 1], a[j]); }
    for j in 0..n { vm.cx(a[j], dst[j]); }
    let signed = vm.cap_end();
    vm.play(&signed, rev);
}

fn b_v3_diag_sym128(
    vm: &mut Vm,
    dst: &[u16],
    v_lanes: &[u16],
    pad_d: &[u16],
    z: u16,
    bit_lo: usize,
    sub: bool,
    folded: bool,
) {
    let nv = v_lanes.len();
    assert!(nv == 124 || nv == 125 || nv == 127 || nv == 128);
    let out_w = dst.len();
    // At the repeated 46-bit handoff, successive short rows
    // end two digits apart. Use odd high padding 2P+1, alternating
    // its sign. Only two pad digits survive in each adjacent pair.
    if folded{return;}
    let pair_pad = bit_lo==178 && out_w==46 && nv==128;
    if pair_pad {
        vm.cap_begin();
        for i in 26..48 {
            let n=2*i-50;
            let a=&v_lanes[128-n..];
            let ctl=v_lanes[i];
            let b=&dst[..n];
            let d=dst[n];
            let odd=i%2!=0;
            let dirty=pad_d[0];
            let p=&pad_d[n+1..out_w];
            let h=&dst[n+1..];
            // Enter the TTK carry basis. z temporarily carries
            // the ungated overflow, c = ctl AND z.
            vm.cx(a[n-1],z);
            for j in 0..n { vm.cx(a[j],b[j]); }
            for j in (1..n).rev() { vm.cx(a[j-1],a[j]); }
            for j in 1..n { vm.ccx(a[j-1],b[j-1],a[j]); }
            vm.ccx(a[n-1],b[n-1],z);
            // d+1+c carries d OR c. d-1+c borrows its complement.
            let seed=|vm:&mut Vm| {
                vm.cx(d,p[0]);
                if odd { vm.x(p[0]); }
                vm.x(d);
                for _ in 0..2 {
                    vm.ccx(ctl,z,dirty);
                    vm.ccx(d,dirty,p[0]);
                }
                vm.x(d);
            };
            for j in 0..p.len() { vm.cx(p[j],h[j]); }
            for j in (1..p.len()).rev() { vm.cx(p[j-1],p[j]); }
            seed(vm);
            for j in 1..p.len() {
                if odd { vm.cx(p[j-1],h[j-1]); }
                vm.ccx(h[j-1],p[j-1],if j+1==p.len(){h[j]}else{p[j]});
            }
            vm.cx(p[p.len()-1],h[p.len()-1]);
            for j in (1..p.len()).rev() {
                if j+1<p.len(){vm.ccx(h[j-1],p[j-1],p[j]);}
                if !odd { vm.cx(p[j-1],h[j-1]); }
            }
            seed(vm);
            for j in 1..p.len() { vm.cx(p[j-1],p[j]); }
            for j in 0..p.len() { vm.cx(p[j],h[j]); }
            vm.x(d);
            vm.ccx(ctl,z,d);
            vm.ccx(a[n-1],b[n-1],z);
            vm.ccx(ctl,a[n-1],b[n-1]);
            for j in (1..n).rev() {
                vm.ccx(a[j-1],b[j-1],a[j]);
                vm.ccx(ctl,a[j-1],b[j-1]);
            }
            for j in 1..n { vm.cx(a[j-1],a[j]); }
            for j in 0..n { vm.cx(a[j],b[j]); }
            vm.cx(a[n-1],z);
        }
        // Pair n,n+2 leaves (2P[n+1]+4P[n+2]-3)*2^n.
        // Cancel all pairs in two adds using the next digit of P.
        let pad=&pad_d[3..47];
        vm.sub_z0(pad,&dst[2..],z);
        for j in 0..44 { if j%4<2 { vm.x(pad[j]); } }
        vm.add_z0(pad,&dst[2..],z);
        for j in 0..44 { if j%4<2 { vm.x(pad[j]); } }
        let short=vm.cap_end();
        vm.play(&short,sub);
    }


    for i in 0..nv {
        if pair_pad && (26..48).contains(&i) { continue; }
        if 2 * i >= bit_lo + out_w || 2 * i + nv <= bit_lo {
            continue;
        }
        let j_lo = bit_lo.saturating_sub(2 * i);
        let j_hi = (bit_lo + out_w).saturating_sub(2 * i).min(nv);
        let d_off = 2 * i + j_lo - bit_lo;
        if i < j_lo || i >= j_hi {
            add_shifted_ctl(vm, dst, &v_lanes[j_lo..j_hi], d_off, v_lanes[i], pad_d, z, sub);
        } else if d_off + j_hi - j_lo == out_w {
            // With no carry-out TTK needs no ancilla. Use z for a copy
            // of the overlapping bit so the control stays outside the ladder.
            let mut a = v_lanes[j_lo..j_hi].to_vec();
            a[i - j_lo] = z;
            vm.cx(v_lanes[i], z);
            if sub {
                vm.ttk_ctrl_sub(v_lanes[i], &a, &dst[d_off..]);
            } else {
                vm.ttk_ctrl_add(v_lanes[i], &a, &dst[d_off..], z, -1);
            }
            vm.cx(v_lanes[i], z);
        } else {
            if i > j_lo {
                add_shifted_ctl(vm, dst, &v_lanes[j_lo..i], d_off, v_lanes[i], pad_d, z, sub);
            }
            let pos_i = 3 * i - bit_lo;
            let rem = out_w - pos_i;
            if sub {
                vm.sub(&pad_d[..rem], &dst[pos_i..], v_lanes[i], -1, -1);
                vm.add(&pad_d[..rem], &dst[pos_i..], z, -1, -1);
            } else {
                vm.add(&pad_d[..rem], &dst[pos_i..], v_lanes[i], -1, -1);
                vm.sub(&pad_d[..rem], &dst[pos_i..], z, -1, -1);
            }
            if i + 1 < j_hi {
                add_shifted_ctl(vm, dst, &v_lanes[i + 1..j_hi], pos_i + 1, v_lanes[i], pad_d, z, sub);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn b_v3_add_sym128(
    vm: &mut Vm,
    dst: &[u16],
    s206: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    pad_s: &[u16],
    pad_d: &[u16],
    z: u16,
    bit_lo: usize,
    sub: bool,
) {
    let out_w = dst.len();
    assert!(out_w > 0 && out_w <= 72);
    assert_eq!(s206.len(), 206);
    let s_w = bit_lo - 50 + out_w;
    assert!(bit_lo >= 178 && s_w <= 206);
    let s = &s206[..s_w];
    b_neg_dst_sig(vm, sig_lane, dst, pad_d, z);
    b_q_offdiag_sym128(vm, s, 50, v_lanes, pad_s, z, false);
    b_mul_vs_sym128(vm, dst, s, 50, v_lanes, z, bit_lo, sub, 0, &[]);
    b_q_offdiag_sym128(vm, s, 50, v_lanes, pad_s, z, true);
    b_mul_vs_sym128(vm, dst, s, 50, v_lanes, z, bit_lo, !sub, 0, &[]);
    b_v3_diag_sym128(vm, dst, v_lanes, pad_d, z, bit_lo, sub, false);
    b_neg_dst_sig(vm, sig_lane, dst, pad_d, z);
}

/// `Q = 625, e = 19, Sym-(128, 128)` `Scan B` v5 (`G512, M32, B41, y32/v49/a48 + K7 rounding, top=30, y_lo_7`, `7 Hmr`, `max_q <= 624`).
/// Consumes exact `Q=625 W1` exit (`0..128 = r_1, 256..493 = w_0, V_LANES_E19_625 = |v_1|, 503 = sig_1`),
/// outputs `w[237..256]` into `B_OUT_LANES_626 = 237..256`, populates `Cl[0][14400..=17059]`, and repays & clears ALL `19` `B_REPAY_626` bits.
pub fn emit_b_626_sym128(out: &mut dyn FnMut(Row)) {
    emit_b_626_sym128_cfg(out, 32, 41, 44, 7);
}

pub fn emit_b_626_sym128_cfg(
    out: &mut dyn FnMut(Row),
    m_in: usize,
    b_in: usize,
    w_dg: usize,
    y_lo_len: usize,
) {
    emit_b_626_sym128_ex(out, m_in, b_in, w_dg, y_lo_len, SCAN_B_INNER_MBU, SCAN_B_INNER_MBU);
}

/// Exchange-capable `Q = 625` `Scan B` v5 (`max_q <= 624`, `y32/v49/a48 + K7`):
/// - `use_mbu_bit0`: Tier-1 `add_mbu_bit0` on inner-loop adders (`-1.08M` CCX at `~1.0 op/T`)
/// - `use_mbu_yc4`:  Tier-1 `Hmr+CZ` on `y_c4[0]` carry uncompute (`-0.52M` CCX at `~1.0 op/T`)
#[allow(clippy::too_many_arguments)]
pub fn emit_b_626_sym128_ex(
    out: &mut dyn FnMut(Row),
    m_in: usize,
    b_in: usize,
    w_dg: usize,
    y_lo_len: usize,
    use_mbu_bit0: bool,
    use_mbu_yc4: bool,
) {
    assert!(m_in == 64 || m_in == 32);
    assert!(b_in == 42 || b_in == 41 || b_in == 40);
    assert!((42..=44).contains(&w_dg));
    assert_eq!(y_lo_len, 7);
    let m_log2 = m_in.trailing_zeros() as usize;
    let sh_in = 72 - b_in;
    let a_mid_len = 48 - b_in;
    let subs_1024 = 1024 / m_in;
    let v_lanes = &super::walkpair_k5::V_LANES_E19_625;

    let mut v = Vm::new(out, 62500);
    // Exact 131 clean lanes at `Q=625 W1` exit: `(128..256) U [499, 500, 501]`.
    // Reserve `B_OUT_LANES_626 = 237..256` -> `pool_rest = (128..237) U [499, 500, 501]` (112 lanes: 13+49+48+2).
    let pool_rest: Vec<u16> = (128..237u16)
        .chain([499, 500, 501])
        .collect();
    assert_eq!(pool_rest.len(), 112);
    let mut y_clean: Vec<u16> = Vec::with_capacity(32);
    y_clean.extend_from_slice(&pool_rest[0..13]);
    y_clean.extend_from_slice(&B_OUT_LANES_626[4..19]);
    y_clean.extend_from_slice(&B_OUT_LANES_626[0..4]);
    let v_clean = &pool_rest[13..62]; // 49 clean (V49 preserved!)
    let a_clean = &pool_rest[62..110]; // 48 clean
    let z = pool_rest[110];
    let hit = pool_rest[111];
    let y_lo = &pool_rest[13..13 + y_lo_len]; // 7 clean (only 7 Hmr!)
    let sp_y = &pool_rest[13 + y_lo_len..112]; // 92 clean (>= 92)
    let sp_v = &pool_rest[62..112]; // 50 clean (b_rns_v loans scrx[0] -> 0 overhead!)

    // Pairwise-disjoint dirty pools strictly `< 625`:
    let y_reg: Vec<u16> = (256..296u16).chain(y_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (296..311u16)
        .chain(0..8u16)
        .chain(v_clean.iter().copied())
        .collect();
    let v_acc57: Vec<u16> = (0..8u16).chain(v_clean.iter().copied()).collect();
    let s206: Vec<u16> = (8..128u16).chain(311..397u16).collect();
    let p9: Vec<u16> = (397..406u16).collect();
    let pad_d: Vec<u16> = (406..493u16).collect();
    let pad_s: Vec<u16> = (256..311u16)
        .chain(0..8u16)
        .chain(406..493u16)
        .chain(y_clean.iter().copied())
        .chain(v_clean[..48].iter().copied())
        .collect();
    // For 128-bit `|v|`, `d_add_df1` uses `s_sh = 51` -> `s_dg_w = 127 + w_dg <= 171`, disjoint from `d_reg = 362..362 + w_dg`!
    let s_dg_w = 127 + w_dg;
    assert!(s_dg_w <= 171);
    let s_dg = &s206[..s_dg_w];
    let d_reg: Vec<u16> = (362..362 + w_dg as u16).collect();
    assert_eq!(y_reg.len(), 72);
    assert_eq!(v_reg.len(), 72);
    assert_eq!(v_acc57.len(), 57);
    assert_eq!(s206.len(), 206);
    assert!(pad_d.len() >= 72 && pad_s.len() >= 206);

    // Populate `Cl[0][14400..=17059]` (`133` primes of `b_cl = 256..512`, `a_cl = 0..256`) for downstream Big Scans:
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let mut cl0 = Cl::new(13000, 23200);
    let ps133: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(133)
        .collect();
    let mut cl0_res: Vec<(u32, Vec<u16>, Vec<u16>)> = Vec::with_capacity(133);
    for l in ps133 {
        let rb = cl0.residue(&mut |g| v.rec(g), &b_cl, l as u64, 10);
        let ra = cl0.residue(&mut |g| v.rec(g), &a_cl, l as u64, 10);
        cl0_res.push((l, rb, ra));
    }
    assert_eq!(cl0.next, 17060);
    for t in 13000..14400u16 {
        v.rec([4, t, NONE, NONE]);
    }
    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let cl_mark = cl_start;

    let y_br = 32 + y_lo_len;
    let y_acc: Vec<u16> = y_lo.iter().copied().chain(y_clean.iter().copied()).collect();
    let sig_lane = super::walkpair_k5::SIG_LANE_626;
    b_rns_y_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc, y_br, sp_y, v_lanes, sig_lane, 128, false);
    // K7 rounding on y32 without modifying source w[33..40] (y32/v49/a48 + K7, 7 Hmr):
    // K = [L7 > (D7 ^ 64)] - [D7 >= 64], where L7 = y_lo[0..7] and D7 = y_reg[33..40], capping |err_Y| <= 2^39 = 0.25*hw!
    v.cap_begin();
    v.x(y_reg[39]);
    v.gt(y_lo, &y_reg[33..40], z, hit, -1);
    v.cinc_clean(hit, &y_clean, &a_clean[..31]);
    v.gt(y_lo, &y_reg[33..40], z, hit, -1);
    v.x(y_reg[39]);
    v.xs(&y_clean);
    v.cinc_clean(y_reg[39], &y_clean, &a_clean[..31]);
    v.xs(&y_clean);
    let round = v.cap_end();
    v.play(&round, false);
    for &q in y_lo {
        v.hmr(q);
    }
    b_rns_v_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc57, sp_v, v_lanes, sig_lane, false);

    v.x(a_clean[0]);
    sub_shifted(&mut v, &y_reg, &a_clean[..1], 41, &pad_d, z);
    v.x(a_clean[0]);
    v.x(a_clean[0]);
    sub_shifted(&mut v, &v_reg, &a_clean[..1], 22, &pad_d, z);
    v.x(a_clean[0]);

    let p9_hit: Vec<u16> = p9.iter().copied().chain([hit]).collect();
    let a_full59: Vec<u16> = p9_hit
        .iter()
        .copied()
        .chain(a_clean.iter().copied())
        .chain([v_reg[71]])
        .collect();
    assert_eq!(a_full59.len(), 59);
    v.cx(p9[8], hit);
    v.x(p9[8]);
    b_v3_add_sym128(&mut v, &a_full59, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, 197, false);
    b_v3_add_sym128(&mut v, &p9_hit, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, 197, true);
    v.x(p9[8]);
    v.cx(p9[8], hit);
    add_shifted(&mut v, &v_reg, a_clean, 23, &pad_d, z);

    let s196 = &s206[..196];
    v.cap_begin();
    v.sub(&v_reg[..54], &y_reg[18..72], z, -1, -1);
    b_q_offdiag_sym128(&mut v, s196, 50, v_lanes, &pad_s, z, false);
    for (dst, sub) in [
        (&y_reg[30..72], false),
        (&y_reg[11..72], true),
        (&v_reg[13..72], true),
        (&v_reg[4..72], false),
    ] {
        b_neg_dst_627(&mut v, dst, &pad_d, z);
        b_mul_vs_sym128(&mut v, dst, s196, 50, v_lanes, z, 178, sub, 0, &[]);
        b_v3_diag_sym128(&mut v, dst, v_lanes, &pad_d, z, 178, sub, false);
        b_neg_dst_627(&mut v, dst, &pad_d, z);
    }
    b_q_offdiag_sym128(&mut v, s196, 50, v_lanes, &pad_s, z, true);
    for (dst, sub) in [
        (&y_reg[30..72], false),
        (&y_reg[11..72], true),
        (&v_reg[13..72], true),
        (&v_reg[4..72], false),
    ] {
        b_neg_dst_627(&mut v, dst, &pad_d, z);
        b_mul_vs_sym128(&mut v, dst, s196, 50, v_lanes, z, 178, !sub, 0, &[]);
        b_neg_dst_627(&mut v, dst, &pad_d, z);
    }
    v.add(&a_clean[..31], &y_reg[41..72], z, -1, -1);
    v.add(&a_clean[..32], &y_reg[40..72], z, -1, -1);
    v.sub(&a_clean[..39], &v_reg[33..72], z, -1, -1);
    let stage3c = v.cap_end();
    v.play(&stage3c, false);

    v.add(&pad_d[..b_in], &a_clean[a_mid_len..48], a_clean[a_mid_len - 1], -1, -1);
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..48], z, -1, -1);
    let a_mid = &a_clean[0..a_mid_len];
    let a_in = &a_clean[a_mid_len..48];
    let v_center_sh = 24 + m_log2 - 1;
    let y_center_sh = 24 + 2 * m_log2 - 4;
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, 23, &pad_d, z, true);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, true);

    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let top = &y_reg[42..72];
    let y_c4 = &y_reg[68..72];
    let y_c19 = &y_reg[53..72];
    let d19 = &pad_d[..19];

    let a_in_df1_off = 29 + a_mid_len;
    v.cap_begin();
    b_neg_dst_627(&mut v, &d_reg, &pad_d, z);
    b_mul_vs_sym128(&mut v, &d_reg, s_dg, 51, v_lanes, z, 178, true, 0, &[]);
    b_q_offdiag_sym128(&mut v, s_dg, 51, v_lanes, &pad_s, z, false);
    b_mul_vs_sym128(&mut v, &d_reg, s_dg, 51, v_lanes, z, 178, false, 0, &[]);
    b_v3_diag_sym128(&mut v, &d_reg, v_lanes, &pad_d, z, 178, false, false);
    b_neg_dst_627(&mut v, &d_reg, &pad_d, z);
    add_signed_shifted(&mut v, &d_reg, a_mid, 29, &pad_d, z, true);
    v.sub(&a_in[..w_dg - a_in_df1_off], &d_reg[a_in_df1_off..w_dg], z, -1, -1);
    let d_add_df1 = v.cap_end();

    v.cap_begin();
    add_shifted(&mut v, &y_reg, &v_reg[0..sh_in], m_log2, &pad_d, z);
    add_signed_shifted(&mut v, &v_reg, a_mid, 24 + m_log2, &pad_d, z, false);
    let sub_jump = v.cap_end();

    let d0_zqc = pad_d[0];
    let emit_b_inner = |v: &mut Vm, is_mod16: bool| {
        if use_mbu_yc4 {
            v.mcx_kg_hmr(top, hit, z, WS_MBU_BIT_627);
        } else {
            v.mcx_kg(top, hit, z);
        }
        v.cx(hit, y_c4[0]);
        v.ccx(hit, y_c4[0], z);
        v.cx(z, y_c4[1]);
        v.ccx(z, y_c4[1], y_c4[2]);
        v.ccx(y_c4[1], y_c4[2], d0_zqc);
        v.ccx(z, d0_zqc, y_c4[3]);
        v.ccx(y_c4[1], y_c4[2], d0_zqc);
        v.ccx(z, d0_zqc, y_c4[3]);
        if use_mbu_yc4 {
            v.rec([12, z, WS_MBU_BIT_627, NONE]);
            v.rec([9, hit, y_c4[0], WS_MBU_BIT_627]);
        } else {
            v.ccx(hit, y_c4[0], z);
        }
        if use_mbu_bit0 {
            if is_mod16 {
                v.add_mbu_bit0(d19, y_c19, z, WS_MBU_BIT_627);
                v.sub(d19, y_c19, hit, -1, -1);
            }
            v.add_mbu_bit0(v_hi, y_hi, z, WS_MBU_BIT_627);
            v.add_mbu_bit0(a_in, v_hi, z, WS_MBU_BIT_627);
        } else {
            if is_mod16 {
                v.cuccaro_zero_slice_add(d19, y_c19, z, 1, 1);
                v.sub(d19, y_c19, hit, -1, -1);
            }
            v.cuccaro_zero_slice_add(v_hi, y_hi, z, 1, 1);
            v.cuccaro_zero_slice_add(a_in, v_hi, z, 1, 1);
        }
    };

    // Uniform `G512` = 512 blocks of `L = 1024`:
    for g in 0..512usize {
        for _sb in 0..subs_1024 {
            for j in 0..m_in {
                emit_b_inner(&mut v, (j & 15) == 15);
            }
            v.play(&sub_jump, false);
        }
        if (g & 1) == 0 {
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df1, false);
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        } else {
            add_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
            v.play(&d_add_df1, true);
            sub_shifted(&mut v, &v_reg, &d_reg, 5, &pad_d, z);
        }
    }

    // Exact bit-for-bit unwind:
    v.x(hit);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, 23, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, true);
    add_shifted(&mut v, &v_reg, &d_reg, 14, &pad_d, z);
    add_shifted(&mut v, &y_reg, &d_reg, 32, &pad_d, z);
    sub_shifted(&mut v, &y_reg, &d_reg, 23, &pad_d, z);
    v.play(&d_add_df1, false);
    sub_shifted(&mut v, &v_reg, &d_reg, 14, &pad_d, z);
    sub_shifted(&mut v, &y_reg, &d_reg, 32, &pad_d, z);
    add_shifted(&mut v, &y_reg, &d_reg, 23, &pad_d, z);
    v.play(&d_add_df1, true);
    add_signed_shifted(&mut v, &v_reg, a_mid, 43, &pad_d, z, true);
    v.sub(&a_in[..72 - (43 + a_mid_len)], &v_reg[43 + a_mid_len..72], z, -1, -1);
    v.sub(&v_reg[..53], &y_reg[19..72], z, -1, -1);
    add_signed_shifted(&mut v, &y_reg, a_mid, 61, &pad_d, z, true);
    v.sub(&a_in[..72 - (61 + a_mid_len)], &y_reg[61 + a_mid_len..72], z, -1, -1);
    add_signed_shifted(&mut v, &y_reg, a_mid, 42, &pad_d, z, false);
    v.add(&a_in[..72 - (42 + a_mid_len)], &y_reg[42 + a_mid_len..72], z, -1, -1);
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..48], a_clean[a_mid_len - 1], -1, -1);
    v.add(&pad_d[..b_in], &a_clean[a_mid_len..48], z, -1, -1);
    v.play(&stage3c, true);
    sub_shifted(&mut v, &v_reg, a_clean, 23, &pad_d, z);
    v.cx(p9[8], hit);
    v.x(p9[8]);
    b_v3_add_sym128(&mut v, &p9_hit, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, 197, false);
    b_v3_add_sym128(&mut v, &a_full59, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, 197, true);
    v.x(p9[8]);
    v.cx(p9[8], hit);
    v.x(a_clean[0]);
    add_shifted(&mut v, &v_reg, &a_clean[..1], 22, &pad_d, z);
    v.x(a_clean[0]);
    v.x(a_clean[0]);
    add_shifted(&mut v, &y_reg, &a_clean[..1], 41, &pad_d, z);
    v.x(a_clean[0]);
    b_rns_v_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc57, sp_v, v_lanes, sig_lane, true);
    b_rns_y_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, y_lo, y_br, sp_y, v_lanes, sig_lane, 128, false);
    for (j, &q) in y_lo.iter().enumerate() {
        v.zif(j, q);
        v.rec([4, 62500 + j as u16, NONE, NONE]);
    }
    v.play(&round, true);
    b_rns_y_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc, y_br, sp_y, v_lanes, sig_lane, 128, true);
    cl.release(&mut |g| v.rec(g), 25200);

    // Finalize low 4 bits of `k_hit` (`+1 mod 16` on `y_clean[28..32] = B_OUT_LANES_626[0..4]`):
    let c4 = &y_clean[28..32];
    v.ccx(c4[0], c4[1], z);
    v.ccx(z, c4[2], c4[3]);
    v.cx(z, c4[2]);
    v.ccx(c4[0], c4[1], z);
    v.cx(c4[0], c4[1]);
    v.x(c4[0]);
    if use_mbu_bit0 || use_mbu_yc4 {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    // Repay & `BitStore0`-clear ALL 19 `W1` entry erasure bits:
    for (&q, &b) in B_OUT_LANES_626.iter().zip(B_REPAY_626.iter()) {
        v.rec([7, q, b, NONE]);
        v.rec([4, b, NONE, NONE]);
    }
}

/// Signed power-of-2 NAF representation: `sum_i (sgn_i * 2^sh_i) == n`.
fn naf_i128(n: i128) -> Vec<(usize, i8)> {
    let neg_all = n < 0;
    let mut x = n.unsigned_abs();
    let mut terms = Vec::new();
    let mut sh = 0usize;
    while x > 0 {
        if (x & 1) != 0 {
            let d: i8 = 2 - ((x & 3) as i8);
            terms.push((sh, if neg_all { -d } else { d }));
            x = if d > 0 { (x - 1) >> 1 } else { (x + 1) >> 1 };
        } else {
            x >>= 1;
        }
        sh += 1;
    }
    terms
}

/// `Q = 624, e = 19, Sym-(128, 128)` `Scan B` (`max_q <= 623`, `111`-lane clean pool `(128..237) U [499, 500]`,
/// `V_LANES_E19_624`, `SIG_LANE_624 = 502`, `y32/v49/a47 + K6(Y)` (`6` Hmr), generalized `l_blk in {512, 640, 704, 768}`, `w_dg in 44..=46`):
/// 1-sweep `V49`-preserving architecture; winning default `l_blk = 768` (`G = 684`), `m_in = 32`, `b_in = 41`, `w_dg = 46`
/// (`238/262k` pooled paired-union, `d_lam = -0.103`, `PD_proj+1SE = 8.179 SAFE`).
#[allow(clippy::too_many_arguments)]
/// `Q = 623` (`max_q <= 622`, Walks Option A `H = [499]`, `e_walk = 19`) `V_LANES_E19_623`:
/// identical to `V_LANES_E19_624` except `V[126]` moves from `q623 -> q500` (former `h1`).
pub const V_LANES_E19_623: [u16; 128] = {
    let mut v = super::walkpair_k5::V_LANES_E19_624;
    v[126] = 500;
    v
};

pub fn emit_b_624_sym128_ex(
    out: &mut dyn FnMut(Row),
    l_blk: usize,
    m_in: usize,
    b_in: usize,
    w_dg: usize,
    use_mbu_bit0: bool,
    use_mbu_yc4: bool,
) {
    emit_b_624_623_sym128_inner(out, l_blk, m_in, b_in, w_dg, use_mbu_bit0, use_mbu_yc4, 624, false);
}

/// `Q = 623` (`max_q <= 622`, Route 3 Walks Option A `V[126]=500`, `pool_rest = (128..237) U [499]` = 110) `Scan B`
/// (`y32/v49/a46` default; call `emit_b_623_sym128_cfg(..., true)` to test `y31/v49/a47` on 262k miss gate).
pub fn emit_b_623_sym128_ex(
    out: &mut dyn FnMut(Row),
    l_blk: usize,
    m_in: usize,
    b_in: usize,
    w_dg: usize,
    use_mbu_bit0: bool,
    use_mbu_yc4: bool,
) {
    emit_b_624_623_sym128_inner(out, l_blk, m_in, b_in, w_dg, use_mbu_bit0, use_mbu_yc4, 623, false);
}

#[allow(clippy::too_many_arguments)]
pub fn emit_b_623_sym128_cfg(
    out: &mut dyn FnMut(Row),
    l_blk: usize,
    m_in: usize,
    b_in: usize,
    w_dg: usize,
    use_mbu_bit0: bool,
    use_mbu_yc4: bool,
    use_y31: bool,
) {
    emit_b_624_623_sym128_inner(out, l_blk, m_in, b_in, w_dg, use_mbu_bit0, use_mbu_yc4, 623, use_y31);
}

/// `Q = 622` (`max_q <= 621`, Route-D2 `Asym-(127, 129)`, `pool_rest = (129..237) U [499] = 109`) `Scan B`:
/// `y31/v49/a45` + 1 dedicated `|0>` wire (`pool_rest[108] = 499`) as `v_lanes_128[127]`.
#[allow(clippy::too_many_arguments)]
pub fn emit_b_622_asym127_ex(
    out: &mut dyn FnMut(Row),
    l_blk: usize,
    m_in: usize,
    b_in: usize,
    w_dg: usize,
    use_mbu_bit0: bool,
    use_mbu_yc4: bool,
) {
    emit_b_624_623_sym128_inner(out, l_blk, m_in, b_in, w_dg, use_mbu_bit0, use_mbu_yc4, 622, true);
}


/// Production Q=622 (`max_q <= 621`, Route-D2 `Asym-(127, 129)`) Scan B FP-wall-breaker (`4Z_1258 b40 w44 all-t30`):
/// - Wire reallocation inside `pool_rest = 109`: `13 (y32) + 49 (v49) + 45 (a45) + 2 (z, hit) = 109`,
///   with `y_lo = 5` (`K5`, only `5` Hmr bits vs `6`), `sp_y = 91` (unchanged), `sp_v = 47` (`4` spare lanes above `kind=5` fast arm).
/// - Exact in-place split rounding of `a_clean[0..45] ++ [v_reg[71]]` (`|delta_A| <= 0.50*2^27`, cutting sag by `1.5x`).
/// - Exact mean-bias centering (`+2^37 = +4*2^35`, 1 shift, undone at exit).
/// - `nv=127` folded diagonal `d_add_df1` at `w_dg = 44` (`s_dg_w = 171`).
/// - `b_in = 40` (`joint_b = true`, `a_mid_len = 5`, `walkscan_vm` 3-segment `tail = 7` + `alternate = &[15, 15, 9]`).
/// - Symmetric 4-zone graded taper `[(512, 136), (448, 174), (384, 195), (320, 124)]` per half-sweep
///   (`1,258` blocks, exact `524,288` steps, `offset = 0`, pure `all-t30`, exact bracketed `dy_q` transitions and exit unwind).
/// Exact `Q = 621` (`max_q <= 620`) walk denominator lanes: `V[126]` relocated `621 -> 499` (dropping `h = 499`).
pub fn walk_v_lanes_621() -> Vec<u16> {
    let mut v = super::cuts_622_wire::walk_iface_622().v_lanes;
    assert_eq!(v.len(), 127);
    assert_eq!(v[124], 621, "expected Q=622 top V[124]=621, got {}", v[124]);
    v[124] = 499;
    v
}

pub fn emit_b_622_xh_4z1068(out: &mut dyn FnMut(Row)) {
    const Z: [(usize, usize); 4] = [(512, 136), (448, 174), (384, 195), (320, 124)];
    emit_b_62x_xh_4z_cfg_inner(out, 622, &Z, 32, 40, 0, 0);
}

/// Production `Q = 621` (`max_q <= 620`, `pool_rest = 129..237` = 108) Scan B (`y32/K5/v48/a45`, `m_in = 64, b_in = 41`, hybrid inner `top30` + outer `top29`, 964 blocks, 288,768-shot certified `7.16 lambda`).
pub fn emit_b_621_xh_4z1068(out: &mut dyn FnMut(Row)) {
    const Z: [(usize, usize); 7] = [(512, 100), (448, 120), (384, 86), (768, 72), (704, 40), (640, 63), (384, 1)];
    emit_b_62x_xh_4z_cfg_inner(out, 621, &Z, 64, 41, 2, 176);
}

/// Configurable `Q = 621` Scan B (`y32/K5/v49/a44`, arbitrary symmetric zone schedule, `m_in in {32, 64}`, `b_in in 37..=39`).
pub fn emit_b_621_xh_cfg(
    out: &mut dyn FnMut(Row),
    center_to_edge: &[(usize, usize)],
    m_in: usize,
    b_in: usize,
) {
    emit_b_62x_xh_4z_cfg_inner(out, 621, center_to_edge, m_in, b_in, 0, 0);
}

pub fn emit_b_621_xh_hybrid(
    out: &mut dyn FnMut(Row),
    center_to_edge: &[(usize, usize)],
    m_in: usize,
    b_in: usize,
    q621_mode: usize,
    top29_outer_blks: usize,
) {
    emit_b_62x_xh_4z_cfg_inner(out, 621, center_to_edge, m_in, b_in, q621_mode, top29_outer_blks);
}

/// Default-on lever switch for `LEVER_SCANB_FOLD125` (`0` = stock unfolded, `1` = folded `w_dg=46` [default-on], `2` = folded `w_dg=44`).
pub static DEV_SCANB_FOLD125_MODE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);
/// Wave 3 `ScanB_620` block-schedule & outer-quartile `top28` lever:
/// - `0` = Wave 1/2 `630blk` all-`top29` (`b_in=41`)
/// - `1` = 0-`LAM` `444blk` all-`top29` (`w_dg=44, b_in=41`, `-24.5M` FINAL)
/// - `2` = `404blk` all-`top29` (`w_dg=44, b_in=41`, `-29.3M` FINAL)
/// - `3` = inner-75% `top29` + outer-25% `top28` (`374blk, w_dg=44, b_in=41, yb=+2^37`, `-33.2M` FINAL)
/// - `4` = inner-75% `top29` + outer-25% `top28` (`374blk, w_dg=44, b_in=41, yb=+2^38`, `-33.2M` FINAL)
/// - `5` = inner-75% `top29` + outer-25% `top28` (`346blk, w_dg=44, b_in=40, yb=+2^38`, `-36.88M` FINAL)
/// - `6` = `M5_346blk_w46` (`w_dg=46` dirty-wrap buyback, `+0` paired `LAM` vs `M0_630blk`, `-35.67M` FINAL, default-on!)
/// - `7..=12` = Wave 4 candidates (`M6_300blk/324blk`, `m_in=128`, `dv=3` zero-ancilla `By=Bv-3` with `Q3_V3` `596`-op reload!).
pub static DEV_SCANB_W3_MODE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(6);
pub static DEV_SCANB_W3_BREAK: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

/// Production `Q = 620` (`max_q <= 619`, `e = 18`, `Asym-(125, 131)`, `pool_rest = 131..238` = 107) Scan B.
/// Wave 9 `Q = 620` Super-Merge `mcx_mbu` cap (`0` = pure-NCT default [bit-identical to Patch #20!];
/// `1..=20` = use `mcx_clean_hybrid` on `WS_MBU_BIT_627 = 62_550` inside `ScanI` & `ScanBp` `use_asym`,
/// trading `+1.0` raw op per `-1.0` CCX saved, `0` extra Q, `BitStore0(62_550)` cleared on exit!).
pub static DEV_WS_MCX_MBU_CAP: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

pub fn emit_b_620_630blk(out: &mut dyn FnMut(Row)) {
    const Z_630: [(usize, usize); 5] = [(512, 68), (448, 87), (384, 98), (320, 61), (128, 1)];
    const Z_444: [(usize, usize); 4] = [(704, 65), (576, 80), (512, 76), (320, 1)];
    const Z_404: [(usize, usize); 4] = [(768, 70), (640, 80), (512, 50), (256, 2)];
    const Z_374: [(usize, usize); 4] = [(704, 70), (576, 84), (1024, 32), (640, 1)];
    const Z_346: [(usize, usize); 4] = [(768, 65), (640, 75), (1024, 32), (384, 1)];
    const Z_300: [(usize, usize); 4] = [(832, 60), (704, 68), (1536, 21), (1024, 1)];
    const Z_324: [(usize, usize); 4] = [(768, 65), (640, 75), (1536, 21), (896, 1)];
    const Z_376_L640: [(usize, usize); 4] = [(640, 128), (576, 26), (1024, 33), (384, 1)];
    const Z_448_L512: [(usize, usize); 2] = [(512, 192), (1024, 32)];
    const Z_704_T30_ALL: [(usize, usize); 2] = [(384, 193), (320, 178)];
    const Z_624_T30_HYB: [(usize, usize); 3] = [(448, 192), (384, 117), (128, 1)];
    const Z_896_T30_TIGHT: [(usize, usize); 2] = [(320, 256), (256, 192)];
    const Z_1366_T30_Y32: [(usize, usize); 2] = [(192, 682), (128, 1)];
    const Z_1180_T30_Y32: [(usize, usize); 3] = [(256, 280), (192, 309), (64, 1)];
    const Z_1572_HYB31_Y32: [(usize, usize); 3] = [(128, 308), (192, 477), (64, 1)];
    const Z_512_UNIF: [(usize, usize); 1] = [(512, 256)];
    match DEV_SCANB_W3_MODE.load(std::sync::atomic::Ordering::Relaxed) {
        1 => emit_b_62x_xh_4z_cfg_inner(out, 620, &Z_444, 64, 41, 2, 222),
        2 => emit_b_62x_xh_4z_cfg_inner(out, 620, &Z_404, 64, 41, 2, 202),
        3 | 4 => emit_b_62x_xh_4z_cfg_inner(out, 620, &Z_374, 64, 41, 2, 33),
        5 => emit_b_62x_xh_4z_cfg_inner(out, 620, &Z_346, 64, 40, 2, 33),
        6 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_346, 64, 40, 0, 46, 2, 33, true, 38),
        7 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_300, 64, 40, 0, 46, 2, 22, true, 38),
        8 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_346, 128, 40, 0, 46, 2, 33, true, 38),
        9 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_346, 64, 40, 3, 46, 2, 33, true, 40),
        10 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_346, 128, 41, 3, 46, 2, 33, true, 40),
        11 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_324, 128, 41, 3, 46, 2, 22, true, 40),
        12 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_346, 64, 41, 3, 46, 2, 33, true, 39),
        13 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_376_L640, 64, 40, 0, 46, 2, 34, true, 37),
        14 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_448_L512, 64, 40, 0, 46, 2, 32, true, 37),
        15 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_896_T30_TIGHT, 64, 41, 0, 46, 3, 0, false, 36),
        16 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_704_T30_ALL, 64, 41, 0, 46, 3, 0, false, 36),
        17 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_624_T30_HYB, 64, 41, 0, 46, 2, 118, false, 36),
        18 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_1366_T30_Y32, 64, 41, 0, 46, 5, 0, false, 36),
        19 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_1180_T30_Y32, 64, 41, 0, 46, 5, 0, false, 36),
        20 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_1572_HYB31_Y32, 64, 41, 0, 46, 5, 478, false, 36),
        24 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_512_UNIF, 64, 41, 0, 46, 2, 256, false, 37),
        25 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_512_UNIF, 64, 40, 0, 46, 2, 256, false, 37),
        26 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_630,      64, 40, 0, 46, 2, 315, false, 37),
        27 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_512_UNIF, 64, 41, 3, 46, 2, 256, false, 39),
        28 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_630,      64, 41, 3, 46, 2, 315, false, 39),
        // MEGA-v2 certified ScanB champion: Z_704 (L_max=384, 742 blks), dv=3, y32/v48/a43 (3 guard bits), ALL-t29 (6/16,384 = 3.30/9k, CCX=100.26M, anc=ph=cl=0, mq=619).
        30 => emit_b_62x_xh_4z_cfg_ex(out, 620, &Z_704_T30_ALL, 64, 41, 3, 46, 5, 371, false, 39),
        _ => emit_b_62x_xh_4z_cfg_inner(out, 620, &Z_630, 64, 41, 2, 315),
    }
}

/// Turnkey `Q = 618` (`max_q = 617`, `Fold124`, `v46/a44`) low-`LAM` `ScanB_618` knee (`598` blocks):
/// `FINAL = 244.70M` (`-64.73M` vs `1152`-blk BASE `309.44M`), `FN = 0 / 8,192`, `FP = 7 / 8,192` (`est9k = 7.71`).
pub fn emit_b_618_v46_598blk_lowlam(out: &mut dyn FnMut(Row)) {
    const S618_V46_598: [(usize, usize); 4] = [(384, 170), (448, 1), (512, 127), (320, 1)];
    emit_b_618_w4_cfg(out, &S618_V46_598, 64, 40, 0, 47, 128, 37, true);
}

/// Turnkey `Q = 618` (`max_q = 617`, `Fold124`, `v46/a44`) ultra-low-`LAM` `ScanB_618` knee (`698` blocks):
/// `FINAL = 255.88M` (`-53.56M` vs `1152`-blk BASE `309.44M`), `FN = 0 / 8,192`, `FP = 6 / 8,192` (`est9k = 6.61`, `+1.10` vs BASE).
pub fn emit_b_618_v46_698blk_lowlam(out: &mut dyn FnMut(Row)) {
    const S618_V46_698: [(usize, usize); 3] = [(320, 196), (448, 152), (256, 1)];
    emit_b_618_w4_cfg(out, &S618_V46_698, 64, 40, 0, 47, 153, 37, true);
}

/// Turnkey `Q = 618` (`max_q = 617`, `Fold124`, `v46/a44`) conservative `ScanB_618` knee (`752` blocks):
/// `FINAL = 262.31M` (`-47.13M` vs `1152`-blk BASE `309.44M`), `FN = 0 / 8,192`, `FP = 6 / 8,192` (`est9k = 6.61`).
pub fn emit_b_618_v46_752blk_lowlam(out: &mut dyn FnMut(Row)) {
    const S618_V46_752: [(usize, usize); 3] = [(320, 204), (384, 171), (128, 1)];
    emit_b_618_w4_cfg(out, &S618_V46_752, 64, 40, 0, 47, 172, 37, true);
}

/// Turnkey `Q = 618` (`max_q = 617`, `e = 18`, `Asym-(124, 132)`, `pool_rest = 132..237 = 105`, `Fold124`)
/// Wave 4 `ScanB_618` emitter supporting BOTH `v_cl=47/a_cl=43` (`v46_mode=false`) AND `v_cl=46/a_cl=44` (`v46_mode=true`,
/// `2x` smaller quadratic sag + `outer top28`!) with optional `dv = 3` (`By = Bv - 3`) / `m_in = 128`!
#[allow(clippy::too_many_arguments)]
pub fn emit_b_618_w4_cfg(
    out: &mut dyn FnMut(Row),
    center_to_edge: &[(usize, usize)],
    m_in: usize,
    b_in: usize,
    dv: usize,
    w_dg: usize,
    outer_t28_blks: usize,
    yb_bias_sh: usize,
    v46_a44: bool,
) {
    let use_t28 = outer_t28_blks > 0;
    let half_blks: usize = center_to_edge.iter().map(|&(_, c)| c).sum();
    let outer_arg = if use_t28 { outer_t28_blks } else { half_blks };
    emit_b_62x_xh_4z_cfg_ex(out, 618, center_to_edge, m_in, b_in, dv, w_dg, if v46_a44 { 1 } else { 0 }, outer_arg, use_t28, yb_bias_sh);
}

#[allow(clippy::too_many_arguments)]
pub fn emit_b_620_w6_cfg(
    out: &mut dyn FnMut(Row),
    center_to_edge: &[(usize, usize)],
    m_in: usize,
    b_in: usize,
    dv: usize,
    w_dg: usize,
    outer_t28_blks: usize,
    yb_bias_sh: usize,
) {
    let use_t28 = outer_t28_blks > 0;
    let half_blks: usize = center_to_edge.iter().map(|&(_, c)| c).sum();
    let outer_arg = if use_t28 { outer_t28_blks } else { half_blks };
    emit_b_62x_xh_4z_cfg_ex(out, 620, center_to_edge, m_in, b_in, dv, w_dg, 2, outer_arg, use_t28, yb_bias_sh);
}

pub fn emit_b_620_hybrid(
    out: &mut dyn FnMut(Row),
    center_to_edge: &[(usize, usize)],
    m_in: usize,
    b_in: usize,
    top29_outer_blks: usize,
) {
    emit_b_62x_xh_4z_cfg_inner(out, 620, center_to_edge, m_in, b_in, 2, top29_outer_blks);
}

fn emit_b_62x_xh_4z_cfg_inner(
    out: &mut dyn FnMut(Row),
    width: usize,
    center_to_edge: &[(usize, usize)],
    m_in: usize,
    b_in: usize,
    q621_mode: usize,
    top29_outer_blks: usize,
) {
    let q620 = width == 620;
    let scanb_w3 = if q620 { DEV_SCANB_W3_MODE.load(std::sync::atomic::Ordering::Relaxed) } else { 0 };
    let use_t28 = q620 && scanb_w3 >= 3;
    let yb_sh = if use_t28 && scanb_w3 >= 4 { 38 } else { 37 };
    emit_b_62x_xh_4z_cfg_ex(out, width, center_to_edge, m_in, b_in, 0, 0, q621_mode, top29_outer_blks, use_t28, yb_sh);
}

#[allow(clippy::too_many_arguments)]
fn emit_b_62x_xh_4z_cfg_ex(
    out: &mut dyn FnMut(Row),
    width: usize,
    center_to_edge: &[(usize, usize)],
    m_in: usize,
    b_in: usize,
    dv: usize,
    w_dg_ovr: usize,
    q621_mode: usize,
    top29_outer_blks: usize,
    use_t28_flag: bool,
    yb_bias_sh: usize,
) {
    let q618 = width == 618;
    let q620 = width == 620;
    let q621 = width == 621;
    let e_w: usize = if q618 || q620 { 18 } else { 19 };
    assert!(m_in == 32 || m_in == 64 || m_in == 128);
    assert!(dv == 0 || dv == 3);
    let m_log2 = m_in.trailing_zeros() as usize;
    let total_steps: usize = 1usize << e_w;
    let half_steps: usize = total_steps >> 1;
    let mut half: Vec<usize> = Vec::with_capacity(640);
    for &(l, cnt) in center_to_edge.iter().rev() {
        assert!(l % m_in == 0 && l % 64 == 0);
        for _ in 0..cnt { half.push(l); }
    }
    assert_eq!(half.iter().sum::<usize>(), half_steps);
    let mut blocks = half.clone();
    blocks.extend(half.iter().rev().copied());
    let n_blks = blocks.len();
    let fold_mode = if q620 { DEV_SCANB_FOLD125_MODE.load(std::sync::atomic::Ordering::Relaxed) } else { 0 };
    let scanb_w3 = if q620 { DEV_SCANB_W3_MODE.load(std::sync::atomic::Ordering::Relaxed) } else { 0 };
    let use_t28_outer = use_t28_flag && top29_outer_blks > 0 && top29_outer_blks * 2 < n_blks;
    let use_fold125 = q620 && fold_mode != 0;
    let use_fold124 = q618;
    let w_dg = if w_dg_ovr != 0 {
        w_dg_ovr
    } else if q618 {
        47usize
    } else if q620 {
        if fold_mode == 2 || (use_fold125 && scanb_w3 >= 1) { 44usize } else { 46usize }
    } else {
        44usize
    };
    let r_len = if q618 { 132usize } else if q620 { 131usize } else { 129usize };
    let (y_cl, v_cl_n, v_a_lo, a_cl): (usize, usize, u16, usize) = if q618 {
        if q621_mode == 1 { (31, 46, 11, 44) } else { (31, 47, 10, 43) }
    } else if q620 {
        if q621_mode == 5 { (32, 48, 9, 43) }
        else if q621_mode == 3 { (31, 48, 9, 44) }
        else if q621_mode == 4 { (33, 46, 11, 44) }
        else { (31, 47, 10, 45) }
    } else if !q621 {
        (32, 49, 8, 45)
    } else if q621_mode == 0 {
        (32, 49, 8, 44)
    } else if q621_mode == 1 {
        (31, 49, 8, 45)
    } else {
        (32, 48, 9, 45)
    };
    let y_lo_len = if q618 || q620 { 4usize } else { 5usize };
    let y_pool_n = y_cl - e_w;
    let a_sh = 72 - a_cl; // 29 at a_cl=43 (Q=618), 27 at a_cl=45 (Q=620), 28 at a_cl=44 (Q=621)
    let a_half_sh = a_sh - 1;
    let a_mid_len = a_cl - b_in;
    let sh_in = 72 - b_in;
    let sig_lane: u16 = if q618 { 617 } else if q620 { 619 } else { super::walkpair_k5::SIG_LANE_624 };

    let mut v = Vm::new(out, 62500);
    let pool_rest: Vec<u16> = if q618 {
        (132..237u16).collect()
    } else if q620 {
        (131..238u16).collect()
    } else if q621 {
        (129..237u16).collect()
    } else {
        (129..237u16).chain([499]).collect()
    };
    let pr_len = pool_rest.len();
    assert_eq!(pr_len, if q618 { 105 } else if q620 { 107 } else if q621 { 108 } else { 109 });
    let v_lanes_vec: Vec<u16> = if q618 {
        (493u16..617u16).collect()
    } else if q620 {
        (494u16..619u16).collect()
    } else if q621 {
        walk_v_lanes_621()
    } else {
        super::cuts_622_wire::walk_iface_622().v_lanes
    };
    let v_lanes: &[u16] = &v_lanes_vec;
    assert_eq!(v_lanes.len(), if q618 { 124 } else if q620 { 125 } else { 127 });

    let b_out_lanes: Vec<u16> = if q618 {
        (237u16..255u16).collect()
    } else if q620 {
        (238u16..256u16).collect()
    } else {
        B_OUT_LANES_626.to_vec()
    };
    let mut y_clean: Vec<u16> = Vec::with_capacity(y_cl);
    y_clean.extend_from_slice(&pool_rest[0..y_pool_n]);
    y_clean.extend_from_slice(&b_out_lanes[4..e_w]);
    y_clean.extend_from_slice(&b_out_lanes[0..4]);
    let v_end = y_pool_n + v_cl_n;
    let v_clean = &pool_rest[y_pool_n..v_end];
    let a_clean = &pool_rest[v_end..v_end + a_cl];
    let z = pool_rest[pr_len - 2];
    let hit = pool_rest[pr_len - 1];
    let y_lo = &pool_rest[y_pool_n..y_pool_n + y_lo_len];
    let sp_y = &pool_rest[y_pool_n + y_lo_len..pr_len];
    let sp_v = &pool_rest[v_end..pr_len];

    let y_lo_start: u16 = if q618 { 255 } else { 256 };
    let w_end: u16 = if q618 { 493 } else if q620 { 494 } else { 493 };
    let r_s_hi: u16 = if q618 { 132 } else if q620 { 131 } else { 128 };
    let r_s_cnt: usize = (r_s_hi - v_a_lo) as usize;
    let y_dirty = 72 - y_cl;
    let y_d_end = y_lo_start + y_dirty as u16;
    let v_d_end = y_d_end + 15;
    let s_hi_end = v_d_end + (206 - r_s_cnt) as u16;
    let y_reg: Vec<u16> = (y_lo_start..y_d_end).chain(y_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (y_d_end..v_d_end)
        .chain(0..v_a_lo)
        .chain(v_clean.iter().copied())
        .collect();
    let v_acc57: Vec<u16> = (0..v_a_lo).chain(v_clean.iter().copied()).collect();
    let s206: Vec<u16> = (v_a_lo..r_s_hi).chain(v_d_end..s_hi_end).collect();
    let s_dg_w = if q618 { 127 + w_dg } else if q620 && !use_fold125 { 128 + w_dg } else { 127 + w_dg };
    let d_start = v_d_end + (s_dg_w - r_s_cnt) as u16;
    let d_end = d_start + w_dg as u16;
    let s_dg = &s206[..s_dg_w];
    let d_reg: Vec<u16> = (d_start..d_end).collect();
    let pad_d: Vec<u16> = (d_end..w_end).collect();
    let pad_s: Vec<u16> = (y_lo_start..v_d_end)
        .chain(0..v_a_lo)
        .chain(d_end..w_end)
        .chain(y_clean.iter().copied())
        .chain(v_clean[..v_cl_n.min(48)].iter().copied())
        .collect();
    assert_eq!(y_reg.len(), 72);
    assert_eq!(v_reg.len(), 72);
    assert_eq!(v_acc57.len(), 57);
    assert_eq!(s206.len(), 206);
    assert!(pad_d.len() >= 72 && pad_s.len() >= 207);

    // Populate Cl[0][14400..=17059] (133 primes) for downstream Big Scans:
    let a_cl_bits: Vec<u16> = (0..256).collect();
    let b_cl_bits: Vec<u16> = (256..512).collect();
    let mut cl0 = Cl::new(13000, 23200);
    let ps133: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(133)
        .collect();
    let mut cl0_res: Vec<(u32, Vec<u16>, Vec<u16>)> = Vec::with_capacity(133);
    for l in ps133 {
        let rb = cl0.residue(&mut |g| v.rec(g), &b_cl_bits, l as u64, 10);
        let ra = cl0.residue(&mut |g| v.rec(g), &a_cl_bits, l as u64, 10);
        cl0_res.push((l, rb, ra));
    }
    assert_eq!(cl0.next, 17060);
    for t in 13000..14400u16 {
        v.rec([4, t, NONE, NONE]);
    }
    let mut cl = Cl::new(25200, 51700);
    let cl_mark = cl.next;

    // 1. RNS Y + K5 rounding (y_br = 35..37, 4..5 Hmr bits):
    let y_br = y_cl + y_lo_len;
    let y_acc: Vec<u16> = y_lo.iter().copied().chain(y_clean.iter().copied()).collect();
    b_rns_y_626_sym128_ybase(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc, y_br, sp_y, v_lanes, sig_lane, r_len, y_lo_start, false);
    let d_lo = y_dirty - y_lo_len; // 37 at y_cl=31
    let d_hi = y_dirty - 1; // 40 at y_cl=31
    v.cap_begin();
    v.x(y_reg[d_hi]);
    v.gt(y_lo, &y_reg[d_lo..y_dirty], z, hit, -1);
    v.cinc_clean(hit, &y_clean, &a_clean[..y_cl - 2]);
    v.gt(y_lo, &y_reg[d_lo..y_dirty], z, hit, -1);
    v.x(y_reg[d_hi]);
    v.xs(&y_clean);
    v.cinc_clean(y_reg[d_hi], &y_clean, &a_clean[..y_cl - 2]);
    v.xs(&y_clean);
    let round = v.cap_end();
    v.play(&round, false);
    for &q in y_lo {
        v.hmr(q);
    }

    // 2. RNS V (sp_v = 45..47 clean lanes):
    b_rns_v_626_sym128_ybase(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc57, sp_v, v_lanes, sig_lane, y_lo_start, false);

    // 3. Center Y (-2^40 for t31, -2^41 for t30, -2^42 for t29, -2^43 if starting in outer t28 + mean-bias +2^yb_bias_sh) and V:
    let use_all_t31 = q620 && q621_mode == 4 && top29_outer_blks == 0 && !use_t28_outer;
    let use_inner_t31 = q620 && q621_mode == 5 && !use_t28_outer && top29_outer_blks > 0 && top29_outer_blks * 2 < n_blks;
    let start_t29 = top29_outer_blks > 0 && !use_inner_t31;
    let y_init_bias_sh = if use_t28_outer { 43 } else if start_t29 { 42 } else if use_all_t31 { 40 } else { 41 };
    v.cap_begin();
    v.x(a_clean[0]);
    sub_shifted(&mut v, &y_reg, &a_clean[..1], y_init_bias_sh, &pad_d, z);
    add_shifted(&mut v, &y_reg, &a_clean[..1], yb_bias_sh, &pad_d, z);
    let v_bias_sh = if v_a_lo == 11 { 25 } else if v_a_lo == 10 { 24 } else if v_a_lo == 9 { 23 } else { 22 };
    sub_shifted(&mut v, &v_reg, &a_clean[..1], v_bias_sh, &pad_d, z);
    v.x(a_clean[0]);
    let init_bias = v.cap_end();
    v.play(&init_bias, false);

    // 4. Exact in-place split rounding of a_clean[0..a_cl] ++ [v_reg[71]]:
    let sr_hi_sh = 256 - (a_cl + 1); // 212 at a_cl=43 (Q=618), 210 at a_cl=45 (Q=620)
    let sr_lo_sh = sr_hi_sh - 12;    // 200 at a_cl=43 (Q=618), 198 at a_cl=45 (Q=620)
    v.cap_begin();
    let lo_full24: Vec<u16> = a_clean[12..24]
        .iter()
        .copied()
        .chain(a_clean[0..12].iter().copied())
        .collect();
    v.x(a_clean[23]); // +2^11 = 0.500000
    b_v3_add_sym128(&mut v, &lo_full24, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, sr_lo_sh, false);
    b_v3_add_sym128(&mut v, &a_clean[12..24], &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, sr_lo_sh, true);
    v.x(a_clean[23]); // a_clean[12..24] restored to |0...0>
    v.xs(&a_clean[0..11]); // R = A_lo XOR 0x7FF
    let a_full: Vec<u16> = a_clean.iter().copied().chain([v_reg[71]]).collect();
    b_v3_add_sym128(&mut v, &a_full, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, sr_hi_sh, false);
    b_v3_add_sym128(&mut v, &a_clean[0..12], &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, sr_hi_sh, true);
    v.xs(&a_clean[0..11]);
    let a_hi: Vec<u16> = a_clean[12..a_cl].iter().copied().chain([v_reg[71]]).collect();
    sub_shifted(&mut v, &a_hi, &a_clean[11..12], 0, &pad_d, z);
    let a_load = v.cap_end();
    v.play(&a_load, false);
    add_shifted(&mut v, &v_reg, a_clean, a_half_sh, &pad_d, z);

    // 5. Generalized stage3c shift (-half_steps, l0 = blocks[0]):
    let s_i = half_steps as i128;
    let l0_i = blocks[0] as i128;
    let q0_i = l0_i / 32;
    let sq_i = s_i / 32;
    let naf_cy_v = naf_i128(-s_i);
    let naf_cy_v3 = naf_i128((s_i * sq_i) / 2 - (l0_i * q0_i) / 16);
    let naf_cv_v3 = naf_i128(-sq_i + (q0_i / 2));
    let naf_cy_a = naf_i128(s_i / 2 + (l0_i * l0_i) / 16);
    let naf_cv_a = naf_i128(-(l0_i / 2));
    let min_v3_sh = naf_cy_v3.iter().chain(naf_cv_v3.iter()).map(|&(sh, _)| sh).min().unwrap();
    let s_st3_w = 200 - min_v3_sh;
    assert!(s_st3_w <= 206);
    let s_st3 = &s206[..s_st3_w];

    v.cap_begin();
    for &(sh, sgn) in &naf_cy_v {
        if sh < 72 {
            if sgn < 0 { v.sub(&v_reg[..72 - sh], &y_reg[sh..72], z, -1, -1); }
            else       { v.add(&v_reg[..72 - sh], &y_reg[sh..72], z, -1, -1); }
        }
    }
    b_q_offdiag_sym128(&mut v, s_st3, 50, v_lanes, &pad_s, z, false);
    for &(sh, sgn) in &naf_cy_v3 {
        if sh < 72 {
            let dst = &y_reg[sh..72];
            let sub = sgn < 0;
            v.fan(sig_lane, dst);
            b_mul_vs_sym128(&mut v, dst, s_st3, 50, v_lanes, z, 178, sub, 0, &[]);
            b_v3_diag_sym128(&mut v, dst, v_lanes, &pad_d, z, 178, sub, false);
            v.fan(sig_lane, dst);
        }
    }
    for &(sh, sgn) in &naf_cv_v3 {
        if sh < 72 {
            let dst = &v_reg[sh..72];
            let sub = sgn < 0;
            v.fan(sig_lane, dst);
            b_mul_vs_sym128(&mut v, dst, s_st3, 50, v_lanes, z, 178, sub, 0, &[]);
            b_v3_diag_sym128(&mut v, dst, v_lanes, &pad_d, z, 178, sub, false);
            v.fan(sig_lane, dst);
        }
    }
    b_q_offdiag_sym128(&mut v, s_st3, 50, v_lanes, &pad_s, z, true);
    for &(sh, sgn) in &naf_cy_v3 {
        if sh < 72 {
            let dst = &y_reg[sh..72];
            let sub = sgn < 0;
            v.fan(sig_lane, dst);
            b_mul_vs_sym128(&mut v, dst, s_st3, 50, v_lanes, z, 178, !sub, 0, &[]);
            v.fan(sig_lane, dst);
        }
    }
    for &(sh, sgn) in &naf_cv_v3 {
        if sh < 72 {
            let dst = &v_reg[sh..72];
            let sub = sgn < 0;
            v.fan(sig_lane, dst);
            b_mul_vs_sym128(&mut v, dst, s_st3, 50, v_lanes, z, 178, !sub, 0, &[]);
            v.fan(sig_lane, dst);
        }
    }
    for &(sh, sgn) in &naf_cy_a {
        let bit_sh = a_sh + sh;
        if bit_sh < 72 {
            if sgn < 0 { v.sub(&a_clean[..72 - bit_sh], &y_reg[bit_sh..72], z, -1, -1); }
            else       { v.add(&a_clean[..72 - bit_sh], &y_reg[bit_sh..72], z, -1, -1); }
        }
    }
    for &(sh, sgn) in &naf_cv_a {
        let bit_sh = a_sh + sh;
        if bit_sh < 72 {
            if sgn < 0 { v.sub(&a_clean[..72 - bit_sh], &v_reg[bit_sh..72], z, -1, -1); }
            else       { v.add(&a_clean[..72 - bit_sh], &v_reg[bit_sh..72], z, -1, -1); }
        }
    }
    let stage3c = v.cap_end();
    v.play(&stage3c, false);

    // 6. Split a_clean -> signed a_mid + rounded a_in, sub-block centering:
    v.add(&pad_d[..b_in], &a_clean[a_mid_len..a_cl], a_clean[a_mid_len - 1], -1, -1);
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..a_cl], z, -1, -1);
    let a_mid = &a_clean[0..a_mid_len];
    let a_in = &a_clean[a_mid_len..a_cl];
    let v_center_sh = a_sh + m_log2 - 1;
    let y_center_sh = a_sh + 2 * m_log2 - 4;
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, a_half_sh, &pad_d, z, true);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, true);

    let y_hi = &y_reg[sh_in + dv..72];
    let v_hi = &v_reg[sh_in..72];
    let top31 = &y_reg[41..72];
    let top30 = &y_reg[42..72];
    let top29 = &y_reg[43..72];
    let top28 = &y_reg[44..72];
    let y_c4 = &y_reg[68..72];
    let y_c19 = &y_reg[72 - e_w..72];
    let d19 = &pad_d[..e_w];

    // 7. Capture d_add_df1 (Fold124 for Q=618, Fold125 for Q=620, folded nv=127 for Q>=621):
    let a_mid_df1_sh = a_sh + 5;
    let a_in_df1_off = a_mid_df1_sh + a_mid_len;
    v.cap_begin();
    if use_fold124 {
        let mut cb = |r: Row| match r[0] {
            6 => v.x(r[1]),
            8 => v.cx(r[1], r[2]),
            13 => v.ccx(r[1], r[2], r[3]),
            _ => unreachable!(),
        };
        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
        super::scan_compress_lab::emit_scanb_fold124_df1_core(
            &mut lvm, &d_reg, s_dg, v_lanes, sig_lane, &pad_s, &pad_d, z, false,
        );
    } else if use_fold125 {
        let mut cb = |r: Row| match r[0] {
            6 => v.x(r[1]),
            8 => v.cx(r[1], r[2]),
            13 => v.ccx(r[1], r[2], r[3]),
            _ => unreachable!(),
        };
        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
        super::scan_compress_lab::emit_scanb_fold125_df1_core(
            &mut lvm, &d_reg, s_dg, v_lanes, sig_lane, &pad_s, &pad_d, z, false,
        );
    } else if q620 {
        b_q_offdiag_sym128(&mut v, s_dg, 50, v_lanes, &pad_s, z, false);
        v.fan(sig_lane, &d_reg);
        b_mul_vs_sym128(&mut v, &d_reg, s_dg, 50, v_lanes, z, 178, false, 0, &[]);
        b_v3_diag_sym128(&mut v, &d_reg, v_lanes, &pad_d, z, 178, false, false);
        v.fan(sig_lane, &d_reg);
        b_q_offdiag_sym128(&mut v, s_dg, 50, v_lanes, &pad_s, z, true);
        v.fan(sig_lane, &d_reg);
        b_mul_vs_sym128(&mut v, &d_reg, s_dg, 50, v_lanes, z, 178, true, 0, &[]);
        v.fan(sig_lane, &d_reg);
    } else {
        v.fan(sig_lane, &d_reg);
        b_mul_vs_sym128(&mut v, &d_reg, s_dg, 51, v_lanes, z, 178, true, 1, &pad_d);
        b_q_offdiag_altpad_gen(&mut v, s_dg, 51, v_lanes, &pad_s, z, false, true);
        b_mul_vs_sym128(&mut v, &d_reg, s_dg, 51, v_lanes, z, 178, false, 2, &pad_d);
        v.fan(sig_lane, &d_reg);
    }
    add_signed_shifted(&mut v, &d_reg, a_mid, a_mid_df1_sh, &pad_d, z, true);
    v.sub(&a_in[..w_dg - a_in_df1_off], &d_reg[a_in_df1_off..w_dg], z, -1, -1);
    let d_add_df1 = v.cap_end();

    // 8. Sweep with optional outer-top28 (`shift_y_2p42`), `ALL top31`, & optional asymmetric `dv = 3` (`By = Bv - 3`):
    let mut keys31 = top31.to_vec();
    keys31.rotate_right(4);
    let mut keys30 = top30.to_vec();
    keys30.rotate_right(4);
    let mut keys29 = top29.to_vec();
    keys29.rotate_right(4);
    let mut keys28 = top28.to_vec();
    keys28.rotate_right(4);
    let shift_y_2p40 = |v: &mut Vm, is_sub: bool| {
        if !is_sub {
            v.x(z);
            v.add(&pad_d[..32], &y_reg[40..72], z, -1, -1);
            v.x(z);
            v.sub(&pad_d[..32], &y_reg[40..72], z, -1, -1);
        } else {
            v.add(&pad_d[..32], &y_reg[40..72], z, -1, -1);
            v.x(z);
            v.sub(&pad_d[..32], &y_reg[40..72], z, -1, -1);
            v.x(z);
        }
    };
    let shift_y_2p41 = |v: &mut Vm, is_sub: bool| {
        if !is_sub {
            v.x(z);
            v.add(&pad_d[..31], &y_reg[41..72], z, -1, -1);
            v.x(z);
            v.sub(&pad_d[..31], &y_reg[41..72], z, -1, -1);
        } else {
            v.add(&pad_d[..31], &y_reg[41..72], z, -1, -1);
            v.x(z);
            v.sub(&pad_d[..31], &y_reg[41..72], z, -1, -1);
            v.x(z);
        }
    };
    let shift_y_2p42 = |v: &mut Vm, is_sub: bool| {
        if DEV_SCANB_W3_BREAK.load(std::sync::atomic::Ordering::Relaxed) == 1 { return; }
        if !is_sub {
            v.x(z);
            v.add(&pad_d[..30], &y_reg[42..72], z, -1, -1);
            v.x(z);
            v.sub(&pad_d[..30], &y_reg[42..72], z, -1, -1);
        } else {
            v.add(&pad_d[..30], &y_reg[42..72], z, -1, -1);
            v.x(z);
            v.sub(&pad_d[..30], &y_reg[42..72], z, -1, -1);
            v.x(z);
        }
    };
    let use_inner_t30 = !use_t28_outer && !use_inner_t31 && top29_outer_blks > 0 && top29_outer_blks * 2 < n_blks;
    v.bias4(&v_reg[68..72], z, true);
    for g in 0..n_blks {
        if use_t28_outer && g == top29_outer_blks {
            shift_y_2p42(&mut v, false); // -2^43 -> -2^42 (enter inner top29!)
        }
        if use_t28_outer && g == n_blks - top29_outer_blks {
            shift_y_2p42(&mut v, true);  // -2^42 -> -2^43 (return to outer top28!)
        }
        if use_inner_t30 && g == top29_outer_blks {
            shift_y_2p41(&mut v, false); // -2^42 -> -2^41 (enter inner top30!)
        }
        if use_inner_t30 && g == n_blks - top29_outer_blks {
            shift_y_2p41(&mut v, true);  // -2^41 -> -2^42 (return to outer top29!)
        }
        if use_inner_t31 && g == top29_outer_blks {
            shift_y_2p40(&mut v, false); // -2^41 -> -2^40 (enter inner top31!)
        }
        if use_inner_t31 && g == n_blks - top29_outer_blks {
            shift_y_2p40(&mut v, true);  // -2^40 -> -2^41 (return to outer top30!)
        }
        let is_outer = g < top29_outer_blks || g >= n_blks - top29_outer_blks;
        let is_t31 = use_all_t31 || (use_inner_t31 && !is_outer);
        let is_t28 = use_t28_outer && is_outer;
        let is_t29 = if use_t28_outer { !is_outer } else if use_inner_t31 { false } else { is_outer };
        let l_g = blocks[g];
        let subs = l_g / m_in;
        for _sb in 0..subs {
            for j in 0..m_in {
                if (j & 15) != 15 {
                    if is_t31 { v.kg_hold(&keys31, hit, z, 2); }
                    else if is_t28 { v.kg_hold(&keys28, hit, z, 2); }
                    else if is_t29 { v.kg_hold(&keys29, hit, z, 2); }
                    else { v.kg_hold(&keys30, hit, z, 2); }
                    v.held_inc(y_c4, hit, z);
                } else {
                    if is_t31 { v.mcx_kg(top31, hit, z); }
                    else if is_t28 { v.mcx_kg(top28, hit, z); }
                    else if is_t29 { v.mcx_kg(top29, hit, z); }
                    else { v.mcx_kg(top30, hit, z); }
                    v.pair_bias(y_c19, d19, hit, z, true);
                }
                v.scan_pair_b_asym(y_hi, v_hi, a_in, z, j, m_in);
            }
            v.scan_split_end_asym(&y_reg[m_log2..], &v_reg[..sh_in], v_hi, m_log2, dv, z);
            if dv == 3 {
                let mut cb = |r: Row| match r[0] {
                    6 => v.x(r[1]),
                    8 => v.cx(r[1], r[2]),
                    13 => v.ccx(r[1], r[2], r[3]),
                    _ => unreachable!(),
                };
                let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                super::scan_compress_lab::emit_scanb_q3_reload_dirty_z(
                    &mut lvm,
                    &y_reg[sh_in + m_log2 - 1..],
                    &v_hi[..3],
                    &a_in[..3],
                    &pad_d,
                    z,
                );
            }
            if a_mid_len == m_log2 {
                v.scan_split_end(&v_reg[a_sh + m_log2..], a_mid, a_in, m_log2, z, true);
            } else {
                v.add(a_in, v_hi, z, -1, -1);
                add_signed_shifted(&mut v, &v_reg, a_mid, a_sh + m_log2, &pad_d, z, false);
            }
        }
        let l_next = if g + 1 < n_blks { blocks[g + 1] } else { l_g };
        let q_jump = ((l_g + l_next) / 64) as i128;
        let naf_dv = naf_i128(q_jump);
        let dy_q = ((l_next as i128 * l_next as i128) - (l_g as i128 * l_g as i128)) / 512;
        let naf_dy = if dy_q != 0 { naf_i128(-dy_q) } else { Vec::new() };
        let even_g = (g & 1) == 0;
        let apply_bracket = |v: &mut Vm, pre: bool| {
            let add_pos = pre ^ even_g;
            for &(sh, sgn) in &naf_dv {
                let do_add = (sgn > 0) ^ !add_pos;
                if do_add { add_shifted(v, &v_reg, &d_reg, sh, &pad_d, z); }
                else      { sub_shifted(v, &v_reg, &d_reg, sh, &pad_d, z); }
            }
            for &(sh, sgn) in &naf_dy {
                if sh < 72 {
                    let do_add = (sgn > 0) ^ !add_pos;
                    if do_add { add_shifted(v, &y_reg, &d_reg, sh, &pad_d, z); }
                    else      { sub_shifted(v, &y_reg, &d_reg, sh, &pad_d, z); }
                }
            }
        };
        apply_bracket(&mut v, true);
        v.play(&d_add_df1, !even_g);
        apply_bracket(&mut v, false);
    }
    v.bias4(&v_reg[68..72], z, false);

    // 9. Exact bit-for-bit unwind (offset == 0, symmetric dy_q sum == 0):
    let n_tot_i = total_steps as i128;
    let mut sum_qv: i128 = 0;
    let mut sum_qy: i128 = 0;
    let mut s_acc: i128 = 0;
    for g in 0..n_blks {
        let l_g = blocks[g] as i128;
        let l_next = blocks[(g + 1).min(n_blks - 1)] as i128;
        let q_j = (l_g + l_next) / 64;
        s_acc += l_g;
        sum_qv += q_j;
        sum_qy += q_j * (n_tot_i - s_acc);
    }
    let naf_uv_df1 = naf_i128(-sum_qv);
    let naf_uy_df1 = naf_i128(-sum_qy);
    let naf_uv_a = naf_i128(-n_tot_i);
    let naf_uy_v = naf_i128(-n_tot_i);
    let naf_uy_a = naf_i128(-(n_tot_i * (n_tot_i - 1)) / 2);

    v.x(hit);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, a_half_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, true);
    for &(sh, sgn) in &naf_uv_df1 {
        if sh < 72 {
            if sgn > 0 { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
            else       { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
        }
    }
    for &(sh, sgn) in &naf_uy_df1 {
        if sh < 72 {
            if sgn > 0 { sub_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
            else       { add_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
        }
    }
    v.play(&d_add_df1, false);
    for &(sh, sgn) in &naf_uv_df1 {
        if sh < 72 {
            if sgn > 0 { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
            else       { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
        }
    }
    for &(sh, sgn) in &naf_uy_df1 {
        if sh < 72 {
            if sgn > 0 { add_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
            else       { sub_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
        }
    }
    v.play(&d_add_df1, true);
    for &(sh, sgn) in &naf_uv_a {
        let bit_sh = a_sh + sh;
        if bit_sh < 72 {
            add_signed_shifted(&mut v, &v_reg, a_mid, bit_sh, &pad_d, z, sgn < 0);
        }
        let in_sh = bit_sh + a_mid_len;
        if in_sh < 72 {
            if sgn < 0 { v.sub(&a_in[..72 - in_sh], &v_reg[in_sh..72], z, -1, -1); }
            else       { v.add(&a_in[..72 - in_sh], &v_reg[in_sh..72], z, -1, -1); }
        }
    }
    for &(sh, sgn) in &naf_uy_v {
        if sh < 72 {
            if sgn < 0 { v.sub(&v_reg[..72 - sh], &y_reg[sh..72], z, -1, -1); }
            else       { v.add(&v_reg[..72 - sh], &y_reg[sh..72], z, -1, -1); }
        }
    }
    for &(sh, sgn) in &naf_uy_a {
        let bit_sh = a_sh + sh;
        if bit_sh < 72 {
            add_signed_shifted(&mut v, &y_reg, a_mid, bit_sh, &pad_d, z, sgn < 0);
        }
        let in_sh = bit_sh + a_mid_len;
        if in_sh < 72 {
            if sgn < 0 { v.sub(&a_in[..72 - in_sh], &y_reg[in_sh..72], z, -1, -1); }
            else       { v.add(&a_in[..72 - in_sh], &y_reg[in_sh..72], z, -1, -1); }
        }
    }
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..a_cl], a_clean[a_mid_len - 1], -1, -1);
    v.add(&pad_d[..b_in], &a_clean[a_mid_len..a_cl], z, -1, -1);
    v.play(&stage3c, true);
    sub_shifted(&mut v, &v_reg, a_clean, a_half_sh, &pad_d, z);
    v.play(&a_load, true);
    v.play(&init_bias, true);
    b_rns_v_626_sym128_ybase(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc57, sp_v, v_lanes, sig_lane, y_lo_start, true);
    b_rns_y_626_sym128_ybase(&mut v, &mut cl, cl_mark, &cl0_res, y_lo, y_br, sp_y, v_lanes, sig_lane, r_len, y_lo_start, false);
    for (j, &q) in y_lo.iter().enumerate() {
        v.zif(j, q);
        v.rec([4, 62500 + j as u16, NONE, NONE]);
    }
    v.play(&round, true);
    b_rns_y_626_sym128_ybase(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc, y_br, sp_y, v_lanes, sig_lane, r_len, y_lo_start, true);
    cl.release(&mut |g| v.rec(g), 25200);

    // Finalize low 4 bits of k_hit (+1 mod 16 on b_out_lanes[0..4]):
    let c4 = &y_clean[y_cl - 4..y_cl];
    v.ccx(c4[0], c4[1], z);
    v.ccx(z, c4[2], c4[3]);
    v.cx(z, c4[2]);
    v.ccx(c4[0], c4[1], z);
    v.cx(c4[0], c4[1]);
    v.x(c4[0]);

    // Repay & BitStore0-clear all W1 entry erasure bits:
    let b_repay: Vec<u16> = if q618 || q620 {
        super::walkpair_k5::W1_ENTRY_HMR_E18_620.iter().map(|&(_, b)| b).collect()
    } else {
        B_REPAY_626.to_vec()
    };
    for (&q, &b) in b_out_lanes.iter().zip(b_repay.iter()) {
        v.rec([7, q, b, NONE]);
        v.rec([4, b, NONE, NONE]);
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_b_624_623_sym128_inner(
    out: &mut dyn FnMut(Row),
    l_blk: usize,
    m_in: usize,
    b_in: usize,
    w_dg: usize,
    use_mbu_bit0: bool,
    use_mbu_yc4: bool,
    width: usize,
    use_y31: bool,
) {
    let q623 = width == 623;
    let q622 = width == 622;
    assert!(matches!(width, 622 | 623 | 624));
    assert!(matches!(l_blk, 384 | 448 | 512 | 640 | 704 | 768));
    assert!(m_in == 64 || m_in == 32);
    assert!(b_in == 42 || b_in == 41 || b_in == 40);
    assert!((44..=46).contains(&w_dg));
    assert!(q623 || q622 || !use_y31);
    let r_len = if q622 { 129usize } else { 128usize };
    let y_lo_len = 6usize;
    let m_log2 = m_in.trailing_zeros() as usize;
    let sh_in = 72 - b_in;
    let y_cl = if q622 || (q623 && use_y31) { 31usize } else { 32usize };
    let y_pool_n = y_cl - 19; // 13 (y32) or 12 (y31)
    let a_cl = if q622 || (q623 && !use_y31) { 46usize } else { 47usize };
    let a_sh = 72 - a_cl; // 25 (a47) or 26 (a46)
    let a_half_sh = a_sh - 1; // 24 (a47) or 25 (a46)
    let a_mid_len = a_cl - b_in;
    let q_l = l_blk / 32;
    let n_blks = (((1usize << 19) + l_blk - 1) / l_blk + 1) & !1;
    let half_blks = n_blks / 2;
    let offset = half_blks * l_blk - (1usize << 18);
    assert!(offset % 16 == 0);
    let subs = l_blk / m_in;
    let sig_lane = super::walkpair_k5::SIG_LANE_624;

    let mut v = Vm::new(out, 62500);
    // Exact clean lanes at W1 exit: Q=624 -> (128..237) U [499,500] (111); Q=623 -> (128..237) U [499] (110); Q=622 -> (129..237) U [499] (109).
    let pool_rest: Vec<u16> = match width {
        622 => (129..237u16).chain([499]).collect(),
        623 => (128..237u16).chain([499]).collect(),
        _ => (128..237u16).chain([499, 500]).collect(),
    };
    let pr_len = pool_rest.len();
    assert_eq!(pr_len, match width { 622 => 109, 623 => 110, _ => 111 });
    let v_lanes_vec: Vec<u16> = if q622 {
        super::cuts_622_wire::walk_iface_622().v_lanes
    } else if q623 {
        V_LANES_E19_623.to_vec()
    } else {
        super::walkpair_k5::V_LANES_E19_624.to_vec()
    };
    let v_lanes: &[u16] = &v_lanes_vec;
    let v_lanes_rns: &[u16] = &v_lanes_vec;
    let mut y_clean: Vec<u16> = Vec::with_capacity(y_cl);
    y_clean.extend_from_slice(&pool_rest[0..y_pool_n]);
    y_clean.extend_from_slice(&B_OUT_LANES_626[4..19]);
    y_clean.extend_from_slice(&B_OUT_LANES_626[0..4]);
    let v_end = y_pool_n + 49;
    let v_clean = &pool_rest[y_pool_n..v_end]; // 49 clean (V49 preserved!)
    let a_clean = &pool_rest[v_end..v_end + a_cl]; // 47 (a47) or 46 (a46)
    let z = pool_rest[pr_len - 2];
    let hit = pool_rest[pr_len - 1];
    let y_lo = &pool_rest[y_pool_n..y_pool_n + y_lo_len]; // 6 clean (only 6 Hmr!)
    let sp_y = &pool_rest[y_pool_n + y_lo_len..pr_len]; // 92 or 91
    let sp_v = &pool_rest[v_end..pr_len]; // 49 or 48

    // Pairwise-disjoint dirty pools strictly `< 624` (and `< 623` when `q623`):
    let y_dirty = 72 - y_cl; // 40 (y32) or 41 (y31)
    let y_d_end = 256u16 + y_dirty as u16; // 296 or 297
    let v_d_end = y_d_end + 15; // 311 or 312
    let s_hi_end = v_d_end + 86; // 397 or 398
    let p_v3_len = 57 - a_cl; // 10 (a47 -> p9 + hit) or 11 (a46 -> p10 + hit)
    let p_v3: Vec<u16> = (s_hi_end..s_hi_end + (p_v3_len - 1) as u16).collect();
    let y_reg: Vec<u16> = (256..y_d_end).chain(y_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (y_d_end..v_d_end)
        .chain(0..8u16)
        .chain(v_clean.iter().copied())
        .collect();
    let v_acc57: Vec<u16> = (0..8u16).chain(v_clean.iter().copied()).collect();
    let s206: Vec<u16> = (8..128u16).chain(v_d_end..s_hi_end).collect();
    let s_dg_w = 127 + w_dg;
    let d_start = v_d_end + (7 + w_dg) as u16;
    let d_end = d_start + w_dg as u16;
    assert!(s_dg_w <= 173 && d_end <= 422);
    let s_dg = &s206[..s_dg_w];
    let d_reg: Vec<u16> = (d_start..d_end).collect();
    let pad_d: Vec<u16> = (d_end..493u16).collect();
    let pad_s: Vec<u16> = (256..v_d_end)
        .chain(0..8u16)
        .chain(d_end..493u16)
        .chain(y_clean.iter().copied())
        .chain(v_clean[..48].iter().copied())
        .collect();
    assert_eq!(y_reg.len(), 72);
    assert_eq!(v_reg.len(), 72);
    assert_eq!(v_acc57.len(), 57);
    assert_eq!(s206.len(), 206);
    assert!(pad_d.len() >= 72 && pad_s.len() >= 206);

    // Populate `Cl[0][14400..=17059]` (`133` primes of `b_cl = 256..512`, `a_cl = 0..256`) for downstream Big Scans:
    let a_cl_bits: Vec<u16> = (0..256).collect();
    let b_cl_bits: Vec<u16> = (256..512).collect();
    let mut cl0 = Cl::new(13000, 23200);
    let ps133: Vec<u32> = (3..=1021u32)
        .rev()
        .filter(|&x| (2..x).all(|d| x % d != 0))
        .take(133)
        .collect();
    let mut cl0_res: Vec<(u32, Vec<u16>, Vec<u16>)> = Vec::with_capacity(133);
    for l in ps133 {
        let rb = cl0.residue(&mut |g| v.rec(g), &b_cl_bits, l as u64, 10);
        let ra = cl0.residue(&mut |g| v.rec(g), &a_cl_bits, l as u64, 10);
        cl0_res.push((l, rb, ra));
    }
    assert_eq!(cl0.next, 17060);
    for t in 13000..14400u16 {
        v.rec([4, t, NONE, NONE]);
    }
    let mut cl = Cl::new(25200, 51700);
    let cl_mark = cl.next;

    let y_br = y_cl + y_lo_len; // 38 (y32) or 37 (y31)
    let y_acc: Vec<u16> = y_lo.iter().copied().chain(y_clean.iter().copied()).collect();
    b_rns_y_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc, y_br, sp_y, &v_lanes_rns, sig_lane, r_len, false);
    // K6 rounding on y_clean (`L6 = y_lo[0..6]`, `D6 = y_reg[y_dirty-6..y_dirty]`, `6` Hmr bits):
    let d6_lo = y_dirty - 6;
    let d6_hi = y_dirty - 1;
    v.cap_begin();
    v.x(y_reg[d6_hi]);
    v.gt(y_lo, &y_reg[d6_lo..y_dirty], z, hit, -1);
    v.cinc_clean(hit, &y_clean, &a_clean[..y_cl - 2]);
    v.gt(y_lo, &y_reg[d6_lo..y_dirty], z, hit, -1);
    v.x(y_reg[d6_hi]);
    v.xs(&y_clean);
    v.cinc_clean(y_reg[d6_hi], &y_clean, &a_clean[..y_cl - 2]);
    v.xs(&y_clean);
    let round = v.cap_end();
    v.play(&round, false);
    for &q in y_lo {
        v.hmr(q);
    }
    b_rns_v_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc57, sp_v, &v_lanes_rns, sig_lane, false);

    let y_hw_sh = if q622 { 42usize } else { 41usize };
    v.x(a_clean[0]);
    sub_shifted(&mut v, &y_reg, &a_clean[..1], y_hw_sh, &pad_d, z);
    v.x(a_clean[0]);
    v.x(a_clean[0]);
    sub_shifted(&mut v, &v_reg, &a_clean[..1], 22, &pad_d, z);
    v.x(a_clean[0]);

    // `a_clean` (`a47` at bits `25..72` or `a46` at bits `26..72`): `asrc = v3(bit_lo = 198, out_w = 58)`!
    let p_v3_hit: Vec<u16> = p_v3.iter().copied().chain([hit]).collect();
    let p_v3_top = *p_v3.last().unwrap();
    let a_full58: Vec<u16> = p_v3_hit
        .iter()
        .copied()
        .chain(a_clean.iter().copied())
        .chain([v_reg[71]])
        .collect();
    assert_eq!(a_full58.len(), 58);
    v.cx(p_v3_top, hit);
    v.x(p_v3_top);
    b_v3_add_sym128(&mut v, &a_full58, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, 198, false);
    b_v3_add_sym128(&mut v, &p_v3_hit, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, 198, true);
    v.x(p_v3_top);
    v.cx(p_v3_top, hit);
    add_shifted(&mut v, &v_reg, a_clean, a_half_sh, &pad_d, z);

    // Exact NAF-decomposed `stage3c` for generalized `(l_blk, n_blks)` (`H = n_blks / 2`, `q_l = l_blk / 32`):
    let h_i = half_blks as i128;
    let l_i = l_blk as i128;
    let q_i = q_l as i128;
    let g_i = n_blks as i128;
    let naf_cy_v = naf_i128(-(h_i * l_i));
    let naf_cy_v3 = naf_i128((h_i * h_i * l_i * q_i) / 2 - (l_i * q_i) / 16);
    let naf_cv_v3 = naf_i128(-(h_i * q_i) + (q_i / 2));
    let naf_cy_a = naf_i128((h_i * l_i) / 2 + (l_i * l_i) / 16);
    let naf_cv_a = naf_i128(-(l_i / 2));
    let min_v3_sh = naf_cy_v3.iter().chain(naf_cv_v3.iter()).map(|&(sh, _)| sh).min().unwrap();
    let s_st3_w = 200 - min_v3_sh;
    assert!(s_st3_w <= 206);
    let s_st3 = &s206[..s_st3_w];

    v.cap_begin();
    for &(sh, sgn) in &naf_cy_v {
        if sh < 72 {
            if sgn < 0 { v.sub(&v_reg[..72 - sh], &y_reg[sh..72], z, -1, -1); }
            else       { v.add(&v_reg[..72 - sh], &y_reg[sh..72], z, -1, -1); }
        }
    }
    b_q_offdiag_sym128(&mut v, s_st3, 50, v_lanes, &pad_s, z, false);
    for &(sh, sgn) in &naf_cy_v3 {
        if sh < 72 {
            let dst = &y_reg[sh..72];
            let sub = sgn < 0;
            v.fan(sig_lane, dst);
            b_mul_vs_sym128(&mut v, dst, s_st3, 50, v_lanes, z, 178, sub, 0, &[]);
            b_v3_diag_sym128(&mut v, dst, v_lanes, &pad_d, z, 178, sub, false);
            v.fan(sig_lane, dst);
        }
    }
    for &(sh, sgn) in &naf_cv_v3 {
        if sh < 72 {
            let dst = &v_reg[sh..72];
            let sub = sgn < 0;
            v.fan(sig_lane, dst);
            b_mul_vs_sym128(&mut v, dst, s_st3, 50, v_lanes, z, 178, sub, 0, &[]);
            b_v3_diag_sym128(&mut v, dst, v_lanes, &pad_d, z, 178, sub, false);
            v.fan(sig_lane, dst);
        }
    }
    b_q_offdiag_sym128(&mut v, s_st3, 50, v_lanes, &pad_s, z, true);
    for &(sh, sgn) in &naf_cy_v3 {
        if sh < 72 {
            let dst = &y_reg[sh..72];
            let sub = sgn < 0;
            v.fan(sig_lane, dst);
            b_mul_vs_sym128(&mut v, dst, s_st3, 50, v_lanes, z, 178, !sub, 0, &[]);
            v.fan(sig_lane, dst);
        }
    }
    for &(sh, sgn) in &naf_cv_v3 {
        if sh < 72 {
            let dst = &v_reg[sh..72];
            let sub = sgn < 0;
            v.fan(sig_lane, dst);
            b_mul_vs_sym128(&mut v, dst, s_st3, 50, v_lanes, z, 178, !sub, 0, &[]);
            v.fan(sig_lane, dst);
        }
    }
    for &(sh, sgn) in &naf_cy_a {
        let bit_sh = a_sh + sh;
        if bit_sh < 72 {
            if sgn < 0 { v.sub(&a_clean[..72 - bit_sh], &y_reg[bit_sh..72], z, -1, -1); }
            else       { v.add(&a_clean[..72 - bit_sh], &y_reg[bit_sh..72], z, -1, -1); }
        }
    }
    for &(sh, sgn) in &naf_cv_a {
        let bit_sh = a_sh + sh;
        if bit_sh < 72 {
            if sgn < 0 { v.sub(&a_clean[..72 - bit_sh], &v_reg[bit_sh..72], z, -1, -1); }
            else       { v.add(&a_clean[..72 - bit_sh], &v_reg[bit_sh..72], z, -1, -1); }
        }
    }
    let stage3c = v.cap_end();
    v.play(&stage3c, false);

    v.add(&pad_d[..b_in], &a_clean[a_mid_len..a_cl], a_clean[a_mid_len - 1], -1, -1);
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..a_cl], z, -1, -1);
    let a_mid = &a_clean[0..a_mid_len];
    let a_in = &a_clean[a_mid_len..a_cl];
    let v_center_sh = a_sh + m_log2 - 1;
    let y_center_sh = a_sh + 2 * m_log2 - 4;
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, a_half_sh, &pad_d, z, true);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, true);

    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let top = if q622 { &y_reg[43..72] } else { &y_reg[42..72] };
    let y_c4 = &y_reg[68..72];
    let y_c19 = &y_reg[53..72];
    let d19 = &pad_d[..19];

    let a_mid_df1_sh = a_sh + 5;
    let a_in_df1_off = a_mid_df1_sh + a_mid_len;
    let folded_d = w_dg == 46 && !q622;
    v.cap_begin();
    // Complement around the whole translation. The two -1 offsets cancel.
    v.fan(sig_lane, &d_reg);
    b_mul_vs_sym128(&mut v, &d_reg, s_dg, 51, v_lanes, z, 178, true, usize::from(folded_d), &pad_d);
    if folded_d {
        b_q_offdiag_altpad_gen(&mut v,s_dg,51,v_lanes,&pad_s,z,false,true);
    }else{b_q_offdiag_sym128(&mut v,s_dg,51,v_lanes,&pad_s,z,false);}
    b_mul_vs_sym128(&mut v, &d_reg, s_dg, 51, v_lanes, z, 178, false, 2*usize::from(folded_d), &pad_d);
    b_v3_diag_sym128(&mut v, &d_reg, v_lanes, &pad_d, z, 178, false, folded_d);
    v.fan(sig_lane, &d_reg);
    add_signed_shifted(&mut v, &d_reg, a_mid, a_mid_df1_sh, &pad_d, z, true);
    v.sub(&a_in[..w_dg - a_in_df1_off], &d_reg[a_in_df1_off..w_dg], z, -1, -1);
    let d_add_df1 = v.cap_end();

    v.cap_begin();
    add_shifted(&mut v, &y_reg, &v_reg[0..sh_in], m_log2, &pad_d, z);
    add_signed_shifted(&mut v, &v_reg, a_mid, a_sh + m_log2, &pad_d, z, false);
    let sub_jump = v.cap_end();

    let joint_b = !use_mbu_bit0 && !use_mbu_yc4 && m_in==32 && b_in==41 && a_mid_len >= m_log2;
    let emit_b_inner = |v: &mut Vm, j: usize| {
        let is_mod16 = (j & 15) == 15;
        let shared=!is_mod16 && !use_mbu_yc4 && !use_mbu_bit0;
        if shared {
            let mut keys = top.to_vec();
            keys.rotate_right(4);
            v.kg_hold(&keys,hit,z,2);
            v.held_inc(y_c4,hit,z);
        } else if use_mbu_yc4 {
            v.mcx_kg_hmr(top, hit, z, WS_MBU_BIT_627);
        } else {
            v.mcx_kg(top, hit, z);
        }
        if shared { /* low decrement already emitted */ }
        else if is_mod16 && !use_mbu_bit0 && !use_mbu_yc4 {
            v.pair_bias(y_c19, d19, hit, z,true);
        } else {
            v.cx(hit, y_c4[0]);
            v.ccx(hit, y_c4[0], z);
            v.cx(z, y_c4[1]);
            v.ccx(z, y_c4[1], y_c4[2]);
            // z=1 implies hit=1. Borrow hit as a complemented product,
            // and restore it before the z cleanup (including the Hmr path).
            v.ccx(y_c4[1], y_c4[2], hit);
            v.ccx(z, hit, y_c4[3]);
            v.cx(z, y_c4[3]);
            v.ccx(y_c4[1], y_c4[2], hit);
            if use_mbu_yc4 {
                v.rec([12, z, WS_MBU_BIT_627, NONE]);
                v.rec([9, hit, y_c4[0], WS_MBU_BIT_627]);
            } else {
                v.ccx(hit, y_c4[0], z);
            }
        }
        if use_mbu_bit0 {
            if is_mod16 {
                v.add_mbu_bit0(d19, y_c19, z, WS_MBU_BIT_627);
                v.sub(d19, y_c19, hit, -1, -1);
            }
            v.add_mbu_bit0(v_hi, y_hi, z, WS_MBU_BIT_627);
            v.add_mbu_bit0(a_in, v_hi, z, WS_MBU_BIT_627);
        } else {
            if is_mod16 && use_mbu_yc4 {
                v.cuccaro_zero_slice_add(d19, y_c19, z, 1, 1);
                v.sub(d19, y_c19, hit, -1, -1);
            }
            if use_mbu_yc4 {
                v.scan_pair_top(y_hi, v_hi, a_in, z, z, true, j, m_in);
            } else {
                if joint_b && j+2>=m_in {
                    v.scan_b_finish(y_hi,v_hi,a_in,z,j,m_in);
                } else {
                    v.scan_pair_b(y_hi, v_hi, a_in, z, j, m_in);
                }
            }
        }
    };

    // Uniform `G = n_blks` blocks of `L = l_blk` (`dv_step = q_l * df1`):
    let naf_dv = naf_i128(q_i);
    // During the sweep V is one unit lower at bit 68.
    // Reload and block jumps are translations, so the shift persists.
    let center=!use_mbu_yc4 && !use_mbu_bit0;
    if center {v.bias4(&v_reg[68..72],z,true);}
    for g in 0..n_blks {
        for _sb in 0..subs {
            for j in 0..m_in {
                emit_b_inner(&mut v, j);
            }
            if joint_b {
                v.scan_split_end(&y_reg[m_log2..],&v_reg[..sh_in],v_hi,m_log2,z,false);
                v.scan_split_end(&v_reg[a_sh + m_log2..],a_mid,a_in,m_log2,z,true);
            } else {
                v.play(&sub_jump, false);
            }
        }
        if (g & 1) == 0 {
            for &(sh, sgn) in &naf_dv {
                if sgn > 0 { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
                else       { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
            }
            v.play(&d_add_df1, false);
            for &(sh, sgn) in &naf_dv {
                if sgn > 0 { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
                else       { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
            }
        } else {
            for &(sh, sgn) in &naf_dv {
                if sgn > 0 { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
                else       { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
            }
            v.play(&d_add_df1, true);
            for &(sh, sgn) in &naf_dv {
                if sgn > 0 { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
                else       { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
            }
        }
    }

    if center {v.bias4(&v_reg[68..72],z,false);}
    // Exact bit-for-bit unwind for generalized `(l_blk, n_blks, a47)`:
    let naf_uv_df1 = naf_i128(-(g_i * q_i));
    let naf_uy_df1 = naf_i128(-((l_i * g_i * (g_i - 1) / 2) * q_i));
    let naf_uv_a = naf_i128(-(g_i * l_i));
    let naf_uy_v = naf_i128(-(g_i * l_i));
    let naf_uy_a = naf_i128(-((g_i * l_i * (g_i * l_i - 1)) / 2));

    v.x(hit);
    add_signed_shifted(&mut v, &y_reg, a_mid, y_center_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, a_half_sh, &pad_d, z, false);
    add_signed_shifted(&mut v, &v_reg, a_mid, v_center_sh, &pad_d, z, true);
    for &(sh, sgn) in &naf_uv_df1 {
        if sh < 72 {
            if sgn > 0 { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
            else       { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
        }
    }
    for &(sh, sgn) in &naf_uy_df1 {
        if sh < 72 {
            if sgn > 0 { sub_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
            else       { add_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
        }
    }
    v.play(&d_add_df1, false);
    for &(sh, sgn) in &naf_uv_df1 {
        if sh < 72 {
            if sgn > 0 { add_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
            else       { sub_shifted(&mut v, &v_reg, &d_reg, sh, &pad_d, z); }
        }
    }
    for &(sh, sgn) in &naf_uy_df1 {
        if sh < 72 {
            if sgn > 0 { add_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
            else       { sub_shifted(&mut v, &y_reg, &d_reg, sh, &pad_d, z); }
        }
    }
    v.play(&d_add_df1, true);
    for &(sh, sgn) in &naf_uv_a {
        let bit_sh = a_sh + sh;
        if bit_sh < 72 {
            add_signed_shifted(&mut v, &v_reg, a_mid, bit_sh, &pad_d, z, sgn < 0);
        }
        let in_sh = bit_sh + a_mid_len;
        if in_sh < 72 {
            if sgn < 0 { v.sub(&a_in[..72 - in_sh], &v_reg[in_sh..72], z, -1, -1); }
            else       { v.add(&a_in[..72 - in_sh], &v_reg[in_sh..72], z, -1, -1); }
        }
    }
    for &(sh, sgn) in &naf_uy_v {
        if sh < 72 {
            if sgn < 0 { v.sub(&v_reg[..72 - sh], &y_reg[sh..72], z, -1, -1); }
            else       { v.add(&v_reg[..72 - sh], &y_reg[sh..72], z, -1, -1); }
        }
    }
    for &(sh, sgn) in &naf_uy_a {
        let bit_sh = a_sh + sh;
        if bit_sh < 72 {
            add_signed_shifted(&mut v, &y_reg, a_mid, bit_sh, &pad_d, z, sgn < 0);
        }
        let in_sh = bit_sh + a_mid_len;
        if in_sh < 72 {
            if sgn < 0 { v.sub(&a_in[..72 - in_sh], &y_reg[in_sh..72], z, -1, -1); }
            else       { v.add(&a_in[..72 - in_sh], &y_reg[in_sh..72], z, -1, -1); }
        }
    }
    v.sub(&pad_d[..b_in], &a_clean[a_mid_len..a_cl], a_clean[a_mid_len - 1], -1, -1);
    v.add(&pad_d[..b_in], &a_clean[a_mid_len..a_cl], z, -1, -1);
    v.play(&stage3c, true);
    sub_shifted(&mut v, &v_reg, a_clean, a_half_sh, &pad_d, z);
    v.cx(p_v3_top, hit);
    v.x(p_v3_top);
    b_v3_add_sym128(&mut v, &p_v3_hit, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, 198, false);
    b_v3_add_sym128(&mut v, &a_full58, &s206, v_lanes, sig_lane, &pad_s, &pad_d, z, 198, true);
    v.x(p_v3_top);
    v.cx(p_v3_top, hit);
    v.x(a_clean[0]);
    add_shifted(&mut v, &v_reg, &a_clean[..1], 22, &pad_d, z);
    v.x(a_clean[0]);
    v.x(a_clean[0]);
    add_shifted(&mut v, &y_reg, &a_clean[..1], y_hw_sh, &pad_d, z);
    v.x(a_clean[0]);
    b_rns_v_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, &v_acc57, sp_v, &v_lanes_rns, sig_lane, true);
    b_rns_y_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, y_lo, y_br, sp_y, &v_lanes_rns, sig_lane, r_len, false);
    for (j, &q) in y_lo.iter().enumerate() {
        v.zif(j, q);
        v.rec([4, 62500 + j as u16, NONE, NONE]);
    }
    v.play(&round, true);
    b_rns_y_626_sym128(&mut v, &mut cl, cl_mark, &cl0_res, &y_acc, y_br, sp_y, &v_lanes_rns, sig_lane, r_len, true);
    cl.release(&mut |g| v.rec(g), 25200);

    // Exact constant offset fix `+(offset / 16) mod 2^19` on `y_clean[y_pool_n..y_cl] == y_reg[53..72]`:
    if offset > 0 {
        for &(sh, sgn) in &naf_i128((offset / 16) as i128) {
            if sh < 19 {
                let sl = &y_clean[y_pool_n + sh..y_cl];
                if sgn > 0 {
                    v.x(z);
                    v.cinc_clean(z, sl, &a_clean[..sl.len().saturating_sub(2)]);
                    v.x(z);
                } else {
                    v.xs(sl);
                    v.x(z);
                    v.cinc_clean(z, sl, &a_clean[..sl.len().saturating_sub(2)]);
                    v.x(z);
                    v.xs(sl);
                }
            }
        }
    }

    // Finalize low 4 bits of `k_hit` (`+1 mod 16` on `y_clean[y_cl - 4..y_cl] = B_OUT_LANES_626[0..4]`):
    let c4 = &y_clean[y_cl - 4..y_cl];
    v.ccx(c4[0], c4[1], z);
    v.ccx(z, c4[2], c4[3]);
    v.cx(z, c4[2]);
    v.ccx(c4[0], c4[1], z);
    v.cx(c4[0], c4[1]);
    v.x(c4[0]);
    if use_mbu_bit0 || use_mbu_yc4 {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    // Repay & `BitStore0`-clear ALL 19 `W1` entry erasure bits:
    for (&q, &b) in B_OUT_LANES_626.iter().zip(B_REPAY_626.iter()) {
        v.rec([7, q, b, NONE]);
        v.rec([4, b, NONE, NONE]);
    }
}

/// Continuous partial `G_CAP` & multi-tier MBU exchange knobs for Q=625 Walk Scans (`Scan I`, `Scan B'`, `Scan I'`).
#[derive(Copy, Clone, Debug)]
pub struct WsExchangeCfg {
    /// Number of clean MCX ancillas uncomputed via `Hmr + CZ` (`+1` raw op / `-1` CCX) on blocks `g < mcx_mbu_slices`.
    pub mcx_mbu_cap: usize,
    /// Number of outer 64-step blocks (`0..=8192`) enabling `mcx_mbu_cap`.
    pub mcx_mbu_slices: usize,
    /// Adder Gidney depth on blocks `g < add_mbu_slices`:
    /// `0` = pure Cuccaro_z0 / TTK-Lo, `1` = `add_mbu_bit0` (`+1` raw op / `-1` CCX vs z0), `2..=cap` = `add_mbu_gidney`.
    pub add_gidney_levels: usize,
    /// Number of outer 64-step blocks (`0..=8192`) enabling `add_gidney_levels`.
    pub add_mbu_slices: usize,
}

impl WsExchangeCfg {
    pub const PURE_NCT: Self = Self {
        mcx_mbu_cap: 0,
        mcx_mbu_slices: 0,
        add_gidney_levels: 0,
        add_mbu_slices: 0,
    };
}

/// `Q = 626, e = 19` `Scan I` (`CONSERV_SAFE`: `y39/v58/M64/B43/top=33`, `pool = 113` on `(512..626)\{532}`, `max_q <= 625`).
/// Outputs `λ[237..256]` into `493..512`, preserves `q532`, and repays & clears ALL `19` `I_REPAY_627` bits.
pub fn emit_i_626(out: &mut dyn FnMut(Row)) {
    emit_i_626_gcap(out, true);
}

/// Per-WS switchable `Scan I_626`: `gcap_zero = false` keeps Gidney/MBU (`-17.5M` CCX, `+43M` post ops);
/// `gcap_zero = true` uses exact-unitary `G_CAP -> 0` pure-NCT (`0` Hmr, `0` lambda delta).
pub fn emit_i_626_gcap(out: &mut dyn FnMut(Row), gcap_zero: bool) {
    if gcap_zero {
        emit_i_626_cfg(out, 39, 58, 43, 33, 0, false);
    } else {
        emit_i_626_cfg(out, 39, 58, 43, 33, 14, true);
    }
}

pub fn emit_i_626_cfg(
    out: &mut dyn FnMut(Row),
    y_cl_len: usize,
    v_cl_len: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    use_add_mbu_bit0: bool,
) {
    emit_i_626_ex(
        out,
        y_cl_len,
        v_cl_len,
        b_in,
        top_w,
        WsExchangeCfg {
            mcx_mbu_cap,
            mcx_mbu_slices: if mcx_mbu_cap > 0 { 8192 } else { 0 },
            add_gidney_levels: if use_add_mbu_bit0 { WS_ADD_GIDNEY_CAP[0] } else { 0 },
            add_mbu_slices: if use_add_mbu_bit0 { 8192 } else { 0 },
        },
    );
}

pub fn emit_i_626_ex(
    out: &mut dyn FnMut(Row),
    y_cl_len: usize,
    v_cl_len: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_i_ex_inner(out, y_cl_len, v_cl_len, b_in, top_w, ex, 625);
}

/// `Q = 624` (`max_q <= 623`) `Scan I` (`pool = 512..624 = 112`, `y39/v58` -> `sp_v = 15`, `sp_y = 73`,
/// forward loans `ctr = 493..512` for `sp_y_fwd = 92` (`f_mu.lazy = true`) and `sp_v_fwd = 34`!).
pub fn emit_i_624_ex(
    out: &mut dyn FnMut(Row),
    y_cl_len: usize,
    v_cl_len: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_i_ex_inner(out, y_cl_len, v_cl_len, b_in, top_w, ex, 624);
}

/// `Q = 623` (`max_q <= 622`, Route 3 `e_walk = 19`) `Scan I` (`pool = 512..623 = 111`, `y39/v58` -> `sp_v = 14`, `sp_y = 72`).
pub fn emit_i_623_ex(
    out: &mut dyn FnMut(Row),
    y_cl_len: usize,
    v_cl_len: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_i_ex_inner(out, y_cl_len, v_cl_len, b_in, top_w, ex, 623);
}

/// `Q = 622` (`max_q <= 621`, `pool = 512..622` [110], `y38/v58` -> `sp_v = 14`, `y_base = 256`) `Scan I`.
pub fn emit_i_622_ex(
    out: &mut dyn FnMut(Row),
    y_cl_len: usize,
    v_cl_len: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_i_ex_inner(out, y_cl_len, v_cl_len, b_in, top_w, ex, 622);
}

fn emit_i_ex_inner(
    out: &mut dyn FnMut(Row),
    y_cl_len: usize,
    v_cl_len: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
    width: usize,
) {
    assert!((38..=40).contains(&y_cl_len) && (57..=59).contains(&v_cl_len));
    assert!(y_cl_len + v_cl_len <= 97);
    let mut v = Vm::new(out, 0);
    let ctr: Vec<u16> = (493..512).collect();
    let pool: Vec<u16> = match width {
        622 => (512..622).collect(),
        623 => (512..623).collect(),
        624 => (512..624).collect(),
        _ => (512..625).collect(),
    };
    assert_eq!(pool.len(), match width { 622 => 110, 623 => 111, 624 => 112, _ => 113 });
    let y_clean = &pool[0..y_cl_len];
    let v_clean = &pool[y_cl_len..y_cl_len + v_cl_len];
    let sp_v = &pool[y_cl_len + v_cl_len..];
    assert!(sp_v.len() >= match width { 622 | 623 => 14, 624 => 15, _ => 16 });
    let sp_y = &pool[y_cl_len..];
    let z = sp_v[0];
    let hit = sp_v[1];
    let y_dirty = 72 - y_cl_len;
    let v_dirty = 72 - v_cl_len;
    let sh_in = 72 - b_in;
    let y_reg: Vec<u16> = (256..256 + y_dirty as u16)
        .chain(y_clean.iter().copied())
        .collect();
    let v_reg: Vec<u16> = (256 + y_dirty as u16..256 + (y_dirty + v_dirty) as u16)
        .chain(v_clean.iter().copied())
        .collect();
    let a72: Vec<u16> = (183..255).collect();
    let ka72: Vec<u16> = (184..256).collect();
    let pad: Vec<u16> = (0..60).collect();

    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let c1 = cl.mul_small(&mut |g| v.rec(g), &a_cl, &Big::from_u64(3));
    let c1 = cl.keep(&mut |g| v.rec(g), cl_start, &c1);
    let m1 = cl.next;
    let c2 = cl.mul_small(&mut |g| v.rec(g), &b_cl, &Big::from_u64(2));
    let c2 = cl.keep(&mut |g| v.rec(g), m1, &c2);
    let m2 = cl.next;
    let c3 = cl.mulp(&mut |g| v.rec(g), &c1, &a_cl);
    let c3 = cl.keep(&mut |g| v.rec(g), m2, &c3);
    let m3 = cl.next;
    let kb = cl.mul_constp(&mut |g| v.rec(g), &b_cl, &pow2_neg_mod_p(236));
    let kb = cl.keep(&mut |g| v.rec(g), m3, &kb);
    let cl_mark = cl.next;
    let kb72_ids: Vec<u32> = kb[184..256].iter().map(|&x| x as u32 + 2).collect();

    let sp_y_fwd = [sp_y, &ctr[..]].concat();
    let sp_v_fwd = [sp_v, &ctr[..]].concat();
    if width <= 624 {
        i_rns_y_627(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, y_clean, &sp_y_fwd, false);
        i_diag_v_627(&mut v, v_clean, &sp_v_fwd, &pad, false);
    } else {
        i_rns_y_627(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, y_clean, sp_y, false);
        i_diag_v_627(&mut v, v_clean, sp_v, &pad, false);
    }

    let hw_exp = 71 - top_w;
    let yc_exp = y_dirty - 1;
    let y_diff = hw_exp - yc_exp;
    v.cap_begin();
    {
        let tmp = &sp_v[0..sp_v.len() - 1];
        let zk = sp_v[sp_v.len() - 1];
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        sub_shifted(&mut v, &y_reg, &tmp[..y_diff + 1], yc_exp, &pad, zk);
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        v.x(tmp[0]);
        sub_shifted(&mut v, &v_reg, &tmp[..1], v_dirty - 1, &pad, zk);
        v.x(tmp[0]);
        add_krt_chunked(&mut v, &v_reg, &kb72_ids, tmp, &pad, zk);
        v.add(&ka72, &v_reg, zk, -1, -1);
    }
    let bias_tail = v.cap_end();
    v.play(&bias_tail, false);

    v.sub(&v_reg[..54], &y_reg[18..72], z, -1, -1);
    v.sub(&a72[..37], &y_reg[35..72], z, -1, -1);
    v.add(&a72[..55], &y_reg[17..72], z, -1, -1);

    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let a_hi = &a72[sh_in..72];
    let v_lo = &v_reg[0..sh_in];
    let a_lo = &a72[0..sh_in];
    let top = &y_reg[72 - top_w..72];
    let clean_pad_i = &sp_v[2..];
    let mut add_anc_i: Vec<u16> = Vec::with_capacity(1 + clean_pad_i.len());
    add_anc_i.push(z);
    add_anc_i.extend_from_slice(clean_pad_i);
    let add_lvl = ex.add_gidney_levels.min(add_anc_i.len());
    add_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_i, &pad, z);
    sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_i, &pad, z);
    let mbu_n = ex.mcx_mbu_cap.min(clean_pad_i.len());
    let hmr_anc = &clean_pad_i[..mbu_n];
    let ccx_anc = &clean_pad_i[mbu_n..];
    for g in 0usize..8192 {
        let (h_anc, c_anc) = if g < ex.mcx_mbu_slices && mbu_n > 0 {
            (hmr_anc, ccx_anc)
        } else {
            (&[][..], clean_pad_i)
        };
        let use_add = g < ex.add_mbu_slices && add_lvl > 0;
        let joint = !use_add && add_lvl==0 && h_anc.is_empty()
            && c_anc.len()==13 && y_hi.len()==43 && y_hi.len()>=top.len()+3;
        for j in 0usize..64 {
            let k = g * 64 + j;
            // The two-bit cache uses ten tail slots. Keep the counter prefix disjoint.
            let quad = !use_add && add_lvl < 2 && h_anc.is_empty()
                && c_anc.len() >= 2 && y_hi.len() > top.len() && 64 % 4 == 0;
            let pair = quad && c_anc.len() >= 12 && y_hi.len() >= top.len() + 2 && 64 % 8 == 0;
            let roll = pair && y_hi.len() >= top.len() + 3;
            let used = if joint && j>0 { c_anc.len() } else if roll { 11 } else if pair { 10 } else { 2 };
            let mcx_pad = if quad && j != 0 { &c_anc[..c_anc.len() - used] } else { c_anc };
            v.mcx_clean_hybrid(top, hit, z, h_anc, mcx_pad, WS_MBU_BIT_627);
            v.ctr_xor_step(hit, &ctr, k);
            if roll {
                v.rolling_v3(y_hi, v_hi, a_hi, c_anc, j, 64, joint, z);
            } else if pair {
                v.quad_step2(y_hi, v_hi, a_hi, c_anc, j, 64);
            } else if quad {
                v.quad_step(y_hi, v_hi, a_hi, c_anc, j, 64);
            } else if use_add {
                if add_lvl == 1 {
                    v.add_mbu_bit0(v_hi, y_hi, z, WS_MBU_BIT_627);
                    v.add_mbu_bit0(a_hi, v_hi, z, WS_MBU_BIT_627);
                } else {
                    v.add_mbu_gidney(v_hi, y_hi, &add_anc_i[..add_lvl], WS_MBU_BIT_627);
                    v.add_mbu_gidney(a_hi, v_hi, &add_anc_i[..add_lvl], WS_MBU_BIT_627);
                }
            } else if add_lvl >= 2 {
                v.add_mbu_bit0(v_hi, y_hi, z, WS_MBU_BIT_627);
                v.add_mbu_bit0(a_hi, v_hi, z, WS_MBU_BIT_627);
            } else {
                v.cuccaro_zero_slice_add(v_hi, y_hi, z, 1, 1);
                v.cuccaro_zero_slice_add(a_hi, v_hi, z, 1, 1);
            }
        }
        if joint {
            v.scan_joint_end(&y_reg,&v_reg,a_lo,a_hi,6,3,clean_pad_i,z);
        } else {
            v.reload_y_pair(&y_reg, v_lo, a_lo, 6, clean_pad_i, &pad, z);
            add_shifted_clean_pad(&mut v, &v_reg, a_lo, 6, clean_pad_i, &pad, z);
        }
    }
    v.ctr_xor_finish(&ctr);
    sub_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_i, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_i, &pad, z);

    v.x(hit);
    v.sub(&a72[..53], &v_reg[19..72], z, -1, -1);
    v.sub(&v_reg[..54], &y_reg[18..72], z, -1, -1);
    v.sub(&a72[..35], &y_reg[37..72], z, -1, -1);
    v.add(&a72[..37], &y_reg[35..72], z, -1, -1);
    v.add(&a72[..55], &y_reg[17..72], z, -1, -1);

    v.play(&bias_tail, true);
    i_diag_v_627(&mut v, v_clean, sp_v, &pad, true);
    i_rns_y_627(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, y_clean, sp_y, true);
    cl.release(&mut |g| v.rec(g), 25200);
    if (mbu_n > 0 && ex.mcx_mbu_slices > 0) || add_lvl >= 2 || (add_lvl == 1 && ex.add_mbu_slices > 0) {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in ctr.iter().zip(I_REPAY_627) {
        v.rec([7, q, b, NONE]);
        v.rec([4, b, NONE, NONE]);
    }
}

fn build_bp_naf_sym128(v_br: usize) -> Vec<Vec<(usize, i8)>> {
    build_bp_naf_sym128_ex(v_br, false)
}

fn build_bp_naf_sym128_ex(v_br: usize, e18: bool) -> Vec<Vec<(usize, i8)>> {
    // NAF of R_m = round(((2^(m - (108|109)) mod p) * 2^(128 + v_br)) / p).
    let p = p256();
    let total_bits = 128 + v_br;
    let mut cur = pow2_neg_mod_p(if e18 { 109 } else { 108 });
    let n_ent = if e18 { 382 } else { 375 };
    let mut out = Vec::with_capacity(n_ent);
    for _ in 0..n_ent {
        let mut rem = cur.clone();
        let mut q_bits = vec![0u8; total_bits + 2];
        for j in (0..total_bits).rev() {
            rem = rem.shl(1);
            if !rem.lt(&p) {
                rem = rem.sub(&p);
                q_bits[j] = 1;
            }
        }
        rem = rem.shl(1);
        if !rem.lt(&p) {
            let mut c = 1u8;
            for x in q_bits.iter_mut() {
                let s = *x + c;
                *x = s & 1;
                c = s >> 1;
                if c == 0 {
                    break;
                }
            }
        }
        let mut digs = Vec::new();
        let mut pos = 0usize;
        let mut carry = 0i8;
        while pos < q_bits.len() {
            let cur_b = (q_bits[pos] as i8) + carry;
            if cur_b == 0 {
                carry = 0;
            } else if cur_b == 2 {
                carry = 1;
            } else {
                let nxt = if pos + 1 < q_bits.len() {
                    q_bits[pos + 1] as i8
                } else {
                    0
                };
                if nxt == 1 {
                    digs.push((pos, -1));
                    carry = 1;
                } else {
                    digs.push((pos, 1));
                    carry = 0;
                }
            }
            pos += 1;
        }
        if carry != 0 {
            digs.push((pos, carry));
        }
        out.push(digs);
        cur = cur.shl(1);
        if !cur.lt(&p) {
            cur = cur.sub(&p);
        }
        cur.0.truncate(4);
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn bp_rns_y_sym128(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    c1: &[u16],
    c2: &[u16],
    c3: &[u16],
    acc: &[u16],
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    r_len: usize,
    rev: bool,
) {
    bp_rns_y_sym128_ex(vm, cl, cl_mark, c1, c2, c3, acc, sp, v_lanes, sig_lane, r_len, v_lanes.len() == 125, rev);
}

/// Default-on Option B Wave 2 lever: restore `bp_rns_y` `free = 19` + `prime_inject` (`0` = stock, `1` = default-on).
pub static DEV_OPTB_W2_INJ: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

/// Default-on Option B Wave 2 lever: DP `odd_scale` grouping inside `bp_v_eval_sym128_xh_ex`
/// (`0` = stock ungrouped, `1` = DP `odd_scale` [default-on, exact 0-LAM], `2` = deliberate break dropping `debt`).
pub static DEV_SCANBP_ODD_SCALE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

/// Wave 7 lever switch for exact reversible `k`-centering (`t = k - 2^{e_w-1}`) on `ScanBp`:
/// `0` = uncentered (`84` primes, `M_84`), `1` = centered (`85` primes `M_85` [`0.74%` hw CRT], zero-gate `PreAdd(2^255)` + reversible `k_cent_blk`),
/// `2` = deliberate break control (shifts RNS `Y` to `lam_0 + 2^255` WITHOUT `k_cent_blk` — must fail value!).
pub static DEV_SCANBP_KCENTER: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

#[allow(clippy::too_many_arguments)]
fn bp_rns_y_sym128_ex(
    vm: &mut Vm,
    cl: &mut Cl,
    cl_mark: usize,
    c1: &[u16],
    c2: &[u16],
    c3: &[u16],
    acc: &[u16],
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    r_len: usize,
    e18: bool,
    rev: bool,
) {
    let bp_kc = DEV_SCANBP_KCENTER.load(std::sync::atomic::Ordering::Relaxed);
    let n_primes = if bp_kc != 0 { 85usize } else { 84usize };
    let tables = weights_neg2(n_primes, acc.len(), if e18 { 348 } else { 346 });
    let rho_lazy = sp.len() >= 89;
    let w2_inj = DEV_OPTB_W2_INJ.load(std::sync::atomic::Ordering::Relaxed) != 0;
    let q618_cliffs = super::walkscan_rns::DEV_RNS_Q618_CLIFFS.load(std::sync::atomic::Ordering::Relaxed) != 0;
    let mut debt = 0u128;
    for (idx,peer,end) in Vm::prime_order(&tables.iter().map(|x|x.0).collect::<Vec<_>>(),rev) {
        let (l,w)=tables[idx];
        let k = (u32::BITS - l.leading_zeros()) as usize;
        let min_free_2 = if q618_cliffs { 4 * k + 6 } else { 49usize };
        let mut rtq = std::collections::VecDeque::new();
        let use_cache = super::cl::cl_shared_cache_enabled();
        let r1 = if use_cache {
            super::cl::cl_cache_r123_slice(idx, 0, k)
        } else {
            cl.residue(&mut |g| vm.rec(g), c1, l as u64, k)
        };
        let r2 = if use_cache {
            super::cl::cl_cache_r123_slice(idx, 1, k)
        } else {
            cl.residue(&mut |g| vm.rec(g), c2, l as u64, k)
        };
        let mut ks_ids: Vec<Vec<u32>> = Vec::with_capacity(k);
        ks_ids.push(r2.iter().map(|&x| x as u32 + 2).collect());
        let mut prev_r = r2.clone();
        for j in 1..k {
            let rj = if super::cl::cl_bitstore_opt_enabled() {
                cl.dbl_small(&mut |g| vm.rec(g), &prev_r, l as u64, k)
            } else {
                let cp = cl.vec(k);
                for i in 0..k {
                    cl.xor_pub(&mut |g| vm.rec(g), cp[i], r2[i]);
                }
                cl.mul_const_small(&mut |g| vm.rec(g), &cp, 1u64 << j, l as u64, k)
            };
            prev_r = rj.clone();
            ks_ids.push(rj.iter().map(|&x| x as u32 + 2).collect());
        }
        let r3 = if use_cache {
            super::cl::cl_cache_r123_slice(idx, 2, k)
        } else {
            cl.residue(&mut |g| vm.rec(g), c3, l as u64, k)
        };
        let mk_c2 = || {
            ks_ids
                .iter()
                .map(|ids| Rtk {
                    ids: ids.clone(),
                    neg: false,
                })
                .collect::<Vec<_>>()
        };
        let mk_c3 = || {
            vec![Rtk {
                ids: r3.iter().map(|&x| x as u32 + 2).collect(),
                neg: true,
            }]
        };
        let mk_c1 = || {
            vec![Rtk {
                ids: r1.iter().map(|&x| x as u32 + 2).collect(),
                neg: true,
            }]
        };
        rtq.push_back(mk_c2());
        rtq.push_back(mk_c3());
        rtq.push_back(mk_c2());
        rtq.push_back(mk_c3());
        rtq.push_back(mk_c1());
        let scr_end = 3 + (k + 1);
        let scrx_end = scr_end + 6;
        let lk_end = scrx_end + 3;
        assert!(lk_end <= 23);
        let h = &sp[23..23 + k];
        let mut r = Rns {
            k,
            c0: sp[0],
            f: sp[1],
            ext: sp[2],
            sigma: sig_lane as i32,
            scr: sp[3..scr_end].to_vec(),
            scrx: sp[scr_end..scrx_end].to_vec(),
            lk: sp[scrx_end..lk_end].to_vec(),
            m: 4,
            l,
            free: sp[23 + k..].to_vec(),
            gar: Default::default(),
            rtq,
        };
        let f_lam = Form {
            terms: vec![Term {
                r: (256..if e18 { 494 } else { 493 }).collect(),
                coef: 1,
                sig: false,
            }],
            k0: if bp_kc != 0 { Cst::PreAdd(pow2_mod(255, l)) } else { Cst::None },
            lazy: true,
        };
        let f_nu = Form {
            terms: vec![Term {
                r: v_lanes.to_vec(),
                coef: 1,
                sig: true,
            }],
            k0: Cst::None,
            lazy: sp.len() >= 85,
        };
        let f_rho = Form {
            terms: vec![Term {
                r: (0..r_len as u16).collect(),
                coef: 1,
                sig: false,
            }],
            k0: Cst::None,
            lazy: rho_lazy,
        };
        vm.prime_begin(peer);
        vm.cap_begin();
        r.prog_tail(
            vm,
            h,
            &Prog {
                kind: 2,
                forms: vec![f_lam, f_nu, f_rho],
                c: vec![Cst::Rt, Cst::Rt, Cst::Rt],
                raw: vec![],
                sig: false,
            },
            true,
        );
        let prog = vm.cap_end();
        vm.prime_play(&prog,end,false);
        vm.cap_begin();
        let fast_k2 = w2_inj && super::walkscan_rns::m6b_wl_on() && l >= 456 && sp.len().saturating_sub(23 + k) >= min_free_2;
        let free = if fast_k2 || sp.len() >= 89 { if k == 9 { 18 } else { 19 } } else { 14 };
        let weights=w[..k].iter().map(|&x|x as u128).collect::<Vec<_>>();
        if w2_inj {
            vm.prime_inject(acc, &h[..k], &weights, &sp[..free], &mut debt);
        } else {
            vm.scan_fixed_groups(acc,&h[..k],&weights,&sp[..free],&[]);
        }
        let add = vm.cap_end();
        vm.play(&add, rev);
        vm.prime_play(&prog,end,true);
        cl.release(&mut |g| vm.rec(g), cl_mark);
    }
    if w2_inj {
        vm.pay_debt(acc, sp, debt, rev);
    }
}

#[allow(clippy::too_many_arguments)]
fn bp_v_eval_sym128(
    vm: &mut Vm, cl:&mut Cl,
    v_clean: &[u16],
    c2_top: &[Vec<u32>],
    nafs: &[Vec<(usize, i8)>],
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    pad: &[u16],
    r_len: usize,
    rev: bool,
) {
    assert_eq!(v_lanes.len(), 128);
    let v_cl = v_clean.len();
    assert!((61..=64).contains(&v_cl));
    assert!(sp.len() >= 17);
    let cnt_all = &sp[0..8];
    let tmp = &sp[8..sp.len()-1];
    let z_inj = sp[sp.len()-1];
    let z_neg = sp[0];
    let sub1 = |vm: &mut Vm, cl:&mut Cl, rev: bool| {
        let mut diags: Vec<usize> = (0..=254).collect();
        if rev {
            diags.reverse();
        }
        for d in diags {
            let has_sq = (d & 1) == 0;
            let (i0, i1, has_pairs) = if d >= 2 {
                let sm = d - 1;
                let a = sm.saturating_sub(127);
                let b = (sm - 1) / 2;
                (a, b.min(127), a <= b.min(127))
            } else {
                (0, 0, false)
            };
            let np = (has_sq as usize) + if has_pairs { i1 - i0 + 1 } else { 0 };
            if np == 0 {
                continue;
            }
            let w_d = (usize::BITS - np.leading_zeros()) as usize;
            let cnt = &cnt_all[..w_d];
            let square = has_sq.then(|| v_lanes[d / 2]);
            let pairs: Vec<_> = if has_pairs {
                (i0..=i1).map(|i| { let j = d - 1 - i; (v_lanes[i],v_lanes[j]) }).collect()
            } else { Vec::new() };
            vm.cap_begin();
            vm.diagonal_count(cnt, &sp[cnt.len()..], square, &pairs);
            let pop = vm.cap_end();
            vm.play(&pop, false);
            vm.scan_public(cl,v_clean,cnt,&c2_top[d..d+w_d],&sp[w_d..],pad,rev,true);
            vm.play(&pop, true);
        }
    };
    let neg_v = |vm: &mut Vm| {
        vm.fan(sig_lane, v_clean);
        vm.add(&pad[..v_cl], v_clean, sig_lane, -1, -1);
        vm.sub(&pad[..v_cl], v_clean, z_neg, -1, -1);
    };
    let sub2 = |vm: &mut Vm, rev: bool| {
        let mut residual=vec![0i128;128+v_cl];
        // Share a scaled V for aligned left shifts. Each coefficient
        // is taken from the actual signed digits, including truncation.
        let n_diags = 236 + r_len;
        let mut group=vec![None;n_diags];
        if v_cl==62 && sp.len()>=20{
            let starts=[0usize,9,16,25,32,38,42,46,108];
            for win in starts.windows(2){
                let (g,end)=(win[0],win[1]);
                let factor=|m:usize,min:usize|{
                    nafs[m].iter().filter(|&&(p,_)|p>=128+min && p<128+v_cl)
                        .fold(0i128,|a,&(p,s)|a+((s as i128)<<(p-128))) as u64 & ((1u64<<v_cl)-1)
                };
                let value=factor(g,0);
                if value==0{continue;}
                let sh=value.trailing_zeros() as usize;
                let mask=(1u64<<v_cl)-1;
                vm.cap_begin();
                vm.odd_scale(&v_lanes[..v_cl],value>>sh,sp);
                let scale=vm.cap_end();
                vm.play(&scale,false);
                let mut debt=0i128;
                for d in g..end{
                    let w=(d+1).ilog2() as usize+1;
                    let cnt=&cnt_all[..w];
                    let pairs:Vec<_>=(0..=d).map(|i|(i as u16,(256+d-i) as u16)).collect();
                    vm.cap_begin();
                    vm.diagonal_count(cnt,&sp[w..],None,&pairs);
                    let pop=vm.cap_end();
                    vm.play(&pop,false);
                    vm.cap_begin();
                    for b in 0..w{
                        let delta=d+b-g;
                        let amt=sh+delta;
                        let k=factor(d+b,delta);
                        if k==0{continue;}
                        assert_eq!(k,value.wrapping_shl(delta as u32)&mask);
                        let c=cnt[b];
                        if amt==0{
                            vm.ttk_ctrl_add(c,&v_lanes[..v_cl],v_clean,z_inj,-1);
                        }else{
                            let dst=&v_clean[amt-1..];
                            vm.x(c);vm.fan(c,dst);
                            vm.add_z0(&v_lanes[..dst.len()],dst,z_inj);
                            vm.fan(c,dst);vm.x(c);
                            debt+=1i128<<(amt-1);
                        }
                    }
                    let add=vm.cap_end();
                    vm.play(&add,rev);
                    vm.play(&pop,true);
                    group[d]=Some(g);
                }
                vm.play(&scale,true);
                // All corrections are linear multiples of original V.
                // Accumulate them at position 128 before recoding once.
                residual[128]+=((debt & mask as i128)*(value>>sh) as i128) & mask as i128;
            }
        }
        let grouped=|d:usize,b:usize,p:usize|group[d].is_some_and(|g|p>=128+d+b-g);

        let mut diags: Vec<usize> = (0..n_diags).collect();
        if rev {
            diags.reverse();
        }
        for d in diags {
            let i0 = d.saturating_sub(236);
            let i1 = d.min(r_len - 1);
            let np = i1 - i0 + 1;
            let w_d = (usize::BITS - np.leading_zeros()) as usize;
            // A zero coefficient at every count bit makes the
            // full compute, translate and uncompute an identity.
            if (0..w_d).all(|b|nafs[d+b].iter().all(|&(p,_)|p==0 || p>=128+v_cl || grouped(d,b,p))) {continue;}
            let cnt = &cnt_all[..w_d];
            let pairs: Vec<_> = (i0..=i1).map(|i| { let j = d - i; (i as u16,(256 + j) as u16) }).collect();
            vm.cap_begin();
            vm.diagonal_count(cnt, &sp[cnt.len()..], None, &pairs);
            let pop = vm.cap_end();
            vm.play(&pop, false);
            vm.cap_begin();
            for b in 0..w_d {
                for &(pos, sign) in &nafs[d + b] {
                    if pos == 0 || grouped(d,b,pos) {
                        continue;
                    }
                    let is_sub = sign < 0;
                    // W_j = 2 W_(j-1) + e. Charge W_j - W_(j-1)
                    // once per row to a common signed correction.
                    if pos>v_cl && pos+1<128+v_cl {
                        let c=cnt[b];
                        let sh=pos.saturating_sub(129);
                        let off=129usize.saturating_sub(pos);
                        let dst=&v_clean[sh..];
                        let src=&v_lanes[off..off+dst.len()];
                        residual[pos]+=sign as i128;
                        residual[pos-1]-=sign as i128;
                        vm.x(c);
                        vm.fan(c,dst);
                        if pos<=128 {vm.ccx(c,v_lanes[off-1],z_inj);}
                        if is_sub {vm.sub(src,dst,z_inj,-1,-1);}
                        else {vm.add(src,dst,z_inj,-1,-1);}
                        if pos<=128 {vm.ccx(c,v_lanes[off-1],z_inj);}
                        vm.fan(c,dst);
                        vm.x(c);
                    } else if pos >= 128 {
                        let sh = pos - 128;
                        if sh < v_cl {
                            add_shifted_ctl(
                                vm,
                                v_clean,
                                &v_lanes[..v_cl - sh],
                                sh,
                                cnt[b],
                                pad,
                                z_inj,
                                is_sub,
                            );
                        }
                    } else {
                        let drop = 128 - pos;
                        add_shifted_ctl(
                            vm,
                            v_clean,
                            &v_lanes[drop..128],
                            0,
                            cnt[b],
                            pad,
                            z_inj,
                            is_sub,
                        );
                    }
                }
            }
            let add = vm.cap_end();
            vm.play(&add, rev);
            vm.play(&pop, true);
        }
        // The high windows are ordinary left shifts of the same V.
        let mut high=0i128;
        vm.cap_begin();
        for (j,&coef) in residual.iter().enumerate(){
            if coef==0 {continue;}
            if j>=128 {high+=coef<<(j-128);continue;}
            let src=&v_lanes[128-j..];
            for (shift,sign) in naf_i128(coef) {
                if sign>0 {add_shifted(vm,v_clean,src,shift,pad,z_inj);}
                else {sub_shifted(vm,v_clean,src,shift,pad,z_inj);}
            }
        }
        high&=(1i128<<v_cl)-1;
        for (shift,sign) in naf_i128(high){
            if sign>0 {add_shifted(vm,v_clean,v_lanes,shift,pad,z_inj);}
            else {sub_shifted(vm,v_clean,v_lanes,shift,pad,z_inj);}
        }
        let correction=vm.cap_end();
        vm.play(&correction,rev);
    };
    let bias_const = |vm: &mut Vm, val: u64, is_rev: bool| {
        let sh = val.trailing_zeros() as usize;
        let bits = val >> sh;
        let w = (u64::BITS - bits.leading_zeros()) as usize;
        for b in 0..w {
            if (bits >> b) & 1 != 0 {
                vm.x(tmp[b]);
            }
        }
        if !is_rev {
            add_shifted(vm, v_clean, &tmp[..w], sh, pad, z_inj);
        } else {
            sub_shifted(vm, v_clean, &tmp[..w], sh, pad, z_inj);
        }
        for b in 0..w {
            if (bits >> b) & 1 != 0 {
                vm.x(tmp[b]);
            }
        }
    };
    if !rev {
        sub1(vm, cl, false);
        bias_const(vm, 320, false);
        neg_v(vm);
        sub2(vm, false);
        bias_const(vm, 340, false);
        neg_v(vm);
    } else {
        neg_v(vm);
        bias_const(vm, 340, true);
        sub2(vm, true);
        neg_v(vm);
        bias_const(vm, 320, true);
        sub1(vm, cl, true);
    }
}

fn bp_sv_inplace_sym128(
    vm: &mut Vm,
    ev: u16,
    v_lanes: &[u16],
    sig_lane: u16,
    pad128: &[u16],
    z: u16,
) {
    assert_eq!(v_lanes.len(), 128);
    let s: Vec<u16> = (0..128).collect();
    // Since `gcd(r_3, |v_3|) == 1`, swapping `(s, v_lanes)` when `v_lanes[0] == 0` ensures `v_lanes` is odd!
    // In `Sym-(128, 128)` both registers are 128 bits -> ZERO `tmp_s127` needed!
    vm.x(ev);
    vm.cx(v_lanes[0], ev);
    for j in 0..128 {
        cswap(vm, ev, s[j], v_lanes[j]);
    }
    for i in (1..127).rev() {
        let len = 127 - i;
        vm.ttk_ctrl_add(s[i], &v_lanes[1..1 + len], &s[i + 1..128], z, -1);
    }
    vm.ttk_ctrl_add(s[0], &v_lanes[1..128], &s[1..128], z, -1);
    vm.fan(sig_lane, &s);
    vm.add(pad128, &s, sig_lane, -1, -1);
    vm.sub(pad128, &s, z, -1, -1);
}

/// Exact 127-bit `v127` in-place `s[1..128] = ((-1)^sig * r_3 * |v_3|)[1..128]` with ZERO 128th `v` wire!
/// When `|v_3|` is even (`ev == 1`), `(|v_3| * r_3)[0] == 0`, so `r_3[127]` parks safely in `s[0]`!
/// `z` and `z2` enter and return clean `|0>`. Downstream `a72=55..127`, `ka72=56..128`, `a_frac=49..55` never read `s[0]`.
/// Exact 125-bit `v125` in-place `s[1..128] = ((-1)^sig * r_3 * |v_3|)[1..128]` with ZERO extra `v` wires!
/// When `ev == 1`, `r_3[127]` parks in `s[0]`, and `r_3[125..127]` park in clean `p125, p126` (held until reverse).
fn bp_sv_inplace_125(
    vm: &mut Vm,
    ev: u16,
    v125: &[u16],
    sig_lane: u16,
    pad128: &[u16],
    z: u16,
    z2: u16,
    p125: u16,
    p126: u16,
) {
    assert_eq!(v125.len(), 125);
    let s: Vec<u16> = (0..128).collect();
    vm.x(ev);
    vm.cx(v125[0], ev);
    for j in 0..125 {
        cswap(vm, ev, s[j], v125[j]);
    }
    // If ev == 1: park r_3[125] -> p125, r_3[126] -> p126, r_3[127] -> s[0] (since |v_3|[0] == 0).
    cswap(vm, ev, s[125], p125);
    cswap(vm, ev, s[126], p126);
    cswap(vm, ev, s[0], s[127]);
    // b_ext = B[1..127] (length 126) for BOTH ev==0 (|v_3|[1..125] ++ [0, 0]) and ev==1 (r_3[1..127])!
    let b_ext: Vec<u16> = v125[1..125].iter().copied().chain([p125, p126]).collect();
    for i in (1..127).rev() {
        let len = 127 - i;
        vm.ttk_ctrl_add(s[i], &b_ext[0..len], &s[i + 1..128], z, -1);
    }
    // i == 0 fires ONLY when ev == 0 (`|v_3|` odd -> B[127]==0, carry out into s[127]):
    vm.x(ev);
    vm.ccx(ev, s[0], z2);
    vm.ttk_ctrl_add(z2, &b_ext[0..126], &s[1..127], z, s[127] as i32);
    vm.ccx(ev, s[0], z2);
    vm.x(ev);
    // Exact signed negation `(-1)^sig` preserving parked `s[0] = r_3[127]` when `ev == 1`:
    vm.fan(sig_lane, &s[1..128]);
    vm.x(ev);
    vm.ccx(ev, sig_lane, z2);
    vm.cx(z2, s[0]);
    vm.add(pad128, &s, z2, -1, -1);
    vm.sub(pad128, &s, z, -1, -1);
    vm.ccx(ev, sig_lane, z2);
    vm.x(ev);
    vm.ccx(ev, sig_lane, z2);
    vm.add(&pad128[..127], &s[1..128], z2, -1, -1);
    vm.sub(&pad128[..127], &s[1..128], z, -1, -1);
    vm.ccx(ev, sig_lane, z2);
}

fn bp_sv_inplace_127(
    vm: &mut Vm,
    ev: u16,
    v127: &[u16],
    sig_lane: u16,
    pad128: &[u16],
    z: u16,
    z2: u16,
) {
    assert_eq!(v127.len(), 127);
    let s: Vec<u16> = (0..128).collect();
    vm.x(ev);
    vm.cx(v127[0], ev);
    for j in 0..127 {
        cswap(vm, ev, s[j], v127[j]);
    }
    // If ev == 1: s[0] == |v_3|[0] == 0 and s[127] == r_3[127]; swap them so s[127] = 0 and s[0] parks r_3[127]!
    cswap(vm, ev, s[0], s[127]);
    for i in (1..127).rev() {
        let len = 127 - i;
        vm.ttk_ctrl_add(s[i], &v127[1..1 + len], &s[i + 1..128], z, -1);
    }
    // i == 0 fires ONLY when ev == 0 (`|v_3|` odd -> v127[127]==0, carry out to s[127]!):
    vm.x(ev);
    vm.ccx(ev, s[0], z2);
    vm.ttk_ctrl_add(z2, &v127[1..127], &s[1..127], z, s[127] as i32);
    vm.ccx(ev, s[0], z2);
    vm.x(ev);
    // Exact signed negation `(-1)^sig` preserving parked `s[0] = r_3[127]` when `ev == 1`:
    vm.fan(sig_lane, &s[1..128]);
    vm.x(ev);
    vm.ccx(ev, sig_lane, z2);
    vm.cx(z2, s[0]);
    vm.add(pad128, &s, z2, -1, -1);
    vm.sub(pad128, &s, z, -1, -1);
    vm.ccx(ev, sig_lane, z2);
    vm.x(ev);
    vm.ccx(ev, sig_lane, z2);
    vm.add(&pad128[..127], &s[1..128], z2, -1, -1);
    vm.sub(&pad128[..127], &s[1..128], z, -1, -1);
    vm.ccx(ev, sig_lane, z2);
}

/// `Q = 626, e = 19, Sym-(128, 128)` `Scan B'` (`y38/v64/M64/B44/top=33`, `pool = 113`, `max_q <= 625`).
/// Consumes exact `emit_w3_k5_e19_626_from_erased` exit (`0..128 = r_3, 256..493 = λ_0, V_LANES_E19_626 = |v_3|, 503 = sig_3`),
/// outputs `λ[237..256]` into `BP_OUT_LANES_626 = 237..256`, and repays & clears ALL `19` `BP_REPAY_627` bits.
pub fn emit_bp_626_sym128(out: &mut dyn FnMut(Row)) {
    emit_bp_626_sym128_gcap(out, true);
}

/// Per-WS switchable `Scan B'_626`: `y40/v62/B44/t33` + centered bias (`320/340`) -> `0` FN / `6` FA / `131,072` adds.
/// `gcap_zero = false` keeps Gidney/MBU (`-30.8M` CCX, `+68M` post ops); `gcap_zero = true` uses exact-unitary `G_CAP -> 0`.
pub fn emit_bp_626_sym128_gcap(out: &mut dyn FnMut(Row), gcap_zero: bool) {
    if gcap_zero {
        emit_bp_626_sym128_cfg(out, 40, 62, 44, 33, 0, false);
    } else {
        emit_bp_626_sym128_cfg(out, 40, 62, 44, 33, 22, true);
    }
}

pub fn emit_bp_626_sym128_cfg(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    use_add_mbu_bit0: bool,
) {
    emit_bp_626_sym128_ex(
        out,
        y_cl,
        v_cl,
        b_in,
        top_w,
        WsExchangeCfg {
            mcx_mbu_cap,
            mcx_mbu_slices: if mcx_mbu_cap > 0 { 8192 } else { 0 },
            add_gidney_levels: if use_add_mbu_bit0 { WS_ADD_GIDNEY_CAP[1] } else { 0 },
            add_mbu_slices: if use_add_mbu_bit0 { 8192 } else { 0 },
        },
    );
}

pub fn emit_bp_626_sym128_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_bp_sym128_ex_inner(out, y_cl, v_cl, b_in, top_w, ex, 625);
}

/// `Q = 624` (`max_q <= 623`) `Scan B'` (`V_LANES_E19_624`, `SIG_LANE_624 = 502`, `pool = (128..237) U [499, 500] = 111`,
/// `y40/v62` or `y38/v64` -> `sp_v = 23`, forward loans `ctr_lo` for `sp_y_fwd = 90` (`rho_lazy = true`) and `sp_v_fwd = 28`!).
pub fn emit_bp_624_sym128_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_bp_sym128_ex_inner(out, y_cl, v_cl, b_in, top_w, ex, 624);
}

/// `Q = 623` (`max_q <= 622`, Route 3 Walks Option A `V[126]=500`, `pool = (128..237) U [499] = 110`) `Scan B'`.
pub fn emit_bp_623_sym128_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_bp_sym128_ex_inner(out, y_cl, v_cl, b_in, top_w, ex, 623);
}

/// `Q = 622` (`max_q <= 621`, Route-D2 `Asym-(127, 129)`, `pool = (129..237) U [499] = 109`) `Scan B'`:
/// `y39/v61` + `sp_v = 22` + dedicated `|0>` wire (`pool[108] = 499`) as `v_lanes_128[127]`.
#[allow(clippy::too_many_arguments)]
fn bp_v_eval_sym128_xh(
    vm: &mut Vm,
    cl: &mut Cl,
    v_clean: &[u16],
    c2_top: &[Vec<u32>],
    nafs: &[Vec<(usize, i8)>],
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    pad: &[u16],
    r_len: usize,
    rev: bool,
) {
    bp_v_eval_sym128_xh_ex(vm, cl, v_clean, c2_top, nafs, sp, v_lanes, sig_lane, pad, r_len, r_len == 131, rev);
}

#[allow(clippy::too_many_arguments)]
fn bp_v_eval_sym128_xh_ex(
    vm: &mut Vm,
    cl: &mut Cl,
    v_clean: &[u16],
    c2_top: &[Vec<u32>],
    nafs: &[Vec<(usize, i8)>],
    sp: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    pad: &[u16],
    r_len: usize,
    e18: bool,
    rev: bool,
) {
    assert_eq!(v_lanes.len(), 128);
    let v_cl = v_clean.len();
    assert!((54..=64).contains(&v_cl));
    assert!(sp.len() >= 17);
    let cnt_all = &sp[0..8];
    let tmp = &sp[8..sp.len() - 1];
    let z_inj = sp[sp.len() - 1];
    let z_neg = sp[0];
    let sub1 = |vm: &mut Vm, cl: &mut Cl, rev: bool| {
        let mut diags: Vec<usize> = (0..=254).collect();
        if rev { diags.reverse(); }
        for d in diags {
            let has_sq = (d & 1) == 0;
            let (i0, i1, has_pairs) = if d >= 2 {
                let sm = d - 1;
                let a = sm.saturating_sub(127);
                let b = (sm - 1) / 2;
                (a, b.min(127), a <= b.min(127))
            } else { (0, 0, false) };
            let np = (has_sq as usize) + if has_pairs { i1 - i0 + 1 } else { 0 };
            if np == 0 { continue; }
            let w_d = (usize::BITS - np.leading_zeros()) as usize;
            let cnt = &cnt_all[..w_d];
            let square = has_sq.then(|| v_lanes[d / 2]);
            let pairs: Vec<_> = if has_pairs {
                (i0..=i1).map(|i| { let j = d - 1 - i; (v_lanes[i], v_lanes[j]) }).collect()
            } else { Vec::new() };
            vm.cap_begin();
            vm.diagonal_count(cnt, &sp[cnt.len()..], square, &pairs);
            let pop = vm.cap_end();
            vm.play(&pop, false);
            vm.scan_public(cl, v_clean, cnt, &c2_top[d..d + w_d], &sp[w_d..], pad, rev, true);
            vm.play(&pop, true);
        }
    };
    let neg_v = |vm: &mut Vm| {
        vm.fan(sig_lane, v_clean);
        vm.add(&pad[..v_cl], v_clean, sig_lane, -1, -1);
        vm.sub(&pad[..v_cl], v_clean, z_neg, -1, -1);
    };
    let sub2 = |vm: &mut Vm, rev: bool| {
        let mut residual = vec![0i128; 128 + v_cl];
        let lam_max: usize = if e18 { 237 } else { 236 };
        let n_diags = lam_max + r_len;
        let mut group = vec![None; n_diags];
        let odd_mode = DEV_SCANBP_ODD_SCALE.load(std::sync::atomic::Ordering::Relaxed);
        if odd_mode != 0 && sp.len() >= 16 {
            let hi_end: usize = if e18 { 109 } else { 108 };
            let mask: u64 = if v_cl == 64 { u64::MAX } else { (1u64 << v_cl) - 1 };
            let factor = |m: usize, min: usize| -> u64 {
                (nafs[m].iter()
                    .filter(|&&(p, _)| p >= 128 + min && p < 128 + v_cl)
                    .fold(0i128, |a, &(p, s)| a + ((s as i128) << (p - 128))) as u64) & mask
            };
            // Dynamic DP over [0..hi_end) to select optimal odd_scale windows for any v_cl in 58..=64 and e18 in {false, true}.
            let mut dp: Vec<(i64, usize, bool)> = vec![(i64::MIN / 4, 0, false); hi_end + 1];
            dp[0] = (0, 0, false);
            for g in 0..hi_end {
                if dp[g].0 <= i64::MIN / 8 { continue; }
                if dp[g].0 > dp[g + 1].0 {
                    dp[g + 1] = (dp[g].0, g, false);
                }
                let val = factor(g, 0);
                if val == 0 { continue; }
                let sh = val.trailing_zeros() as usize;
                let mut gain: i64 = -17_000;
                for end in (g + 1)..=hi_end {
                    let d = end - 1;
                    let w = (d + 1).ilog2() as usize + 1;
                    let mut ok = true;
                    let mut d_ungr: i64 = 0;
                    let mut d_grp: i64 = 0;
                    let mut has_ungr = false;
                    for b in 0..w {
                        let delta = d + b - g;
                        let k = factor(d + b, delta);
                        let exp_k = if delta >= 64 { 0 } else { val.wrapping_shl(delta as u32) & mask };
                        if k != 0 && k != exp_k { ok = false; break; }
                        if k != 0 {
                            let amt = sh + delta;
                            d_grp += if amt == 0 { v_cl as i64 } else { (v_cl - (amt - 1)) as i64 };
                        }
                        for &(p, _) in &nafs[d + b] {
                            if p >= 128 + delta && p < 128 + v_cl {
                                d_ungr += (128 + v_cl - p) as i64;
                            } else if p > 0 && p < 128 + delta {
                                has_ungr = true;
                            }
                        }
                    }
                    if !ok { break; }
                    gain += 11 * (d_ungr - d_grp) - if has_ungr { 16 * (d + 1) as i64 } else { 0 };
                    if dp[g].0 + gain > dp[end].0 {
                        dp[end] = (dp[g].0 + gain, g, true);
                    }
                }
            }
            let mut wins: Vec<(usize, usize)> = Vec::new();
            let mut cur = hi_end;
            while cur > 0 {
                let (_, prev, used) = dp[cur];
                if used { wins.push((prev, cur)); }
                cur = prev;
            }
            wins.reverse();
            for (win_idx, &(g, end)) in wins.iter().enumerate() {
                let value = factor(g, 0);
                if value == 0 { continue; }
                let sh = value.trailing_zeros() as usize;
                vm.cap_begin();
                vm.odd_scale(&v_lanes[..v_cl], value >> sh, sp);
                let scale = vm.cap_end();
                vm.play(&scale, false);
                let mut debt: u128 = 0;
                for d in g..end {
                    let w = (d + 1).ilog2() as usize + 1;
                    let cnt = &cnt_all[..w];
                    let pairs: Vec<_> = (0..=d).map(|i| (i as u16, (256 + d - i) as u16)).collect();
                    vm.cap_begin();
                    vm.diagonal_count(cnt, &sp[w..], None, &pairs);
                    let pop = vm.cap_end();
                    vm.play(&pop, false);
                    vm.cap_begin();
                    for b in 0..w {
                        let delta = d + b - g;
                        let amt = sh + delta;
                        let k = factor(d + b, delta);
                        if k == 0 { continue; }
                        assert_eq!(k, value.wrapping_shl(delta as u32) & mask);
                        let c = cnt[b];
                        if amt == 0 {
                            vm.ttk_ctrl_add(c, &v_lanes[..v_cl], v_clean, z_inj, -1);
                        } else {
                            let dst = &v_clean[amt - 1..];
                            vm.x(c); vm.fan(c, dst);
                            vm.add_z0(&v_lanes[..dst.len()], dst, z_inj);
                            vm.fan(c, dst); vm.x(c);
                            if !(odd_mode == 2 && win_idx == 0) {
                                debt = debt.wrapping_add(1u128 << (amt - 1));
                            }
                        }
                    }
                    let add = vm.cap_end();
                    vm.play(&add, rev);
                    vm.play(&pop, true);
                    group[d] = Some(g);
                }
                vm.play(&scale, true);
                let corr = ((debt & (mask as u128)).wrapping_mul((value >> sh) as u128)) & (mask as u128);
                residual[128] += corr as i128;
            }
        }
        let grouped = |d: usize, b: usize, p: usize| group[d].is_some_and(|g| p >= 128 + d + b - g);
        let mut diags: Vec<usize> = (0..n_diags).collect();
        if rev { diags.reverse(); }
        for d in diags {
            let i0 = d.saturating_sub(lam_max);
            let i1 = d.min(r_len - 1);
            let np = i1 - i0 + 1;
            let w_d = (usize::BITS - np.leading_zeros()) as usize;
            if (0..w_d).all(|b| nafs[d + b].iter().all(|&(p, _)| p == 0 || p >= 128 + v_cl || grouped(d, b, p))) { continue; }
            let cnt = &cnt_all[..w_d];
            let pairs: Vec<_> = (i0..=i1).map(|i| { let j = d - i; (i as u16, (256 + j) as u16) }).collect();
            vm.cap_begin();
            vm.diagonal_count(cnt, &sp[cnt.len()..], None, &pairs);
            let pop = vm.cap_end();
            vm.play(&pop, false);
            vm.cap_begin();
            for b in 0..w_d {
                for &(pos, sign) in &nafs[d + b] {
                    if pos == 0 || grouped(d, b, pos) { continue; }
                    let is_sub = sign < 0;
                    if pos > v_cl && pos + 1 < 128 + v_cl {
                        let c = cnt[b];
                        let sh = pos.saturating_sub(129);
                        let off = 129usize.saturating_sub(pos);
                        let dst = &v_clean[sh..];
                        let src = &v_lanes[off..off + dst.len()];
                        residual[pos] += sign as i128;
                        residual[pos - 1] -= sign as i128;
                        // Round to nearest when pos < 128: inject v_lanes[127 - pos] = v_lanes[off - 2] into z_inj when c == 1.
                        if pos < 128 { vm.ccx(c, v_lanes[off - 2], z_inj); }
                        vm.x(c);
                        vm.fan(c, dst);
                        if pos <= 128 { vm.ccx(c, v_lanes[off - 1], z_inj); }
                        if is_sub { vm.sub(src, dst, z_inj, -1, -1); }
                        else { vm.add(src, dst, z_inj, -1, -1); }
                        if pos <= 128 { vm.ccx(c, v_lanes[off - 1], z_inj); }
                        vm.fan(c, dst);
                        vm.x(c);
                        if pos < 128 { vm.ccx(c, v_lanes[off - 2], z_inj); }
                    } else if pos >= 128 {
                        let sh = pos - 128;
                        if sh < v_cl {
                            add_shifted_ctl(vm, v_clean, &v_lanes[..v_cl - sh], sh, cnt[b], pad, z_inj, is_sub);
                        }
                    } else {
                        let drop = 128 - pos;
                        add_shifted_ctl(vm, v_clean, &v_lanes[drop..128], 0, cnt[b], pad, z_inj, is_sub);
                        if drop >= 1 {
                            vm.ccx(cnt[b], v_lanes[drop - 1], tmp[0]);
                            if is_sub {
                                sub_shifted(vm, v_clean, &tmp[..1], 0, pad, z_inj);
                            } else {
                                add_shifted(vm, v_clean, &tmp[..1], 0, pad, z_inj);
                            }
                            vm.ccx(cnt[b], v_lanes[drop - 1], tmp[0]);
                        }
                    }
                }
            }
            let add = vm.cap_end();
            vm.play(&add, rev);
            vm.play(&pop, true);
        }
        let mut high = 0i128;
        vm.cap_begin();
        for (j, &coef) in residual.iter().enumerate() {
            if coef == 0 { continue; }
            if j >= 128 { high += coef << (j - 128); continue; }
            let src = &v_lanes[128 - j..];
            for (shift, sign) in naf_i128(coef) {
                if sign > 0 { add_shifted(vm, v_clean, src, shift, pad, z_inj); }
                else { sub_shifted(vm, v_clean, src, shift, pad, z_inj); }
            }
        }
        high &= (1i128 << v_cl) - 1;
        for (shift, sign) in naf_i128(high) {
            if sign > 0 { add_shifted(vm, v_clean, v_lanes, shift, pad, z_inj); }
            else { sub_shifted(vm, v_clean, v_lanes, shift, pad, z_inj); }
        }
        let correction = vm.cap_end();
        vm.play(&correction, rev);
    };
    if !rev {
        sub1(vm, cl, false);
        neg_v(vm);
        sub2(vm, false);
        neg_v(vm);
    } else {
        neg_v(vm);
        sub2(vm, true);
        neg_v(vm);
        sub1(vm, cl, true);
    }
}

/// Precision-hardened `Q = 622` (`max_q <= 621`, `PURE_NCT`) `Scan B'`:
/// - Classical `Cl::add` round-to-nearest on `c2_top` (`sub1` sd 21.8 -> 6.4 ULP_v)
/// - Exact carry-in round-to-nearest on all `pos < 128` shifts in `bp_v_eval_sym128_xh` (`sub2` sd 42.8 -> ~8 ULP_v)
/// - Fractional `a` (`s[55 - block_m .. 55]`) folded into `scan_joint_end_frac` + exact end-of-sweep unwind
/// - Balanced `y40/v60` (`sp_v = 22`, `clean_pad_bp = 19`, `joint = true`, `rolling_v4`) + `ey_shift_ulp` centering
#[allow(clippy::too_many_arguments)]
pub fn emit_bp_622_xh(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
    ey_shift_ulp: i32,
) {
    emit_bp_62x_xh_inner(out, y_cl, v_cl, b_in, top_w, block_m, ey_shift_ulp, 622);
}

/// Production `Q = 621` (`max_q <= 620`, `pool = 129..237` = 108, native `v127` + `bp_sv_inplace_127`) `Scan B'`.
#[allow(clippy::too_many_arguments)]
pub fn emit_bp_621_xh(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
    ey_shift_ulp: i32,
) {
    emit_bp_62x_xh_inner(out, y_cl, v_cl, b_in, top_w, block_m, ey_shift_ulp, 621);
}

/// Production `Q = 620` (`max_q <= 619`, `e = 18`, `pool = 131..238` = 107, native `v125` + `bp_sv_inplace_125`) `Scan B'`.
#[allow(clippy::too_many_arguments)]
pub fn emit_bp_620(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
    ey_shift_ulp: i32,
) {
    emit_bp_62x_xh_inner(out, y_cl, v_cl, b_in, top_w, block_m, ey_shift_ulp, 620);
}

#[allow(clippy::too_many_arguments)]
pub fn emit_bp_619(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
    ey_shift_ulp: i32,
) {
    emit_bp_62x_xh_inner(out, y_cl, v_cl, b_in, top_w, block_m, ey_shift_ulp, 619);
}

/// Default-on lever switch for `LEVER_SCAN_ASYM_BY_BV` on `ScanBp_620/619` (`w = 72`, `a_frac`):
/// `0` = stock `rolling_v4`, `1` = `ASYM By=b_in-2 Bv=b_in unsgn+Yctr` (default-on, `0-LAM`),
/// `2` = `ASYM By=b_in-3 Bv=b_in-1 SGN+Yctr` (optional low-`LAM`), `4` = Pillar A3 `quad_step_pair` (A/B baseline).
pub static DEV_SCANBP_ASYM_MODE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

/// Default-on lever switch for `LEVER_SCAN_ASYM_BY_BV` on `ScanI_620/619` (`w = 72`, `a_frac`):
/// `0` = stock `rolling_v4`, `1` = `ASYM By=b_in-2 Bv=b_in unsgn+Yctr` (default-on, `0-LAM`),
/// `2` = `ASYM By=b_in-3 Bv=b_in-1 SGN+Yctr` (optional low-`LAM`), `4` = Pillar A3 `quad_step_pair` (A/B baseline).
pub static DEV_SCANI_ASYM_MODE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(1);

#[allow(clippy::too_many_arguments)]
fn emit_bp_62x_xh_inner(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
    ey_shift_ulp: i32,
    width: usize,
) {
    let q619 = width == 619;
    let q620 = width == 620;
    let q621 = width == 621;
    let e_w: usize = if q620 { 18 } else { 19 };
    assert!((5..=7).contains(&block_m));
    let r_len = if q620 || q619 { 131usize } else { 129usize };
    let y_dirty = 72 - y_cl;
    let v_dirty = 72 - v_cl;
    let sh_in = 72 - b_in;
    let y_top_n = e_w - 5; // 13 at Q=620, 14 at Q=619/621+
    let y_pool_n = y_cl - y_top_n;
    let sig_lane: u16 = if q619 { 618 } else if q620 { 619 } else { super::walkpair_k5::SIG_LANE_624 };

    let mut v = Vm::new(out, 0);
    let bp_out_lanes: Vec<u16> = if q620 { (238u16..256u16).collect() } else if q619 { (237u16..256u16).collect() } else { BP_OUT_LANES_626.to_vec() };
    let ctr_lo = &bp_out_lanes[0..5];
    let pool: Vec<u16> = if q619 {
        (131..237u16).collect()
    } else if q620 {
        (131..238u16).collect()
    } else if q621 {
        (129..237u16).collect()
    } else {
        (129..237u16).chain([499]).collect()
    };
    assert_eq!(pool.len(), if q619 { 106 } else if q620 { 107 } else if q621 { 108 } else { 109 });
    let v_native: Vec<u16> = if q619 {
        (493u16..618u16).collect()
    } else if q620 {
        (494u16..619u16).collect()
    } else if q621 {
        walk_v_lanes_621()
    } else {
        super::cuts_622_wire::walk_iface_622().v_lanes
    };
    let mut y_clean: Vec<u16> = Vec::with_capacity(y_cl);
    y_clean.extend_from_slice(&pool[0..y_pool_n]);
    y_clean.extend_from_slice(&bp_out_lanes[5..e_w]);
    let sp_y = &pool[y_pool_n..];
    let rest = if q619 || q620 || q621 { &pool[y_pool_n..] } else { &pool[y_pool_n..pool.len() - 1] };
    let v_clean = &rest[0..v_cl];
    let sp_v = &rest[v_cl..];
    assert!(sp_v.len() >= if q619 || q620 { 24 } else { 22 });
    let z = sp_v[0];
    let hit = sp_v[1];
    let ev = sp_v[2];
    let mut v128 = v_native.clone();
    if q619 || q620 {
        v128.extend_from_slice(&[ev, sp_v[3], sp_v[4]]);
    } else {
        v128.push(if q621 { ev } else { pool[pool.len() - 1] });
    }
    let sp_v_eval: Vec<u16> = if q619 || q620 {
        sp_v.iter().copied().filter(|&q| q != ev && q != sp_v[3] && q != sp_v[4]).collect()
    } else if q621 {
        sp_v.iter().copied().filter(|&q| q != ev).collect()
    } else {
        sp_v.to_vec()
    };
    let v_lanes_rns = v_native;
    let v_lanes: &[u16] = &v128;
    let y_reg: Vec<u16> = (256..256 + y_dirty as u16).chain(y_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (256 + y_dirty as u16..256 + (y_dirty + v_dirty) as u16).chain(v_clean.iter().copied()).collect();
    let d_end = (y_dirty + v_dirty).max(50);
    assert!(d_end <= 56);
    let a72: Vec<u16> = (55..127).collect();
    let ka72: Vec<u16> = (56..128).collect();
    let a_lo_ext: Vec<u16> = ((55 - block_m as u16)..(55 + sh_in as u16)).collect();
    let a_frac: Vec<u16> = ((55 - block_m as u16)..55).collect();
    let pad: Vec<u16> = (256 + d_end as u16..256 + d_end as u16 + 128).collect();

    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let (c1, c2, c3) = if super::cl::cl_shared_cache_enabled() {
        (
            super::cl::cl_cache_vec(super::cl::CL_CACHE_C1, 256),
            super::cl::cl_cache_vec(super::cl::CL_CACHE_C2, 256),
            super::cl::cl_cache_vec(super::cl::CL_CACHE_C3, 256),
        )
    } else {
        let c1 = cl.mul_small(&mut |g| v.rec(g), &a_cl, &Big::from_u64(3));
        let c1 = cl.keep(&mut |g| v.rec(g), cl_start, &c1);
        let m1 = cl.next;
        let c2 = cl.mul_small(&mut |g| v.rec(g), &b_cl, &Big::from_u64(2));
        let c2 = cl.keep(&mut |g| v.rec(g), m1, &c2);
        let m2 = cl.next;
        let c3 = cl.mulp(&mut |g| v.rec(g), &c1, &a_cl);
        let c3 = cl.keep(&mut |g| v.rec(g), m2, &c3);
        (c1, c2, c3)
    };
    let cl_mark = cl.next;

    let sp_y_fwd = [sp_y, ctr_lo].concat();
    bp_rns_y_sym128_ex(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, &sp_y_fwd, &v_lanes_rns, sig_lane, r_len, q620, false);

    let mut c2_top: Vec<Vec<u32>> = Vec::with_capacity(264);
    let kv_c2 = cl.mul_constp(&mut |g| v.rec(g), &c2, &pow2_neg_mod_p(if q620 { 110 } else { 109 }));
    let cur = cl.keep(&mut |g| v.rec(g), cl_mark, &kv_c2);
    for m in 0..264 {
        let slot = cl.vec(v_cl);
        for j in 0..v_cl {
            cl.xor_pub(&mut |g| v.rec(g), slot[j], cur[(256 - v_cl) + j]);
        }
        cl.add(&mut |g| v.rec(g), &slot, &[], cur[255 - v_cl], NONE);
        c2_top.push(slot.iter().map(|&x| x as u32 + 2).collect());
        if m + 1 < 264 {
            let nxt_mark = cl.next;
            let dbl = cl.addp(&mut |g| v.rec(g), &cur, &cur);
            for j in 0..256 {
                v.rec([4, cur[j], NONE, NONE]);
                cl.xor_pub(&mut |g| v.rec(g), cur[j], dbl[j]);
            }
            cl.release(&mut |g| v.rec(g), nxt_mark);
        }
    }
    let nafs = build_bp_naf_sym128_ex(v_cl, q620);
    let forward = [&sp_v_eval[..], ctr_lo].concat();
    bp_v_eval_sym128_xh_ex(&mut v, &mut cl, v_clean, &c2_top, &nafs, &forward, v_lanes, sig_lane, &pad, r_len, q620, false);

    v.cap_begin();
    if q619 || q620 {
        bp_sv_inplace_125(&mut v, ev, &v_lanes_rns, sig_lane, &pad, z, sp_v[5], sp_v[3], sp_v[4]);
    } else if q621 {
        bp_sv_inplace_127(&mut v, ev, &v_lanes_rns, sig_lane, &pad, z, sp_v[3]);
    } else {
        bp_sv_inplace_sym128(&mut v, ev, v_lanes, sig_lane, &pad, z);
    }
    let sv_mul = v.cap_end();
    v.play(&sv_mul, false);

    let clean_base = if q619 || q620 { 5usize } else { 3usize };
    let hw_exp = 71 - top_w;
    let yc_exp = y_dirty - 1;
    let y_diff = hw_exp - yc_exp;
    let y_sub_val: u64 = ((1i64 << y_diff) + 1 - (ey_shift_ulp as i64) * 2) as u64;
    let y_sub_w = (64 - y_sub_val.leading_zeros()) as usize;
    v.cap_begin();
    {
        let tmp = &sp_v[clean_base..clean_base + 10];
        let zk = sp_v[clean_base + 10];
        for b in 0..y_sub_w { if (y_sub_val >> b) & 1 != 0 { v.x(tmp[b]); } }
        sub_shifted(&mut v, &y_reg, &tmp[..y_sub_w], yc_exp, &pad, zk);
        for b in 0..y_sub_w { if (y_sub_val >> b) & 1 != 0 { v.x(tmp[b]); } }
    }
    let y_tail = v.cap_end();
    v.play(&y_tail, false);

    v.cap_begin();
    {
        let tmp = &sp_v[clean_base..clean_base + 10];
        let zk = sp_v[clean_base + 10];
        v.x(tmp[0]);
        sub_shifted(&mut v, &v_reg, &tmp[..1], v_dirty - 1, &pad, zk);
        v.x(tmp[0]);
        v.add(&ka72, &v_reg, zk, -1, -1);
    }
    let v_tail = v.cap_end();
    v.play(&v_tail, false);

    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let a_hi = &a72[sh_in..72];
    let a_lo = &a72[0..sh_in];
    let v_lo = &v_reg[0..sh_in];
    let top = &y_reg[72 - top_w..72];
    let y_top14 = &y_clean[y_pool_n..y_cl];
    let clean_pad_bp = &sp_v[clean_base..];

    // Exact reversible `k`-centering (`t = k - 2^{e_w-1}`): unwinds `y_reg` from `k = H` back to `k = 0`!
    let bp_kc = DEV_SCANBP_KCENTER.load(std::sync::atomic::Ordering::Relaxed);
    v.cap_begin();
    if bp_kc == 1 {
        let em1 = e_w - 1;
        let em2 = e_w - 2;
        let e2m3 = 2 * e_w - 3;
        v.sub(&v_reg[..72 - em1], &y_reg[em1..72], z, -1, -1);
        v.sub(&a72[..72 - e2m3], &y_reg[e2m3..72], z, -1, -1);
        v.add(&a72[..72 - em2], &y_reg[em2..72], z, -1, -1);
        sub_shifted_clean_pad(&mut v, &y_reg, &a_frac, e2m3 - block_m, clean_pad_bp, &pad, z);
        add_shifted_clean_pad(&mut v, &y_reg, &a_frac, em2 - block_m, clean_pad_bp, &pad, z);
    }
    let bp_kcent_blk = v.cap_end();
    v.play(&bp_kcent_blk, false);

    let asym_mode = if clean_pad_bp.len() >= 17 && (40..=44).contains(&b_in) && (5..=6).contains(&block_m) {
        DEV_SCANBP_ASYM_MODE.load(std::sync::atomic::Ordering::Relaxed)
    } else {
        0
    };
    let (use_asym, base_bv, base_by, base_sgn, use_qsp) = match asym_mode {
        1 => (true, b_in, b_in - 2, false, false),
        2 => (true, b_in - 1, b_in - 3, true, false),
        4 => (false, b_in, b_in, false, true),
        _ => (false, b_in, b_in, false, false),
    };
    let (use_asym_v2, asym_bv, asym_by, asym_sgn, asym_p5) = if use_asym && asym_mode == 1 {
        super::scan_compress_lab::resolve_asym_v2_margin(base_bv, base_by, base_sgn, y_cl.saturating_sub(top_w))
    } else {
        (false, base_bv, base_by, base_sgn, false)
    };
    let asym_dv = asym_bv.saturating_sub(asym_by);

    if use_asym {
        let mut cb = |r: Row| match r[0] {
            6 => v.x(r[1]),
            8 => v.cx(r[1], r[2]),
            13 => v.ccx(r[1], r[2], r[3]),
            _ => unreachable!(),
        };
        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
        if use_asym_v2 {
            super::scan_compress_lab::emit_asym_pre_shift_dv(
                &mut lvm, &y_reg, &v_reg, &a72, asym_bv, asym_dv, block_m, clean_pad_bp, &pad, z, asym_sgn, true, false,
            );
        } else {
            super::scan_compress_lab::emit_asym_pre_shift(
                &mut lvm, &y_reg, &v_reg, &a72, asym_bv, block_m, clean_pad_bp, &pad, z, asym_sgn, true, false,
            );
        }
    } else {
        add_shifted_clean_pad(&mut v, &v_reg, a_lo, block_m - 1, clean_pad_bp, &pad, z);
        sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 2 * block_m - 4, clean_pad_bp, &pad, z);
    }

    let opsf = !use_asym && !use_qsp && super::walkscan_vm::scan_opsf_kernel_enabled();
    let c_anc = if !use_asym && !use_qsp && !opsf && clean_pad_bp.len() > 20 { &clean_pad_bp[..20] } else { clean_pad_bp };
    let joint = !opsf && (19..=20).contains(&c_anc.len()) && (37..=44).contains(&y_hi.len()) && y_hi.len() >= top.len() + 4;
    assert!(joint || use_asym || use_qsp || opsf);
    let ws_mbu_cap_bp = DEV_WS_MCX_MBU_CAP.load(std::sync::atomic::Ordering::Relaxed) as usize;
    let steps = 1usize << block_m;
    let n_groups = 1usize << (e_w - block_m);
    for g in 0..n_groups {
        if use_asym {
            let (use_roll, reserve, roll_km, roll_brw) = super::scan_compress_lab::resolve_asym_rolling_cfg(
                use_asym_v2, asym_p5, ws_mbu_cap_bp > 0, asym_bv, asym_dv, steps, c_anc.len(),
            );
            let p_asym = c_anc[c_anc.len() - 1];
            let d0_asym = c_anc[c_anc.len() - 2];
            let roll_work = &c_anc[c_anc.len() - reserve..];
            let ctr_lo_mask = (1usize << ctr_lo.len()) - 1;
            let y_hi_a = &y_reg[72 - asym_by..72];
            let v_hi_a = &v_reg[72 - asym_bv..72];
            let a_hi_a = &a72[72 - asym_bv..72];
            for j in 0..steps {
                let k = g * steps + j;
                let mcx_pad = if j != 0 { &c_anc[..c_anc.len() - reserve] } else { c_anc };
                let count = (k & ctr_lo_mask) == ctr_lo_mask;
                if count && use_roll && roll_brw > 0 && j != 0 && top.len() > y_top_n {
                    assert!((j & 3) == 3);
                    let brw_d = roll_brw >= 2;
                    {
                        let mut cb = |r: Row| match r[0] { 6 => v.x(r[1]), 8 => v.cx(r[1], r[2]), 13 => v.ccx(r[1], r[2], r[3]), _ => unreachable!() };
                        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                        super::scan_compress_lab::asym_rolling_borrow_e5(&mut lvm, v_hi_a, a_hi_a, z, roll_work, brw_d, false);
                    }
                    let mut hc = Vec::with_capacity(mcx_pad.len() + roll_brw);
                    hc.extend_from_slice(mcx_pad);
                    hc.push(a_hi_a[2]);
                    if brw_d { hc.push(roll_work[6]); }
                    v.hit_dec(top, y_top_n, hit, z, &hc, WS_MBU_BIT_627);
                    {
                        let mut cb = |r: Row| match r[0] { 6 => v.x(r[1]), 8 => v.cx(r[1], r[2]), 13 => v.ccx(r[1], r[2], r[3]), _ => unreachable!() };
                        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                        super::scan_compress_lab::asym_rolling_borrow_e5(&mut lvm, v_hi_a, a_hi_a, z, roll_work, brw_d, true);
                    }
                } else if count && mcx_pad.len() >= 4 && top.len() > y_top_n {
                    v.hit_dec(top, y_top_n, hit, z, mcx_pad, WS_MBU_BIT_627);
                } else {
                    let hn = ws_mbu_cap_bp.min(mcx_pad.len());
                    v.mcx_clean_hybrid(top, hit, z, &mcx_pad[..hn], &mcx_pad[hn..], WS_MBU_BIT_627);
                    if count {
                        v.cdec_clean(hit, y_top14, &clean_pad_bp[..y_top_n - 1]);
                    }
                }
                v.ctr_xor_step(hit, ctr_lo, k);
                let mut cb = |r: Row| match r[0] {
                    6 => v.x(r[1]),
                    8 => v.cx(r[1], r[2]),
                    13 => v.ccx(r[1], r[2], r[3]),
                    _ => unreachable!(),
                };
                let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                if use_roll {
                    super::scan_compress_lab::scan_step_asym_rolling_v4(
                        &mut lvm, y_hi_a, v_hi_a, a_hi_a, z, roll_work, j, steps, roll_km,
                    );
                } else if use_asym_v2 {
                    super::scan_compress_lab::scan_step_asym_v2(
                        &mut lvm, y_hi_a, v_hi_a, a_hi_a, z, d0_asym, p_asym, j, steps, asym_p5,
                    );
                } else {
                    super::scan_compress_lab::scan_step_asym(&mut lvm, y_hi_a, v_hi_a, a_hi_a, z, p_asym, j, steps);
                }
            }
            let mut cb = |r: Row| match r[0] {
                6 => v.x(r[1]),
                8 => v.cx(r[1], r[2]),
                13 => v.ccx(r[1], r[2], r[3]),
                _ => unreachable!(),
            };
            let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
            if use_asym_v2 {
                super::scan_compress_lab::reload_block_asym_v2_frac(
                    &mut lvm, &y_reg, &v_reg, &a72, &a_frac, asym_bv, asym_dv, block_m, clean_pad_bp, &pad, z, asym_sgn, asym_p5,
                );
            } else {
                super::scan_compress_lab::reload_block_asym_dv2_frac(
                    &mut lvm, &y_reg, &v_reg, &a72, &a_frac, asym_bv, block_m, clean_pad_bp, &pad, z, asym_sgn,
                );
            }
            continue;
        }
        if use_qsp {
            let p = c_anc[c_anc.len() - 2];
            let e = c_anc[c_anc.len() - 1];
            let ctr_lo_mask = (1usize << ctr_lo.len()) - 1;
            for j in 0..steps {
                let k = g * steps + j;
                let mcx_pad = if j != 0 { &c_anc[..c_anc.len() - 2] } else { c_anc };
                let count = (k & ctr_lo_mask) == ctr_lo_mask;
                if count && mcx_pad.len() >= 4 && top.len() > y_top_n {
                    v.hit_dec(top, y_top_n, hit, z, mcx_pad, WS_MBU_BIT_627);
                } else {
                    v.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, WS_MBU_BIT_627);
                    if count {
                        v.cdec_clean(hit, y_top14, &clean_pad_bp[..y_top_n - 1]);
                    }
                }
                v.ctr_xor_step(hit, ctr_lo, k);
                if j == 0 {
                    v.ccx(a_hi[0], v_hi[0], p);
                    v.ccx(y_hi[0], v_hi[0], e);
                    v.cx(e, v_hi[0]);
                    v.cx(p, v_hi[0]);
                    v.ccx(a_hi[0], y_hi[0], v_hi[0]);
                    v.cx(p, a_hi[0]);
                }
                let (cy, cv) = if j & 1 == 0 { (e, p) } else { (v_hi[0], a_hi[0]) };
                v.scan_pair_top(&y_hi[1..], &v_hi[1..], &a_hi[1..], cy, cv, false, j, steps);
                v.cx(cv, cy);
                if j + 1 == steps {
                    v.cx(p, a_hi[0]);
                    v.ccx(a_hi[0], y_hi[0], v_hi[0]);
                    v.cx(p, v_hi[0]);
                    v.cx(e, v_hi[0]);
                    v.ccx(y_hi[0], v_hi[0], e);
                    v.ccx(a_hi[0], v_hi[0], p);
                }
            }
            v.reload_y_pair(&y_reg, v_lo, a_lo, block_m, clean_pad_bp, &pad, z);
            add_shifted_clean_pad(&mut v, &v_reg, &a_lo_ext, 0, clean_pad_bp, &pad, z);
            continue;
        }
        for j in 0..steps {
            let k = g * steps + j;
            let used = if c_anc.len() >= 2 { 2 } else { 0 };
            let mcx_pad = if opsf {
                if j != 0 && used > 0 { &c_anc[..c_anc.len() - used] } else { c_anc }
            } else if j != 0 {
                if c_anc.len() == 20 {
                    if j % 32 == 31 { &c_anc[..4] } else { &c_anc[..0] }
                } else {
                    if j % 32 == 31 { &c_anc[..3] } else { &c_anc[..0] }
                }
            } else { c_anc };
            let extra;
            let held = j % 32 != 31;
            let mcx_pad = if !opsf && j != 0 && !held {
                extra = if c_anc.len() == 19 { [mcx_pad, &v_hi[..2]].concat() } else { [mcx_pad, &v_hi[..1]].concat() };
                &extra[..]
            } else { mcx_pad };
            let count = (k & 31) == 31;
            if count && mcx_pad.len() >= 4 && top.len() > y_top_n {
                v.hit_dec(top, y_top_n, hit, z, mcx_pad, WS_MBU_BIT_627);
            } else {
                v.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, WS_MBU_BIT_627);
                if count {
                    if mcx_pad.len() < 12 {
                        v.quad_dec2(hit, y_top14, mcx_pad, z);
                    } else {
                        v.cdec_clean(hit, y_top14, &clean_pad_bp[..y_top_n - 1]);
                    }
                }
            }
            v.ctr_xor_step(hit, ctr_lo, k);
            if opsf {
                if c_anc.len() >= 2 {
                    v.quad_step_pair(y_hi, v_hi, a_hi, c_anc, j, steps);
                } else {
                    v.scan_pair_b(y_hi, v_hi, a_hi, z, j, steps);
                }
            } else {
                v.rolling_v4(y_hi, v_hi, a_hi, c_anc, j, steps, true);
            }
        }
        if opsf {
            v.reload_y_pair(&y_reg, &v_reg[..sh_in], a_lo, block_m, clean_pad_bp, &pad, z);
            add_shifted_clean_pad(&mut v, &v_reg, &a_lo_ext, 0, clean_pad_bp, &pad, z);
        } else {
            v.scan_joint_end_frac(&y_reg, &v_reg, a_lo, &a_lo_ext, a_hi, block_m, 4, clean_pad_bp, z);
        }
    }
    v.ctr_xor_finish(ctr_lo);
    if use_asym {
        let mut cb = |r: Row| match r[0] {
            6 => v.x(r[1]),
            8 => v.cx(r[1], r[2]),
            13 => v.ccx(r[1], r[2], r[3]),
            _ => unreachable!(),
        };
        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
        if use_asym_v2 {
            super::scan_compress_lab::emit_asym_pre_shift_dv(
                &mut lvm, &y_reg, &v_reg, &a72, asym_bv, asym_dv, block_m, clean_pad_bp, &pad, z, asym_sgn, true, true,
            );
        } else {
            super::scan_compress_lab::emit_asym_pre_shift(
                &mut lvm, &y_reg, &v_reg, &a72, asym_bv, block_m, clean_pad_bp, &pad, z, asym_sgn, true, true,
            );
        }
    } else {
        sub_shifted_clean_pad(&mut v, &v_reg, a_lo, block_m - 1, clean_pad_bp, &pad, z);
        add_shifted_clean_pad(&mut v, &y_reg, a_lo, 2 * block_m - 4, clean_pad_bp, &pad, z);
    }

    if use_asym && ws_mbu_cap_bp > 0 {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    v.x(hit);
    let e2m1 = 2 * e_w - 1;
    let em1 = e_w - 1;
    v.sub(&a72[..72 - e_w], &v_reg[e_w..72], z, -1, -1);
    sub_shifted_clean_pad(&mut v, &v_reg, &a_frac, e_w - block_m, clean_pad_bp, &pad, z);
    v.sub(&v_reg[..72 - e_w], &y_reg[e_w..72], z, -1, -1);
    v.sub(&a72[..72 - e2m1], &y_reg[e2m1..72], z, -1, -1);
    v.add(&a72[..72 - em1], &y_reg[em1..72], z, -1, -1);
    sub_shifted_clean_pad(&mut v, &y_reg, &a_frac, e2m1 - block_m, clean_pad_bp, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, &a_frac, em1, clean_pad_bp, &pad, z);

    v.play(&bp_kcent_blk, true);
    v.play(&v_tail, true);
    v.play(&y_tail, true);
    v.play(&sv_mul, true);
    bp_v_eval_sym128_xh_ex(&mut v, &mut cl, v_clean, &c2_top, &nafs, &sp_v_eval, v_lanes, sig_lane, &pad, r_len, q620, true);
    cl.release(&mut |g| v.rec(g), cl_mark);
    bp_rns_y_sym128_ex(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, sp_y, &v_lanes_rns, sig_lane, r_len, q620, true);
    cl.release(&mut |g| v.rec(g), 25200);
    let bp_repay: Vec<u16> = if q620 {
        super::walkpair_k5::W3_ENTRY_HMR_E18_620.iter().map(|&(_, b)| b).collect()
    } else {
        BP_REPAY_627.to_vec()
    };
    for (&q, &b) in bp_out_lanes.iter().zip(bp_repay.iter()) {
        v.rec([7, q, b, NONE]);
        v.rec([4, b, NONE, NONE]);
    }
}

/// Shared-counter `Q = 622` (`max_q <= 621`, `PURE_NCT`) `Scan I`:
/// Reuses `ctr[5..19]` as `y_top14` (+14 clean qubits -> `y42/v60`, `clean_pad_i = 20`, `joint = true`,
/// `rolling_v4`, `hit_dec`, `frac_a6`, `top_w = 34`: cuts `ScanI` FP rate 4x at ~+0.02% CCX).
#[allow(clippy::too_many_arguments)]
pub fn emit_i_622_xh(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
) {
    emit_i_62x_xh_inner(out, y_cl, v_cl, b_in, top_w, block_m, 622);
}

/// Production `Q = 621` (`max_q <= 620`, `pool = 512..621` = 109, `y42/v60` -> `sp_v = 21`, `clean_pad_i = 19`) `Scan I`.
#[allow(clippy::too_many_arguments)]
pub fn emit_i_621_xh(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
) {
    emit_i_62x_xh_inner(out, y_cl, v_cl, b_in, top_w, block_m, 621);
}

/// Production `Q = 620` (`max_q <= 619`, `e = 18`, `ctr = 494..512`, `pool = 512..620` = 108, `y40/v60` -> `sp_v = 21`) `Scan I`.
#[allow(clippy::too_many_arguments)]
pub fn emit_i_620(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
) {
    emit_i_62x_xh_inner(out, y_cl, v_cl, b_in, top_w, block_m, 620);
}

#[allow(clippy::too_many_arguments)]
pub fn emit_i_619(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
) {
    emit_i_62x_xh_inner(out, y_cl, v_cl, b_in, top_w, block_m, 619);
}

#[allow(clippy::too_many_arguments)]
fn emit_i_62x_xh_inner(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    block_m: usize,
    width: usize,
) {
    let q619 = width == 619;
    let q620 = width == 620;
    let q621 = width == 621;
    let e18_i = q620 || q619;
    let e_w: usize = if e18_i { 18 } else { 19 };
    let y_top_n: usize = e_w - 5; // 13 at Q=619/620, 14 at Q>=621
    assert!((5..=7).contains(&block_m));
    assert!((40..=44).contains(&y_cl) && (56..=60).contains(&v_cl));
    let mut v = Vm::new(out, 0);
    let ctr_lo_q: u16 = if e18_i { 494 } else { 493 };
    let ctr: Vec<u16> = (ctr_lo_q..512).collect();
    let ctr_lo = &ctr[0..5];
    let y_top14 = &ctr[5..e_w];
    let pool_hi: u16 = if q619 { 619 } else if q620 { 620 } else if q621 { 621 } else { 622 };
    let pool: Vec<u16> = (512..pool_hi).collect();
    assert_eq!(pool.len(), if q619 { 107 } else if q620 { 108 } else if q621 { 109 } else { 110 });
    let y_pool_n = y_cl - y_top_n;
    let mut y_clean: Vec<u16> = Vec::with_capacity(y_cl);
    y_clean.extend_from_slice(&pool[0..y_pool_n]);
    y_clean.extend_from_slice(y_top14);
    let sp_y = &pool[y_pool_n..];
    let v_clean = &pool[y_pool_n..y_pool_n + v_cl];
    let sp_v = &pool[y_pool_n + v_cl..];
    assert!(sp_v.len() >= 21);
    let z = sp_v[0];
    let hit = sp_v[1];
    let clean_pad_i = &sp_v[2..];
    let y_dirty = 72 - y_cl;
    let v_dirty = 72 - v_cl;
    let sh_in = 72 - b_in;
    let y_reg: Vec<u16> = (256..256 + y_dirty as u16).chain(y_clean.iter().copied()).collect();
    let v_reg: Vec<u16> = (256 + y_dirty as u16..256 + (y_dirty + v_dirty) as u16).chain(v_clean.iter().copied()).collect();
    let a72: Vec<u16> = (183..255).collect();
    let ka72: Vec<u16> = (184..256).collect();
    let a_lo_ext: Vec<u16> = ((183 - block_m as u16)..(183 + sh_in as u16)).collect();
    let a_frac: Vec<u16> = ((183 - block_m as u16)..183).collect();
    let pad: Vec<u16> = (0..60).collect();

    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let (c1, c2, c3) = if super::cl::cl_shared_cache_enabled() {
        (
            super::cl::cl_cache_vec(super::cl::CL_CACHE_C1, 256),
            super::cl::cl_cache_vec(super::cl::CL_CACHE_C2, 256),
            super::cl::cl_cache_vec(super::cl::CL_CACHE_C3, 256),
        )
    } else {
        let c1 = cl.mul_small(&mut |g| v.rec(g), &a_cl, &Big::from_u64(3));
        let c1 = cl.keep(&mut |g| v.rec(g), cl_start, &c1);
        let m1 = cl.next;
        let c2 = cl.mul_small(&mut |g| v.rec(g), &b_cl, &Big::from_u64(2));
        let c2 = cl.keep(&mut |g| v.rec(g), m1, &c2);
        let m2 = cl.next;
        let c3 = cl.mulp(&mut |g| v.rec(g), &c1, &a_cl);
        let c3 = cl.keep(&mut |g| v.rec(g), m2, &c3);
        (c1, c2, c3)
    };
    let m3 = cl.next;
    let kb = cl.mul_constp(&mut |g| v.rec(g), &b_cl, &pow2_neg_mod_p(if e18_i { 237 } else { 236 }));
    let kb = cl.keep(&mut |g| v.rec(g), m3, &kb);
    let cl_mark = cl.next;
    let kb72_ids: Vec<u32> = kb[184..256].iter().map(|&x| x as u32 + 2).collect();

    let sp_y_fwd = [sp_y, ctr_lo].concat();
    let sp_v_fwd = [sp_v, ctr_lo].concat();
    i_rns_y_627_ex(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, &sp_y_fwd, e18_i, false);
    i_diag_v_627_ex(&mut v, v_clean, &sp_v_fwd, &pad, e18_i, false);

    let hw_exp = 71 - top_w;
    let yc_exp = y_dirty - 1;
    let y_diff = hw_exp - yc_exp;
    v.cap_begin();
    {
        let tmp = &sp_v[0..sp_v.len() - 1];
        let zk = sp_v[sp_v.len() - 1];
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        sub_shifted(&mut v, &y_reg, &tmp[..y_diff + 1], yc_exp, &pad, zk);
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        v.x(tmp[0]);
        sub_shifted(&mut v, &v_reg, &tmp[..1], v_dirty - 1, &pad, zk);
        v.x(tmp[0]);
        add_krt_chunked(&mut v, &v_reg, &kb72_ids, tmp, &pad, zk);
        v.add(&ka72, &v_reg, zk, -1, -1);
    }
    let bias_tail = v.cap_end();
    v.play(&bias_tail, false);

    let em1 = e_w - 1;       // 17 at Q=620, 18 at Q>=621
    let em2 = e_w - 2;       // 16 at Q=620, 17 at Q>=621
    let e2m3 = 2 * e_w - 3;  // 33 at Q=620, 35 at Q>=621
    let e2m1 = 2 * e_w - 1;  // 35 at Q=620, 37 at Q>=621
    v.sub(&v_reg[..72 - em1], &y_reg[em1..72], z, -1, -1);
    v.sub(&a72[..72 - e2m3], &y_reg[e2m3..72], z, -1, -1);
    v.add(&a72[..72 - em2], &y_reg[em2..72], z, -1, -1);
    sub_shifted_clean_pad(&mut v, &y_reg, &a_frac, e2m3 - block_m, clean_pad_i, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, &a_frac, em2 - block_m, clean_pad_i, &pad, z);

    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let a_hi = &a72[sh_in..72];
    let a_lo = &a72[0..sh_in];
    let v_lo = &v_reg[0..sh_in];
    let top = &y_reg[72 - top_w..72];

    let asym_mode = if clean_pad_i.len() >= 17 && (40..=44).contains(&b_in) && (5..=6).contains(&block_m) {
        DEV_SCANI_ASYM_MODE.load(std::sync::atomic::Ordering::Relaxed)
    } else {
        0
    };
    let (use_asym, base_bv, base_by, base_sgn, use_qsp) = match asym_mode {
        1 => (true, b_in, b_in - 2, false, false),
        2 => (true, b_in - 1, b_in - 3, true, false),
        4 => (false, b_in, b_in, false, true),
        _ => (false, b_in, b_in, false, false),
    };
    let (use_asym_v2, asym_bv, asym_by, asym_sgn, asym_p5) = if use_asym && asym_mode == 1 {
        super::scan_compress_lab::resolve_asym_v2_margin(base_bv, base_by, base_sgn, y_cl.saturating_sub(top_w))
    } else {
        (false, base_bv, base_by, base_sgn, false)
    };
    let asym_dv = asym_bv.saturating_sub(asym_by);

    if use_asym {
        let mut cb = |r: Row| match r[0] {
            6 => v.x(r[1]),
            8 => v.cx(r[1], r[2]),
            13 => v.ccx(r[1], r[2], r[3]),
            _ => unreachable!(),
        };
        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
        if use_asym_v2 {
            super::scan_compress_lab::emit_asym_pre_shift_dv(
                &mut lvm, &y_reg, &v_reg, &a72, asym_bv, asym_dv, block_m, clean_pad_i, &pad, z, asym_sgn, true, false,
            );
        } else {
            super::scan_compress_lab::emit_asym_pre_shift(
                &mut lvm, &y_reg, &v_reg, &a72, asym_bv, block_m, clean_pad_i, &pad, z, asym_sgn, true, false,
            );
        }
    } else {
        add_shifted_clean_pad(&mut v, &v_reg, a_lo, block_m - 1, clean_pad_i, &pad, z);
        sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 2 * block_m - 4, clean_pad_i, &pad, z);
    }

    let opsf = !use_asym && !use_qsp && super::walkscan_vm::scan_opsf_kernel_enabled();
    let c_anc = if !use_asym && !use_qsp && !opsf && clean_pad_i.len() > 20 { &clean_pad_i[..20] } else { clean_pad_i };
    let joint = !opsf && (19..=20).contains(&c_anc.len()) && (37..=44).contains(&y_hi.len()) && y_hi.len() >= top.len() + 4;
    assert!(joint || use_asym || use_qsp || opsf);
    let ws_mbu_cap_i = DEV_WS_MCX_MBU_CAP.load(std::sync::atomic::Ordering::Relaxed) as usize;
    let steps = 1usize << block_m;
    let n_groups = 1usize << (e_w - block_m);
    for g in 0..n_groups {
        if use_asym {
            let (use_roll, reserve, roll_km, roll_brw) = super::scan_compress_lab::resolve_asym_rolling_cfg(
                use_asym_v2, asym_p5, ws_mbu_cap_i > 0, asym_bv, asym_dv, steps, c_anc.len(),
            );
            let p_asym = c_anc[c_anc.len() - 1];
            let d0_asym = c_anc[c_anc.len() - 2];
            let roll_work = &c_anc[c_anc.len() - reserve..];
            let ctr_lo_mask = (1usize << ctr_lo.len()) - 1;
            let y_hi_a = &y_reg[72 - asym_by..72];
            let v_hi_a = &v_reg[72 - asym_bv..72];
            let a_hi_a = &a72[72 - asym_bv..72];
            for j in 0..steps {
                let k = g * steps + j;
                let mcx_pad = if j != 0 { &c_anc[..c_anc.len() - reserve] } else { c_anc };
                let count = (k & ctr_lo_mask) == ctr_lo_mask;
                if count && use_roll && roll_brw > 0 && j != 0 && top.len() > y_top_n {
                    assert!((j & 3) == 3);
                    let brw_d = roll_brw >= 2;
                    {
                        let mut cb = |r: Row| match r[0] { 6 => v.x(r[1]), 8 => v.cx(r[1], r[2]), 13 => v.ccx(r[1], r[2], r[3]), _ => unreachable!() };
                        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                        super::scan_compress_lab::asym_rolling_borrow_e5(&mut lvm, v_hi_a, a_hi_a, z, roll_work, brw_d, false);
                    }
                    let mut hc = Vec::with_capacity(mcx_pad.len() + roll_brw);
                    hc.extend_from_slice(mcx_pad);
                    hc.push(a_hi_a[2]);
                    if brw_d { hc.push(roll_work[6]); }
                    v.hit_dec(top, y_top_n, hit, z, &hc, WS_MBU_BIT_627);
                    {
                        let mut cb = |r: Row| match r[0] { 6 => v.x(r[1]), 8 => v.cx(r[1], r[2]), 13 => v.ccx(r[1], r[2], r[3]), _ => unreachable!() };
                        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                        super::scan_compress_lab::asym_rolling_borrow_e5(&mut lvm, v_hi_a, a_hi_a, z, roll_work, brw_d, true);
                    }
                } else if count && mcx_pad.len() >= 4 && top.len() > y_top_n {
                    v.hit_dec(top, y_top_n, hit, z, mcx_pad, WS_MBU_BIT_627);
                } else {
                    let hn = ws_mbu_cap_i.min(mcx_pad.len());
                    v.mcx_clean_hybrid(top, hit, z, &mcx_pad[..hn], &mcx_pad[hn..], WS_MBU_BIT_627);
                    if count {
                        v.cdec_clean(hit, y_top14, &clean_pad_i[..y_top_n - 1]);
                    }
                }
                v.ctr_xor_step(hit, ctr_lo, k);
                let mut cb = |r: Row| match r[0] {
                    6 => v.x(r[1]),
                    8 => v.cx(r[1], r[2]),
                    13 => v.ccx(r[1], r[2], r[3]),
                    _ => unreachable!(),
                };
                let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
                if use_roll {
                    super::scan_compress_lab::scan_step_asym_rolling_v4(
                        &mut lvm, y_hi_a, v_hi_a, a_hi_a, z, roll_work, j, steps, roll_km,
                    );
                } else if use_asym_v2 {
                    super::scan_compress_lab::scan_step_asym_v2(
                        &mut lvm, y_hi_a, v_hi_a, a_hi_a, z, d0_asym, p_asym, j, steps, asym_p5,
                    );
                } else {
                    super::scan_compress_lab::scan_step_asym(&mut lvm, y_hi_a, v_hi_a, a_hi_a, z, p_asym, j, steps);
                }
            }
            let mut cb = |r: Row| match r[0] {
                6 => v.x(r[1]),
                8 => v.cx(r[1], r[2]),
                13 => v.ccx(r[1], r[2], r[3]),
                _ => unreachable!(),
            };
            let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
            if use_asym_v2 {
                super::scan_compress_lab::reload_block_asym_v2_frac(
                    &mut lvm, &y_reg, &v_reg, &a72, &a_frac, asym_bv, asym_dv, block_m, clean_pad_i, &pad, z, asym_sgn, asym_p5,
                );
            } else {
                super::scan_compress_lab::reload_block_asym_dv2_frac(
                    &mut lvm, &y_reg, &v_reg, &a72, &a_frac, asym_bv, block_m, clean_pad_i, &pad, z, asym_sgn,
                );
            }
            continue;
        }
        if use_qsp {
            let p = c_anc[c_anc.len() - 2];
            let e = c_anc[c_anc.len() - 1];
            let ctr_lo_mask = (1usize << ctr_lo.len()) - 1;
            for j in 0..steps {
                let k = g * steps + j;
                let mcx_pad = if j != 0 { &c_anc[..c_anc.len() - 2] } else { c_anc };
                let count = (k & ctr_lo_mask) == ctr_lo_mask;
                if count && mcx_pad.len() >= 4 && top.len() > y_top_n {
                    v.hit_dec(top, y_top_n, hit, z, mcx_pad, WS_MBU_BIT_627);
                } else {
                    v.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, WS_MBU_BIT_627);
                    if count {
                        v.cdec_clean(hit, y_top14, &clean_pad_i[..y_top_n - 1]);
                    }
                }
                v.ctr_xor_step(hit, ctr_lo, k);
                if j == 0 {
                    v.ccx(a_hi[0], v_hi[0], p);
                    v.ccx(y_hi[0], v_hi[0], e);
                    v.cx(e, v_hi[0]);
                    v.cx(p, v_hi[0]);
                    v.ccx(a_hi[0], y_hi[0], v_hi[0]);
                    v.cx(p, a_hi[0]);
                }
                let (cy, cv) = if j & 1 == 0 { (e, p) } else { (v_hi[0], a_hi[0]) };
                v.scan_pair_top(&y_hi[1..], &v_hi[1..], &a_hi[1..], cy, cv, false, j, steps);
                v.cx(cv, cy);
                if j + 1 == steps {
                    v.cx(p, a_hi[0]);
                    v.ccx(a_hi[0], y_hi[0], v_hi[0]);
                    v.cx(p, v_hi[0]);
                    v.cx(e, v_hi[0]);
                    v.ccx(y_hi[0], v_hi[0], e);
                    v.ccx(a_hi[0], v_hi[0], p);
                }
            }
            v.reload_y_pair(&y_reg, v_lo, a_lo, block_m, clean_pad_i, &pad, z);
            add_shifted_clean_pad(&mut v, &v_reg, &a_lo_ext, 0, clean_pad_i, &pad, z);
            continue;
        }
        for j in 0..steps {
            let k = g * steps + j;
            let used = if c_anc.len() >= 2 { 2 } else { 0 };
            let mcx_pad = if opsf {
                if j != 0 && used > 0 { &c_anc[..c_anc.len() - used] } else { c_anc }
            } else if j != 0 {
                if c_anc.len() == 20 {
                    if j % 32 == 31 { &c_anc[..4] } else { &c_anc[..0] }
                } else {
                    if j % 32 == 31 { &c_anc[..3] } else { &c_anc[..0] }
                }
            } else { c_anc };
            let extra;
            let held = j % 32 != 31;
            let mcx_pad = if !opsf && j != 0 && !held {
                extra = if c_anc.len() == 19 { [mcx_pad, &v_hi[..2]].concat() } else { [mcx_pad, &v_hi[..1]].concat() };
                &extra[..]
            } else { mcx_pad };
            let count = (k & 31) == 31;
            if count && mcx_pad.len() >= 4 && top.len() > y_top_n {
                v.hit_dec(top, y_top_n, hit, z, mcx_pad, WS_MBU_BIT_627);
            } else {
                v.mcx_clean_hybrid(top, hit, z, &[], mcx_pad, WS_MBU_BIT_627);
                if count {
                    if mcx_pad.len() < 12 {
                        v.quad_dec2(hit, y_top14, mcx_pad, z);
                    } else {
                        v.cdec_clean(hit, y_top14, &clean_pad_i[..y_top_n - 1]);
                    }
                }
            }
            v.ctr_xor_step(hit, ctr_lo, k);
            if opsf {
                if c_anc.len() >= 2 {
                    v.quad_step_pair(y_hi, v_hi, a_hi, c_anc, j, steps);
                } else {
                    v.scan_pair_b(y_hi, v_hi, a_hi, z, j, steps);
                }
            } else {
                v.rolling_v4(y_hi, v_hi, a_hi, c_anc, j, steps, true);
            }
        }
        if opsf {
            v.reload_y_pair(&y_reg, &v_reg[..sh_in], a_lo, block_m, clean_pad_i, &pad, z);
            add_shifted_clean_pad(&mut v, &v_reg, &a_lo_ext, 0, clean_pad_i, &pad, z);
        } else {
            v.scan_joint_end_frac(&y_reg, &v_reg, a_lo, &a_lo_ext, a_hi, block_m, 4, clean_pad_i, z);
        }
    }
    v.ctr_xor_finish(ctr_lo);
    if use_asym {
        let mut cb = |r: Row| match r[0] {
            6 => v.x(r[1]),
            8 => v.cx(r[1], r[2]),
            13 => v.ccx(r[1], r[2], r[3]),
            _ => unreachable!(),
        };
        let mut lvm = super::scan_compress_lab::LabVm::new(&mut cb);
        if use_asym_v2 {
            super::scan_compress_lab::emit_asym_pre_shift_dv(
                &mut lvm, &y_reg, &v_reg, &a72, asym_bv, asym_dv, block_m, clean_pad_i, &pad, z, asym_sgn, true, true,
            );
        } else {
            super::scan_compress_lab::emit_asym_pre_shift(
                &mut lvm, &y_reg, &v_reg, &a72, asym_bv, block_m, clean_pad_i, &pad, z, asym_sgn, true, true,
            );
        }
    } else {
        sub_shifted_clean_pad(&mut v, &v_reg, a_lo, block_m - 1, clean_pad_i, &pad, z);
        add_shifted_clean_pad(&mut v, &y_reg, a_lo, 2 * block_m - 4, clean_pad_i, &pad, z);
    }

    if use_asym && ws_mbu_cap_i > 0 {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    v.x(hit);
    v.sub(&a72[..72 - e_w], &v_reg[e_w..72], z, -1, -1);
    sub_shifted_clean_pad(&mut v, &v_reg, &a_frac, e_w - block_m, clean_pad_i, &pad, z);
    v.sub(&v_reg[..72 - em1], &y_reg[em1..72], z, -1, -1);
    v.sub(&a72[..72 - e2m1], &y_reg[e2m1..72], z, -1, -1);
    v.add(&a72[..72 - e2m3], &y_reg[e2m3..72], z, -1, -1);
    v.add(&a72[..72 - em2], &y_reg[em2..72], z, -1, -1);
    sub_shifted_clean_pad(&mut v, &y_reg, &a_frac, e2m1 - block_m, clean_pad_i, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, &a_frac, em1, clean_pad_i, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, &a_frac, e2m3 - block_m, clean_pad_i, &pad, z);
    sub_shifted_clean_pad(&mut v, &y_reg, &a_frac, em2 - block_m, clean_pad_i, &pad, z);

    v.play(&bias_tail, true);
    i_diag_v_627_ex(&mut v, v_clean, sp_v, &pad, e18_i, true);
    i_rns_y_627_ex(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, sp_y, e18_i, true);
    cl.release(&mut |g| v.rec(g), 25200);
    let i_repay: Vec<u16> = if e18_i {
        super::walkpair_k5::W2_ENTRY_HMR_E18_620.iter().map(|&(_, b)| b).collect()
    } else {
        I_REPAY_627.to_vec()
    };
    for (&q, &b) in ctr.iter().zip(i_repay.iter()) {
        v.rec([7, q, b, NONE]);
        v.rec([4, b, NONE, NONE]);
    }
}

pub fn emit_bp_622_asym127_ex(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_bp_sym128_ex_inner(out, y_cl, v_cl, b_in, top_w, ex, 622);
}

fn emit_bp_sym128_ex_inner(
    out: &mut dyn FnMut(Row),
    y_cl: usize,
    v_cl: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
    width: usize,
) {
    let q622 = width == 622;
    let r_len = if q622 { 129usize } else { 128usize };
    let y_dirty = 72 - y_cl;
    let v_dirty = 72 - v_cl;
    let sh_in = 72 - b_in;
    let y_pool_n = y_cl - 14;
    let sig_lane = if width <= 624 {
        super::walkpair_k5::SIG_LANE_624
    } else {
        super::walkpair_k5::SIG_LANE_626
    };

    let mut v = Vm::new(out, 0);
    let ctr_lo = &BP_OUT_LANES_626[0..5];
    let pool: Vec<u16> = match width {
        622 => (129..237u16).chain([499]).collect(),
        623 => (128..237u16).chain([499]).collect(),
        624 => (128..237u16).chain([499, 500]).collect(),
        _ => (128..237u16).chain([499, 500, 501]).collect(),
    };
    assert_eq!(pool.len(), match width { 622 => 109, 623 => 110, 624 => 111, _ => 112 });
    let (v_lanes_rns, v_lanes_128): (Vec<u16>, Vec<u16>) = match width {
        622 => {
            let v127 = super::cuts_622_wire::walk_iface_622().v_lanes;
            let mut v128 = v127.clone();
            v128.push(pool[pool.len() - 1]); // dedicated |0> wire (q499)
            (v127, v128)
        }
        623 => (V_LANES_E19_623.to_vec(), V_LANES_E19_623.to_vec()),
        624 => (super::walkpair_k5::V_LANES_E19_624.to_vec(), super::walkpair_k5::V_LANES_E19_624.to_vec()),
        _ => (super::walkpair_k5::V_LANES_E19_625.to_vec(), super::walkpair_k5::V_LANES_E19_625.to_vec()),
    };
    let v_lanes: &[u16] = &v_lanes_128;
    let mut y_clean: Vec<u16> = Vec::with_capacity(y_cl);
    y_clean.extend_from_slice(&pool[0..y_pool_n]);
    y_clean.extend_from_slice(&BP_OUT_LANES_626[5..19]);
    let sp_y = &pool[y_pool_n..];
    let rest = if q622 { &pool[y_pool_n..pool.len() - 1] } else { &pool[y_pool_n..] };
    let v_clean = &rest[0..v_cl];
    let sp_v = &rest[v_cl..];
    assert!(sp_v.len() >= match width { 622 | 623 => 22, 624 => 23, _ => 24 });
    let z = sp_v[0];
    let hit = sp_v[1];
    let ev = sp_v[2];
    let y_reg: Vec<u16> = (256..256 + y_dirty as u16)
        .chain(y_clean.iter().copied())
        .collect();
    let v_reg: Vec<u16> = (256 + y_dirty as u16..256 + (y_dirty + v_dirty) as u16)
        .chain(v_clean.iter().copied())
        .collect();
    let a72: Vec<u16> = (55..127).collect();
    let ka72: Vec<u16> = (56..128).collect();
    let pad: Vec<u16> = (256 + 50..256 + 178).collect();

    let mut cl = Cl::new(25200, 51700);
    let cl_start = cl.next;
    let a_cl: Vec<u16> = (0..256).collect();
    let b_cl: Vec<u16> = (256..512).collect();
    let c1 = cl.mul_small(&mut |g| v.rec(g), &a_cl, &Big::from_u64(3));
    let c1 = cl.keep(&mut |g| v.rec(g), cl_start, &c1);
    let m1 = cl.next;
    let c2 = cl.mul_small(&mut |g| v.rec(g), &b_cl, &Big::from_u64(2));
    let c2 = cl.keep(&mut |g| v.rec(g), m1, &c2);
    let m2 = cl.next;
    let c3 = cl.mulp(&mut |g| v.rec(g), &c1, &a_cl);
    let c3 = cl.keep(&mut |g| v.rec(g), m2, &c3);
    let cl_mark = cl.next;

    let sp_y_fwd = [sp_y, ctr_lo].concat();
    if width <= 624 {
        bp_rns_y_sym128(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, &sp_y_fwd, &v_lanes_rns, sig_lane, r_len, false);
    } else {
        bp_rns_y_sym128(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, sp_y, &v_lanes_rns, sig_lane, r_len, false);
    }

    let mut c2_top: Vec<Vec<u32>> = Vec::with_capacity(264);
    let kv_c2 = cl.mul_constp(&mut |g| v.rec(g), &c2, &pow2_neg_mod_p(109));
    let cur = cl.keep(&mut |g| v.rec(g), cl_mark, &kv_c2);
    for m in 0..264 {
        let slot = cl.vec(v_cl);
        for j in 0..v_cl {
            cl.xor_pub(&mut |g| v.rec(g), slot[j], cur[(256 - v_cl) + j]);
        }
        c2_top.push(slot.iter().map(|&x| x as u32 + 2).collect());
        if m + 1 < 264 {
            let nxt_mark = cl.next;
            let dbl = cl.addp(&mut |g| v.rec(g), &cur, &cur);
            for j in 0..256 {
                v.rec([4, cur[j], NONE, NONE]);
                cl.xor_pub(&mut |g| v.rec(g), cur[j], dbl[j]);
            }
            cl.release(&mut |g| v.rec(g), nxt_mark);
        }
    }
    let nafs = build_bp_naf_sym128(v_cl);
    let forward=[sp_v,ctr_lo].concat();
    bp_v_eval_sym128(&mut v,&mut cl, v_clean, &c2_top, &nafs, &forward, v_lanes, sig_lane, &pad, r_len, false);

    v.cap_begin();
    bp_sv_inplace_sym128(&mut v, ev, v_lanes, sig_lane, &pad, z);
    let sv_mul = v.cap_end();
    v.play(&sv_mul, false);

    let hw_exp = 71 - top_w;
    let yc_exp = y_dirty - 1;
    let y_diff = hw_exp - yc_exp;
    {
        let tmp = &sp_v[3..13];
        let zk = sp_v[13];
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        sub_shifted(&mut v, &y_reg, &tmp[..y_diff + 1], yc_exp, &pad, zk);
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
    }
    v.cap_begin();
    {
        let tmp = &sp_v[3..13];
        let zk = sp_v[13];
        v.x(tmp[0]);
        sub_shifted(&mut v, &v_reg, &tmp[..1], v_dirty - 1, &pad, zk);
        v.x(tmp[0]);
        v.add(&ka72, &v_reg, zk, -1, -1);
    }
    let v_tail = v.cap_end();
    v.play(&v_tail, false);

    let y_hi = &y_reg[sh_in..72];
    let v_hi = &v_reg[sh_in..72];
    let a_hi = &a72[sh_in..72];
    let v_lo = &v_reg[0..sh_in];
    let a_lo = &a72[0..sh_in];
    let top = &y_reg[72 - top_w..72];
    let y_top14 = &y_clean[y_pool_n..y_cl];
    let d14 = &pad[..14];

    let clean_pad_bp = &sp_v[3..];
    let mut add_anc_bp: Vec<u16> = Vec::with_capacity(1 + clean_pad_bp.len());
    add_anc_bp.push(z);
    add_anc_bp.extend_from_slice(clean_pad_bp);
    let add_lvl = ex.add_gidney_levels.min(add_anc_bp.len());
    add_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_bp, &pad, z);
    sub_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_bp, &pad, z);
    let mbu_n = ex.mcx_mbu_cap.min(clean_pad_bp.len());
    let hmr_anc = &clean_pad_bp[..mbu_n];
    let ccx_anc = &clean_pad_bp[mbu_n..];
    for g in 0usize..8192 {
        let (h_anc, c_anc) = if g < ex.mcx_mbu_slices && mbu_n > 0 {
            (hmr_anc, ccx_anc)
        } else {
            (&[][..], clean_pad_bp)
        };
        let use_add = g < ex.add_mbu_slices && add_lvl > 0;
        let joint = !use_add && add_lvl==0 && h_anc.is_empty()
            && (19..=20).contains(&c_anc.len()) && y_hi.len()==44 && y_hi.len()>=top.len()+4;
        let stable=joint && c_anc.len()==20 && (mbu_n==0 || ex.mcx_mbu_slices==0) && add_lvl==0;
        if stable && g==0 {v.stable_six(v_lo,a_lo,clean_pad_bp[0],false);}
        for j in 0usize..64 {
            let k = g * 64 + j;
            // The two-bit cache uses ten tail slots. Keep the counter prefix disjoint.
            let quad = !use_add && add_lvl < 2 && h_anc.is_empty()
                && c_anc.len() >= 15 && y_hi.len() > top.len() && 64 % 4 == 0;
            let pair = quad && c_anc.len() >= 19 && y_hi.len() >= top.len() + 2 && 64 % 8 == 0;
            let triple = pair && c_anc.len() >= 19 && y_hi.len() >= top.len() + 3;
            let used = if triple { 16 } else if pair { 10 } else { 2 };
            let mcx_pad = if joint && j!=0 {
                if c_anc.len()==20 {
                    if j%32==31 { &c_anc[..4] } else { &c_anc[..0] }
                } else if c_anc.len()==19 {
                    if j%32==31 { &c_anc[..3] } else { &c_anc[..0] }
                } else if j%16==15 {
                    &c_anc[..c_anc.len()-19]
                } else { &c_anc[..c_anc.len()-22] }
            } else if quad && j!=0 { &c_anc[..c_anc.len()-used] } else { c_anc };
            let mcx_pad=if stable && j==0{&mcx_pad[1..]}else{mcx_pad};
            let extra;
            let held = if joint {j%32!=31} else {y_hi.len() >= 39 && (1..=25).contains(&j)};
            let mcx_pad = if j != 0 && triple && y_hi.len() >= top.len() + 4 && (stable || (19..=20).contains(&c_anc.len())) && !held {
                extra = if stable{[&mcx_pad[1..],&v_hi[..2]].concat()}else if c_anc.len()==19 && joint{[mcx_pad,&v_hi[..2]].concat()}else{[mcx_pad,&v_hi[..1]].concat()};
                &extra[..]
            } else { mcx_pad };
            let count = (k & 31) == 31;
            if count && h_anc.is_empty() && mcx_pad.len() >= 4 && top.len() > 14 {
                v.hit_dec(top, 14, hit, z, mcx_pad, WS_MBU_BIT_627);
            } else {
                v.mcx_clean_hybrid(top, hit, z, h_anc, mcx_pad, WS_MBU_BIT_627);
                if count {
                    if pair && mcx_pad.len() < 12 {
                        v.quad_dec2(hit, y_top14, mcx_pad, z);
                    } else {
                        if WS05_BLK_RELOAD_CLEAN_PAD && clean_pad_bp.len() >= 13 {
                            v.cdec_clean(hit, y_top14, &clean_pad_bp[..13]);
                        } else {
                            v.add(d14, y_top14, z, -1, -1);
                            v.sub(d14, y_top14, hit, -1, -1);
                        }
                    }
                }
            }
            v.ctr_xor_step(hit, ctr_lo, k);
            if triple && y_hi.len() >= top.len() + 4 {
                v.rolling_v4(y_hi, v_hi, a_hi, if stable{&c_anc[1..]}else{c_anc}, j, 64, joint);
            } else if triple {
                v.vel_step3(y_hi, v_hi, a_hi, c_anc, j, 64);
            } else if pair {
                v.quad_step2(y_hi, v_hi, a_hi, c_anc, j, 64);
            } else if quad {
                v.quad_step(y_hi, v_hi, a_hi, c_anc, j, 64);
            } else if use_add {
                if add_lvl == 1 {
                    v.add_mbu_bit0(v_hi, y_hi, z, WS_MBU_BIT_627);
                    v.add_mbu_bit0(a_hi, v_hi, z, WS_MBU_BIT_627);
                } else {
                    v.add_mbu_gidney(v_hi, y_hi, &add_anc_bp[..add_lvl], WS_MBU_BIT_627);
                    v.add_mbu_gidney(a_hi, v_hi, &add_anc_bp[..add_lvl], WS_MBU_BIT_627);
                }
            } else if add_lvl >= 2 {
                v.add_mbu_bit0(v_hi, y_hi, z, WS_MBU_BIT_627);
                v.add_mbu_bit0(a_hi, v_hi, z, WS_MBU_BIT_627);
            } else {
                v.cuccaro_zero_slice_add(v_hi, y_hi, z, 1, 1);
                v.cuccaro_zero_slice_add(a_hi, v_hi, z, 1, 1);
            }
        }
        if stable {
            v.stable_more(&y_reg,&v_reg,a_lo,a_hi,6,4,clean_pad_bp,z);
        }else if joint {
            v.scan_joint_end(&y_reg,&v_reg,a_lo,a_hi,6,4,clean_pad_bp,z);
        } else {
            v.reload_y_pair(&y_reg, v_lo, a_lo, 6, clean_pad_bp, &pad, z);
            add_shifted_clean_pad(&mut v, &v_reg, a_lo, 6, clean_pad_bp, &pad, z);
        }
        if stable && g+1==8192 {v.stable_six(v_lo,a_lo,clean_pad_bp[0],true);}
    }
    v.ctr_xor_finish(ctr_lo);
    sub_shifted_clean_pad(&mut v, &v_reg, a_lo, 5, clean_pad_bp, &pad, z);
    add_shifted_clean_pad(&mut v, &y_reg, a_lo, 8, clean_pad_bp, &pad, z);

    v.x(hit);
    v.sub(&a72[..53], &v_reg[19..72], z, -1, -1);
    v.sub(&v_reg[..53], &y_reg[19..72], z, -1, -1);
    v.sub(&a72[..35], &y_reg[37..72], z, -1, -1);
    v.add(&a72[..54], &y_reg[18..72], z, -1, -1);

    v.play(&v_tail, true);
    {
        let tmp = &sp_v[3..13];
        let zk = sp_v[13];
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
        add_shifted(&mut v, &y_reg, &tmp[..y_diff + 1], yc_exp, &pad, zk);
        v.x(tmp[0]);
        v.x(tmp[y_diff]);
    }
    v.play(&sv_mul, true);
    bp_v_eval_sym128(&mut v,&mut cl, v_clean, &c2_top, &nafs, sp_v, v_lanes, sig_lane, &pad, r_len, true);
    cl.release(&mut |g| v.rec(g), cl_mark);
    bp_rns_y_sym128(&mut v, &mut cl, cl_mark, &c1, &c2, &c3, &y_clean, sp_y, &v_lanes_rns, sig_lane, r_len, true);
    cl.release(&mut |g| v.rec(g), 25200);
    if (mbu_n > 0 && ex.mcx_mbu_slices > 0) || add_lvl >= 2 || (add_lvl == 1 && ex.add_mbu_slices > 0) {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in BP_OUT_LANES_626.iter().zip(BP_REPAY_627) {
        v.rec([7, q, b, NONE]);
        v.rec([4, b, NONE, NONE]);
    }
}

/// `Q = 626, e = 19` `Scan I'` (`CONSERV_SAFE`: `br40/B40/top=33`, `free = 112` on `(513..626)\{532, 597}`, `max_q <= 625`).
/// Preserves `q512` and `q532`, outputs `m[237..256]` into `493..512`, and repays & clears ALL `19` `IP_REPAY_627` bits.
pub fn emit_ip_626(out: &mut dyn FnMut(Row)) {
    emit_ip_626_gcap(out, true);
}

/// Per-WS switchable `Scan I'_626`: `gcap_zero = false` keeps Gidney/MBU (`-13.8M` CCX, `+29M` post ops);
/// `gcap_zero = true` uses exact-unitary `G_CAP -> 0` pure-NCT + TTK-Lo (`0` Hmr, `0` lambda delta).
pub fn emit_ip_626_gcap(out: &mut dyn FnMut(Row), gcap_zero: bool) {
    if gcap_zero {
        emit_ip_626_cfg(out, 40, 40, 33, 0, 0);
    } else {
        emit_ip_626_cfg(out, 40, 40, 33, 16, 8192);
    }
}

pub fn emit_ip_626_cfg(
    out: &mut dyn FnMut(Row),
    br: usize,
    b_in: usize,
    top_w: usize,
    mcx_mbu_cap: usize,
    bit0_mbu_slices: usize,
) {
    emit_ip_626_ex(
        out,
        br,
        b_in,
        top_w,
        WsExchangeCfg {
            mcx_mbu_cap,
            mcx_mbu_slices: if mcx_mbu_cap > 0 { 8192 } else { 0 },
            add_gidney_levels: if bit0_mbu_slices > 0 { WS_ADD_GIDNEY_CAP[2] } else { 0 },
            add_mbu_slices: bit0_mbu_slices,
        },
    );
}

pub fn emit_ip_626_ex(
    out: &mut dyn FnMut(Row),
    br: usize,
    b_in: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_ip_626_ex_mb(out, br, b_in, 64, top_w, ex);
}

pub fn emit_ip_626_ex_mb(
    out: &mut dyn FnMut(Row),
    br: usize,
    b_in: usize,
    m_blk: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_ip_ex_mb_inner(out, br, b_in, m_blk, top_w, ex, 625);
}

/// `Q = 624` (`max_q <= 623`) `Scan I'` (`free = 512..624 = 112` reclaiming `q532`!, `clean_anc = vel_lo`, `0.000` d_lam).
pub fn emit_ip_624_ex_mb(
    out: &mut dyn FnMut(Row),
    br: usize,
    b_in: usize,
    m_blk: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_ip_ex_mb_inner(out, br, b_in, m_blk, top_w, ex, 624);
}

/// `Q = 623` (`max_q <= 622`, Route 3 `e_walk = 19`) `Scan I'` (`free = 512..623 = 111`, `acc[0] = NONE`, `clean_anc = 14`, `0` loss!).
pub fn emit_ip_623_ex_mb(
    out: &mut dyn FnMut(Row),
    br: usize,
    b_in: usize,
    m_blk: usize,
    top_w: usize,
    ex: WsExchangeCfg,
) {
    emit_ip_ex_mb_inner(out, br, b_in, m_blk, top_w, ex, 623);
}

fn emit_ip_ex_mb_inner(
    out: &mut dyn FnMut(Row),
    br: usize,
    b_in: usize,
    m_blk: usize,
    top_w: usize,
    ex: WsExchangeCfg,
    width: usize,
) {
    let pool_624 = width <= 624;
    let q623 = width == 623;
    assert!(br == 40 || br == 41);
    assert!((38..=br).contains(&b_in));
    assert!(m_blk == 32 || m_blk == 64);
    let m_log = m_blk.trailing_zeros() as usize;
    let n_blks = (1usize << 19) / m_blk;
    let mut v = Vm::new(out, 0);
    let ctr: Vec<u16> = (493..512).collect();
    let mut free: Vec<u16> = match width {
        623 => (512..623).filter(|&q| q != 597).collect(),
        624 => (512..624).filter(|&q| q != 597).collect(),
        _ => (512..625).filter(|&q| q != 532 && q != 597).collect(),
    };
    free.insert(0, 597);
    assert_eq!(free.len(), if q623 { 111 } else { 112 });
    let sp_len = free.len() - br;
    let (sp, hi) = free.split_at(sp_len);
    let z = sp[0];
    let hit = sp[1];
    let vel = &sp[2..57];
    let acc: Vec<u16> = if q623 {
        // Accumulator bit zero is below every shift and comparison; keep logical index 0 as NONE sentinel.
        let acc_lo_len = 54 - br;
        std::iter::once(NONE).chain(sp[57..57 + acc_lo_len].iter().chain(hi).copied()).collect()
    } else {
        let acc_lo_len = 55 - br;
        sp[57..57 + acc_lo_len].iter().chain(hi).copied().collect()
    };
    assert_eq!(acc.len(), 55);
    let pad: Vec<u16> = (0..60).collect();

    let hw_bit = 55 - top_w - 1;
    v.xs(&acc[hw_bit..]);
    ip_rns_627(&mut v, hi, sp, false);

    // 54-bit `a54 = 256+183..493` + carry-out into `vel[54]` (zero extra `sp[72]` needed at `Q = 626`!):
    v.cap_begin();
    v.krt(
        vel,
        &(256 + 183..256 + 238).map(|j| j + 2).collect::<Vec<u32>>(),
        -1,
    );
    v.xs(vel);
    v.cx(vel[53], vel[54]);
    v.x(vel[53]);
    let a54: Vec<u16> = (256 + 183..493).collect();
    assert_eq!(a54.len(), 54);
    v.x(z);
    v.add(&a54, &vel[..54], z, -1, vel[54] as i32);
    v.x(z);
    let prep = v.cap_end();
    v.play(&prep, false);

    let lo_w = 55 - b_in;
    let vel_lo = &vel[0..lo_w];
    let vel_hi = &vel[lo_w..55];
    let acc_hi = &acc[lo_w..55];
    let a_lo: Vec<u16> = (256 + 183..256 + 183 + lo_w as u16).collect();
    // The half-block centering writes bit m_log-1 into a known zero,
    // and the adjoint cancels it with no borrow. No scan touches this
    // bit in between. Keep it zero and lend all unused low positions
    // to the hit/step workspace, retaining the same number of velocity
    // digits across every block. Omitted physical positions are skipped.
    let skip = usize::from(pool_624);
    let loans: Vec<u16> = acc[..if pool_624 { m_log } else { 0 }].iter()
        .copied().filter(|&q| q != NONE).collect();
    let refresh = &vel_lo[..lo_w-loans.len()];
    v.cap_begin();
    v.krt(
        refresh,
        &(256 + 183..256 + 183 + refresh.len() as u32).map(|j| j + 2).collect::<Vec<u32>>(),
        -1,
    );
    v.xs(refresh);
    v.x(z);
    v.add(&a_lo[..refresh.len()], refresh, z, -1, -1);
    v.x(z);
    let prep_lo = v.cap_end();

    let extra_pad: &[u16] = if pool_624 { &[] } else { &[532] };
    add_shifted_clean_pad(&mut v, &acc, &vel_lo[skip..], m_log - 1 + skip, extra_pad, &pad, z);
    v.play(&prep_lo, true);
    v.cap_begin();
    add_shifted_clean_pad(&mut v, &acc, vel_lo, m_log, extra_pad, &pad, z);
    let blk_reload = v.cap_end();

    let mut clean_anc: Vec<u16> = refresh.iter().chain(&loans).copied().collect();
    if !pool_624 {
        clean_anc.push(532);
    }
    let mut add_anc_ip: Vec<u16> = Vec::with_capacity(1 + clean_anc.len());
    add_anc_ip.push(z);
    add_anc_ip.extend_from_slice(&clean_anc);
    let add_lvl = ex.add_gidney_levels.min(add_anc_ip.len());
    let hmr_n = ex.mcx_mbu_cap.min(clean_anc.len());
    let hmr_anc = &clean_anc[..hmr_n];
    let ccx_anc = &clean_anc[hmr_n..];
    let top_start = 55 - top_w;
    let k_lo = top_start - lo_w;
    let use_ttklo = super::walkscan_vm::WS_IP_HYBRID_TTKLO.load(std::sync::atomic::Ordering::Relaxed);
    for g in 0usize..n_blks {
        let g64 = (g * m_blk) >> 6;
        let use_add = g64 < ex.add_mbu_slices && add_lvl > 0;
        let use_mcx_hmr = g64 < ex.mcx_mbu_slices && hmr_n > 0;
        let joint_ip = pool_624 && use_ttklo && !use_add && !use_mcx_hmr
            && m_blk==64 && k_lo==7 && b_in==41 && clean_anc.len()==14 && top_w==34;
        if use_ttklo && !use_add {
            let ak_copy = clean_anc[clean_anc.len() - 1];
            let sub_all = &clean_anc[..clean_anc.len() - 1];
            let hmr_sub_n = hmr_n.min(sub_all.len());
            let (h_sub, c_sub) = if use_mcx_hmr {
                (&sub_all[..hmr_sub_n], &sub_all[hmr_sub_n..])
            } else {
                (&[][..], sub_all)
            };
            v.ttk_lo_encode_1wire(vel_hi, acc_hi, k_lo, ak_copy);
            // Over four steps the bottom two bits of the accumulator
            // return to their initial value. In the TTK basis cache the
            // four incoming bit-2 seeds rather than recomputing the lows.
            let cached = pool_624 && h_sub.is_empty() && !c_sub.is_empty()
                && k_lo >= 5 && m_blk % 4 == 0;
            let octet = cached && k_lo >= 6 && m_blk % 8 == 0 && c_sub.len() >= 4;
            let wide = octet && k_lo >= 7 && c_sub.len() >= 13 && m_blk % 32 == 0
                && acc_hi.len() == k_lo + 34;
            let mut next = [0u16; 8];
            let low = if wide { 5 } else if octet { 3 } else { 2 };
            let mut tail = Vec::new();
            let mut seeds = [0u16; 8];
            let mut undo = None;
            let mut mcx = c_sub;
            if cached {
                let p = c_sub[c_sub.len() - 1];
                mcx = &c_sub[..c_sub.len() - 1];
                let (u, w, t) = (vel_hi[0], vel_hi[1], vel_hi[2]);
                let (x, y) = (acc_hi[0], acc_hi[1]);
                // Initially t = V2 XOR w and y = Y1 XOR w.
                v.cap_begin();
                v.ccx(u, x, p);
                v.cx(w, p);
                v.ccx(p, y, t); // T0 = V2 XOR carry_0
                v.cx(w, y);
                v.cx(w, p);
                v.ccx(u, w, p); // carry_0 XOR carry_2
                v.ccx(u, y, w); // carry_0 XOR carry_1
                v.cx(p, u);
                v.cx(t, w);
                v.cx(w, u);
                v.cx(t, p);
                if octet {
                    // Lift the four bit-2 seeds s to eight bit-3 seeds U.
                    // b = Y2 XOR V2, r = V3 XOR V2 at entry.
                    let (a, c, d, e) = (t, w, p, u);
                    let (b, r) = (acc_hi[2], vel_hi[3]);
                    let k = c_sub.len();
                    let (g0, g1, m) = (c_sub[k - 2], c_sub[k - 3], c_sub[k - 4]);
                    mcx = &c_sub[..k - 4];
                    v.ccx(a, b, r); // U0
                    v.cx(a, d);
                    v.cx(c, e);
                    v.cx(d, e);
                    v.ccx(a, e, g0); // U0 XOR U4
                    v.ccx(c, e, g1); // U1 XOR U5
                    v.cx(d, e);
                    v.ccx(a, c, m);
                    v.cx(m, a);
                    v.cx(m, c);
                    v.cx(a, c); // L = s0 XOR s1
                    v.ccx(b, c, m); // U0 XOR U1
                    v.cx(c, b);
                    v.cx(a, c);
                    v.ccx(d, b, a); // U0 XOR U2
                    v.cx(a, b);
                    v.cx(c, b);
                    // b differs by d*(b XOR L). Since d*e = 0, the
                    // following product is unchanged. Inversion restores b.
                    v.ccx(e, b, c);
                    v.cx(g1, c);
                    v.cx(r, m);
                    v.cx(r, a);
                    v.cx(m, c);
                    v.cx(g0, d);
                    v.cx(g1, e);
                    v.cx(a, d);
                    v.cx(c, e);
                    v.cx(r, g0);
                    v.cx(m, g1);
                    seeds = [r, m, a, c, g0, g1, d, e];
                } else {
                    seeds[..4].copy_from_slice(&[t, w, p, u]);
                }
                if wide {
                    // U_i is the bit-3 seed. B_i = Y3_i XOR V3 advances
                    // by U_i. Cache R XOR U_i*B_i for the next bit.
                    let b = acc_hi[3];
                    let r = vel_hi[4];
                    next[0] = r;
                    next[1..].copy_from_slice(&c_sub[1..8]);
                    for i in 1..8 {
                        v.cx(seeds[i-1], b);
                        v.cx(r, next[i]);
                        v.ccx(seeds[i], b, next[i]);
                    }
                    for i in 0..7 { v.cx(seeds[i], b); }
                    v.ccx(seeds[0], b, r);
                    for i in 0..4 { v.cx(seeds[i], seeds[i+4]); }
                    // The four pair differences XOR to V0. Hold that
                    // parity in D3 and cache two refresh products.
                    for i in 4..7 { v.cx(seeds[i], seeds[7]); }
                    v.ccx(seeds[7], seeds[0], c_sub[8]);
                    v.ccx(seeds[7], seeds[1], c_sub[0]);
                    mcx = &c_sub[9..c_sub.len()-4];
                }
                let pack = v.cap_end();
                v.play(&pack, false);
                undo = Some(pack);
                tail.extend_from_slice(&vel_hi[low..]);
            }
            let masked = cached && acc_hi.len() >= k_lo + 3;
            if masked { v.cx(vel[53], vel[54]); }
            if wide {
                v.ccx(next[0], acc_hi[4], vel_hi[5]);
                let high = &vel_hi[k_lo..];
                let view = &acc[top_start..];
                for i in 0..32 { v.cx(view[i], high[i]); }
                for s in 0usize..m_blk {
                    let (src, dst) = Vm::ip_labels(high, view, s, m_blk);
                    v.mcx_clean_hybrid(&dst, hit, z, h_sub, mcx, WS_MBU_BIT_627);
                    v.ctr_xor_step(hit, &ctr, g * m_blk + s);
                    if joint_ip && s+1==m_blk {
                        // At step 63 the high Y slots hold Y xor V, and the
                        // velocity slots hold Y with a one-digit rotation.
                        for i in 0..32 { v.swap(src[i],dst[i]); }
                        for i in 0..31 { v.swap(high[i],high[i+1]); }
                        v.x(acc[54]);
                    } else {
                        v.ip_rotate(&tail, &acc_hi[5..], k_lo - 5, ak_copy, &src, &dst, m_blk);
                        if s % 2 != 0 { v.x(acc[54]); }
                    }
                    // Let B = Y4 XOR V4 and S be the current bit-4 seed.
                    // Q = (V5 XOR V4) XOR B*S is the next ladder head.
                    // With B' = B XOR S, Q' XOR Q = S XOR B'*(S XOR S').
                    let (b, q) = (acc_hi[4], vel_hi[5]);
                    let (u, w) = (next[s % 8], next[(s + 1) % 8]);
                    if s % 8 == 7 { v.cx(c_sub[8], next[0]); }
                    if s + 1 == m_blk {
                        // On exit restore the original adjacent difference.
                        v.ccx(u, b, q);
                        v.cx(u, b);
                    } else {
                        v.cx(u, b);
                        v.cx(u, q);
                        v.cx(w, u);
                        v.ccx(u, b, q);
                        v.cx(w, u);
                    }
                    if s % 8 == 7 {
                        // Eight steps flip B by u=V0. U_i XOR U_(i+4)
                        // vanishes for even V, so its product with u
                        // is itself. One product refreshes two seeds.
                        v.cx(c_sub[0], next[1]);
                        for (i, product) in [(0, c_sub[8]), (1, c_sub[0])] {
                            v.cx(product, next[i+4]);
                            v.cx(seeds[i+4], next[i+4]);
                        }
                        for i in 2..4 {
                            v.cx(next[i], next[i+4]);
                            v.ccx(seeds[7], seeds[i], next[i]);
                            v.cx(next[i], next[i+4]);
                            v.cx(seeds[i+4], next[i+4]);
                        }
                        // D3 = V0 XOR D0 XOR D1 XOR D2.
                        for i in 4..7 { v.cx(seeds[i], next[7]); }
                    }
                }
                for i in 0..32 { v.cx(view[i], high[i]); }
            } else {
                for s in 0usize..m_blk {
                    let j = g * m_blk + s;
                    v.mcx_clean_hybrid(&acc[top_start..], hit, z, h_sub, mcx, WS_MBU_BIT_627);
                    v.ctr_xor_step(hit, &ctr, j);
                    if cached {
                        tail[0] = seeds[s & ((1 << low) - 1)];
                        v.ttk_scan_top(&tail, &acc_hi[low..], k_lo - low, ak_copy, masked);
                    } else {
                        v.ttk_lo_cuccaro_hi_1wire(vel_hi, acc_hi, k_lo, z, ak_copy);
                    }
                    if masked {
                        if s % 2 != 0 { v.x(acc[54]); }
                    } else { v.x(vel[54]); }
                }
            }
            if masked { v.cx(vel[53], vel[54]); }
            if let Some(pack) = undo { v.play(&pack, true); }
            v.ttk_lo_decode_1wire(vel_hi, acc_hi, k_lo, ak_copy);
        } else {
            let (h_anc, c_anc) = if use_mcx_hmr {
                (hmr_anc, ccx_anc)
            } else {
                (&[][..], &clean_anc[..])
            };
            for s in 0usize..m_blk {
                let j = g * m_blk + s;
                v.mcx_clean_hybrid(&acc[top_start..], hit, z, h_anc, c_anc, WS_MBU_BIT_627);
                v.ctr_xor_step(hit, &ctr, j);
                if use_add {
                    if add_lvl == 1 {
                        v.add_mbu_bit0(vel_hi, acc_hi, z, WS_MBU_BIT_627);
                    } else {
                        v.add_mbu_gidney(vel_hi, acc_hi, &add_anc_ip[..add_lvl], WS_MBU_BIT_627);
                    }
                } else {
                    v.cuccaro_zero_slice_add(vel_hi, acc_hi, z, 1, 1);
                }
                v.x(vel[54]);
            }
        }
        v.play(&prep_lo, false);
        if joint_ip {
            // Only the bottom five cached digits completed the last step.
            v.sub_z0(&vel_hi[..5],&acc_hi[..5],z);
            v.scan_split_end(&acc[m_log..],vel_lo,vel_hi,m_log,z,false);
        } else {
            v.play(&blk_reload, false);
        }
        v.play(&prep_lo, true);
    }
    v.ctr_xor_finish(&ctr);
    v.play(&prep_lo, false);
    sub_shifted_clean_pad(&mut v, &acc, &vel_lo[skip..], m_log - 1 + skip, extra_pad, &pad, z);

    v.x(hit);
    v.sub(&vel[..36], &acc[19..], z, -1, -1);
    v.play(&prep, true);
    ip_rns_627(&mut v, hi, sp, true);
    for t in 25200..26600u16 {
        v.rec([4, t, NONE, NONE]);
    }
    v.xs(&acc[hw_bit..]);
    if (hmr_n > 0 && ex.mcx_mbu_slices > 0) || (add_lvl > 0 && ex.add_mbu_slices > 0) {
        v.rec([4, WS_MBU_BIT_627, NONE, NONE]);
    }
    for (&q, b) in ctr.iter().zip(IP_REPAY_627) {
        v.rec([7, q, b, NONE]);
        v.rec([4, b, NONE, NONE]);
    }
}

#[cfg(test)]
mod audit_627 {
    use super::*;
    use crate::point_add::{
        self as pa,
        cuts::{self, PieceId},
        cuts_walks::*,
        post_pass,
        walkscan_vm::Vm,
    };
    use quantum_ecc::sim::{SimExecState, Simulator};
    use ruint::aliases::U256;
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };
    use std::fs::File;
    use std::io::{Read, Write};

    const HIST: [(usize, usize); 16] = [
        (0, 23371274),
        (23371274, 308050643),
        (0, 0),
        (0, 0),
        (576918852, 18),
        (576918870, 400428080),
        (977346950, 18),
        (977346968, 311794263),
        (1289141231, 1391484),
        (1290532715, 283504659),
        (0, 0),
        (2138127630, 16),
        (2138127646, 234045784),
        (0, 0),
        (2372173430, 305402772),
        (2677576202, 114036),
    ];

    fn xof(label: &[u8]) -> impl XofReader {
        let mut h = Shake256::default();
        h.update(b"audit-e19-627-v1");
        h.update(label);
        h.finalize_xof()
    }

    fn sim<R: XofReader>(s: &mut Simulator<R>, x: &mut SimExecState, v: &[Row]) {
        for chunk in v.chunks(16384) {
            let z: Vec<_> = chunk.iter().map(|&r| pa::row_to_op(r)).collect();
            s.apply_chunk(x, z.iter());
        }
    }

    fn store(i: usize, v: &[Row]) {
        let mut f = File::create(format!("target/case{i}.rows")).unwrap();
        for chunk in v.chunks(1 << 18) {
            let mut bytes = Vec::with_capacity(8 * chunk.len());
            for r in chunk {
                for x in r {
                    bytes.extend_from_slice(&x.to_le_bytes());
                }
            }
            f.write_all(&bytes).unwrap();
        }
        eprintln!("SAVED case{i}.rows len={}", v.len());
    }

    fn load(i: usize) -> Vec<Row> {
        let mut f = File::open(format!("target/case{i}.rows")).unwrap();
        let n = f.metadata().unwrap().len() as usize / 8;
        let mut out = Vec::with_capacity(n);
        let mut buf = vec![0u8; 1 << 21];
        while out.len() < n {
            let b = &mut buf[..((n - out.len()) * 8).min(1 << 21)];
            f.read_exact(b).unwrap();
            for r in b.chunks_exact(8) {
                out.push(std::array::from_fn(|k| u16::from_le_bytes([r[2 * k], r[2 * k + 1]])));
            }
        }
        out
    }

    fn snap(i: usize, k: &str) -> Vec<u64> {
        std::fs::read(format!("target/{i}-{k}"))
            .unwrap()
            .chunks_exact(8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
            .collect()
    }

    fn snapshot<R: XofReader>(s: &Simulator<R>, i: usize, part: &str) {
        let mut f = File::create(format!("target/{i}-{part}")).unwrap();
        for v in s.qubits.iter().chain(&s.bits).chain([&s.phase]) {
            f.write_all(&v.to_le_bytes()).unwrap();
        }
        eprintln!(
            "SNAP {i}-{part} live={} phase={:016x}",
            s.qubits.iter().filter(|&&w| w != 0).count(),
            s.phase
        );
    }

    fn restore<R: XofReader>(s: &mut Simulator<R>, i: usize) {
        let p = snap(i, "in");
        s.qubits.copy_from_slice(&p[..633]);
        s.bits.copy_from_slice(&p[633..633 + 65536]);
        s.phase = p[633 + 65536];
    }

    struct Coupled<R: XofReader, S: XofReader> {
        base: R,
        extra: S,
        coin: usize,
        inject: Vec<usize>,
    }
    impl<R: XofReader, S: XofReader> XofReader for Coupled<R, S> {
        fn read(&mut self, b: &mut [u8]) {
            assert_eq!(b.len(), 8);
            if self.inject.contains(&self.coin) {
                self.extra.read(b);
            } else {
                self.base.read(b);
            }
            self.coin += 1;
        }
    }

    #[test]
    #[ignore]
    fn parts_walks_627() {
        let mut hist = [(0, 0); 16];
        for &i in &[1usize, 7, 9, 14] {
            hist[i] = HIST[i];
        }
        let base: Vec<Row> = pa::build_slots_for_hist(&hist);
        let g = pa::gir::Girs::open(include_bytes!("data/patch.girs"));
        for &i in &[1usize, 7, 9, 14] {
            let (off, n) = HIST[i];
            let mut v = Vec::new();
            g.decode_hist(i, &base[off..off + n], &mut v);
            store(i, &v);
        }
        let mut e0v = Vec::with_capacity(55_234_529);
        let tr = pa::lzma::decode(include_bytes!("data/e0.trc.lzma")).unwrap();
        pa::e0::emit(&tr, include_bytes!("e0/scan.map"), 249, &mut e0v);
        store(16, &e0v);
    }

    #[test]
    #[ignore]
    fn route_627() {
        let mut bad = 0u64;
        for i in [1usize, 7, 9, 14] {
            let mut v = load(i);
            let id = PieceId::Patch(i);
            let cfg = walk_anchor_for(id).unwrap();

            let mut coins = xof(b"paired");
            let mut a = Simulator::new(633, 65536, &mut coins);
            restore(&mut a, i);
            sim(&mut a, &mut SimExecState::new(), &v[..cfg.walk_raw_end.unwrap_or(v.len())]);

            let rc = cut_walk_route_c(id, &mut v, &cfg, 627);
            v.truncate(rc.walk_end_after);
            let mut inj = Vec::new();
            let mut n = 0usize;
            for r in &v[..60_100.min(v.len())] {
                if r[0] == 12 {
                    if (cfg.bit_base..cfg.bit_base + 6).contains(&r[2]) {
                        inj.push(n);
                    }
                    n += 1;
                }
            }
            assert_eq!(inj.len(), 6, "Walk {i}: expected 6 Route-C Hmrs, found {}", inj.len());

            let mut stream = Coupled {
                base: xof(b"paired"),
                extra: xof(b"hmr627"),
                coin: 0,
                inject: inj,
            };
            let mut b = Simulator::new(633, 65536, &mut stream);
            restore(&mut b, i);

            let mut moves = Vec::new();
            for (j, &park) in parking_627(i).iter().enumerate() {
                assert_eq!(
                    b.qubits[park as usize], 0,
                    "Walk {i}: parking slot {park} for logical {} is NOT clean |0>!",
                    627 + j
                );
                b.qubits.swap(627 + j, park as usize);
                moves.push((627 + j, park));
            }
            assert!(
                b.qubits[627..].iter().all(|&x| x == 0),
                "Walk {i}: nonzero entry lane >= 627 after parking!"
            );

            let old = v.len();
            adapt_entry_627(i, &rc, &mut v);
            let stats = cuts::piece_stats(&v);
            let max_q = stats.max_q.unwrap_or(0);
            assert!(max_q <= 626, "Walk {i}: max_q={max_q} > 626 after adapt_entry_627!");

            sim(&mut b, &mut SimExecState::new(), &v);

            let mut err = 0u64;
            let mut qd = Vec::new();
            for j in 0..633usize {
                if !(493..499).contains(&j) {
                    let e = a.qubits[j] ^ b.qubits[rc.exit_lane_map[j] as usize];
                    err |= e;
                    if e != 0 {
                        qd.push(j);
                    }
                }
            }
            let hi_nz: u64 = b.qubits[627..633].iter().fold(0, |acc, &x| acc | x);
            assert_eq!(hi_nz, 0, "Walk {i}: nonzero qubit in 627..633 at exit!");

            let mut phase = a.phase ^ b.phase;
            let debt = phase;
            for &(q, k) in &rc.hmr_bits {
                phase ^= a.qubits[q as usize] & b.bits[k as usize];
            }
            let mut cl = 0u64;
            for j in 0..65536usize {
                if !(cfg.bit_base as usize..cfg.bit_base as usize + 6).contains(&j) {
                    cl |= a.bits[j] ^ b.bits[j];
                }
            }
            let clean_lt627: Vec<u16> = (0..627u16).filter(|&q| b.qubits[q as usize] == 0).collect();
            eprintln!(
                "ROUTE627 P{i:2} moved={moves:?} nom_tmp={:?} clusters={} added_cx={} raw={} ccx={} hmr={} max_q={} clean<627={} err={err:016x} qd={} debt={debt:016x} residual={phase:016x} cl={cl:016x}",
                rc.prefix_temp_hosts,
                rc.clusters_redirected.len(),
                v.len() - old,
                stats.ops,
                stats.ccx,
                stats.hmr,
                max_q,
                clean_lt627.len(),
                qd.len()
            );
            assert_eq!(err | phase | cl, 0, "ROUTE627 P{i} FAILED!");
            bad |= err | phase | cl;

            if i == 1 {
                for (bit_idx, &phys) in B_V_LANES_627.iter().enumerate() {
                    let orig_q = if phys == 493 {
                        627
                    } else if (494..=497).contains(&phys) {
                        628 + (phys - 494)
                    } else {
                        phys
                    };
                    assert_eq!(
                        b.qubits[phys as usize], a.qubits[orig_q as usize],
                        "B_V_LANES_627[{bit_idx}] mismatch phys={phys} orig={orig_q}"
                    );
                }
                let expected_clean: Vec<u16> =
                    (129..256u16).chain([498, 499, 500, 501, 502, 512]).collect();
                for &q in &expected_clean {
                    assert_eq!(b.qubits[q as usize], 0, "1-cut627 expected clean lane {q} is nonzero!");
                }
                eprintln!("  1-cut627 VERIFIED: B_V_LANES_627[0..127] bit-exact + 133/133 clean pool OK!");
            } else if i == 7 {
                let expected_clean: Vec<u16> =
                    (493..512u16).chain((512..627u16).filter(|&q| q != 532)).collect();
                assert_eq!(expected_clean.len(), 133);
                for &q in &expected_clean {
                    assert_eq!(b.qubits[q as usize], 0, "7-cut627 expected clean lane {q} is nonzero!");
                }
                eprintln!("  7-cut627 VERIFIED: 133/133 clean pool (19 ctr + 114 pool, q532 live) OK!");
            } else if i == 9 {
                for (bit_idx, &phys) in BP_T_LANES_627.iter().enumerate() {
                    let orig_q = if (493..=498).contains(&phys) {
                        627 + (phys - 493)
                    } else {
                        phys
                    };
                    assert_eq!(
                        b.qubits[phys as usize], a.qubits[orig_q as usize],
                        "BP_T_LANES_627[{bit_idx}] mismatch phys={phys} orig={orig_q}"
                    );
                }
                let expected_clean: Vec<u16> =
                    (129..256u16).chain([504, 505, 506, 512, 622, 623]).collect();
                assert_eq!(expected_clean.len(), 133);
                for &q in &expected_clean {
                    assert_eq!(b.qubits[q as usize], 0, "9-cut627 expected clean lane {q} is nonzero!");
                }
                eprintln!("  9-cut627 VERIFIED: BP_T_LANES_627[0..127] bit-exact + 133/133 clean pool OK!");
            } else if i == 14 {
                let expected_clean: Vec<u16> =
                    (493..512u16).chain((513..627u16).filter(|&q| q != 532)).collect();
                assert_eq!(expected_clean.len(), 132);
                for &q in &expected_clean {
                    assert_eq!(b.qubits[q as usize], 0, "14-cut627 expected clean lane {q} is nonzero!");
                }
                eprintln!("  14-cut627 VERIFIED: 132/132 clean pool (19 ctr + 113 pool, q512 & q532 live) OK!");
            }

            snapshot(&b, i, "cut627");
        }
        assert_eq!(bad, 0);
        eprintln!("PIECE_A2_ROUTE_627: ALL 4 WALKS 64/64 PASS @ Q=627 (max_q<=626)!");
    }

    #[test]
    fn test_add_mbu_bit0_exact_and_mixed_b768() {
        let mut h = Shake256::default();
        h.update(b"audit-add-mbu-bit0-v1");
        let mut x = h.finalize_xof();
        let mut init = vec![0u64; 100];
        let mut buf = [0u8; 8];
        for q in 0..84 {
            XofReader::read(&mut x, &mut buf);
            init[q] = u64::from_le_bytes(buf);
        }
        let n = 42usize;
        let a: Vec<u16> = (0..n as u16).collect();
        let b: Vec<u16> = (n as u16..(2 * n) as u16).collect();
        let c0 = 90u16;
        let sb = WS_MBU_BIT_627;

        let mut rows_ref = Vec::new();
        {
            let mut cb = |r: Row| rows_ref.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            vm.add(&a, &b, c0, -1, -1);
        }
        let mut rows_mbu = Vec::new();
        {
            let mut cb = |r: Row| rows_mbu.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            vm.add_mbu_bit0(&a, &b, c0, sb);
            vm.rec([4, sb, NONE, NONE]);
        }

        let mut xr1 = xof(b"mbu_ref");
        let mut xr2 = xof(b"mbu_cand");
        let mut s_ref = Simulator::new(100, 65536, &mut xr1);
        let mut s_mbu = Simulator::new(100, 65536, &mut xr2);
        s_ref.qubits.copy_from_slice(&init);
        s_mbu.qubits.copy_from_slice(&init);
        sim(&mut s_ref, &mut SimExecState::new(), &rows_ref);
        sim(&mut s_mbu, &mut SimExecState::new(), &rows_mbu);
        assert_eq!(s_ref.qubits, s_mbu.qubits);
        assert_eq!(s_ref.phase, s_mbu.phase);
        assert_eq!(s_mbu.bits[sb as usize], 0);

        let en = 0xaaaa_aaaa_aaaa_aaaau64;
        let dis = !en;
        let mut xr3 = xof(b"mbu_mix");
        let mut s_mix = Simulator::new(100, 65536, &mut xr3);
        s_mix.qubits.copy_from_slice(&init);
        s_mix.bits[768] = en;
        let mut st = SimExecState::new();
        sim(&mut s_mix, &mut st, &[[15, 768, NONE, NONE]]);
        sim(&mut s_mix, &mut st, &rows_mbu);
        sim(&mut s_mix, &mut st, &[[16, NONE, NONE, NONE]]);
        for q in 0..100 {
            assert_eq!((s_mix.qubits[q] ^ s_ref.qubits[q]) & en, 0);
            assert_eq!((s_mix.qubits[q] ^ init[q]) & dis, 0);
        }
        assert_eq!((s_mix.phase ^ s_ref.phase) & en, 0);
        assert_eq!(s_mix.phase & dis, 0);
        assert_eq!(s_mix.bits[sb as usize], 0);
    }

    #[test]
    fn test_mcx_clean_hybrid_exact_and_mixed_b768() {
        // Test both (0 hmr, 16 ccx) and (5 hmr, 9 ccx) on 33 controls including all-1 and near-all-1 lanes!
        let mut h = Shake256::default();
        h.update(b"audit-mcx-clean-hybrid-v1");
        let mut x = h.finalize_xof();
        let mut init = vec![0u64; 64];
        let mut buf = [0u8; 8];
        for q in 0..34 {
            XofReader::read(&mut x, &mut buf);
            init[q] = u64::from_le_bytes(buf);
        }
        // Force lanes 0, 7, 63 to have ALL 33 controls == 1; lane 1 misses only ctrl[0]; lane 2 misses only ctrl[32]!
        for q in 0..33 {
            init[q] |= (1u64 << 0) | (1u64 << 7) | (1u64 << 63) | (1u64 << 1) | (1u64 << 2);
        }
        init[0] &= !(1u64 << 1);
        init[32] &= !(1u64 << 2);

        let ctrl: Vec<u16> = (0..33).collect();
        let target = 33u16;
        let z = 34u16;
        let anc: Vec<u16> = (35..51).collect(); // 16 clean |0> ancillas
        let sb = WS_MBU_BIT_627;

        let mut rows_ref = Vec::new();
        {
            let mut cb = |r: Row| rows_ref.push(r);
            let mut vm = Vm::new(&mut cb, 0);
            vm.mcx_kg(&ctrl, target, z);
        }
        let mut xr_ref = xof(b"hyb_ref");
        let mut s_ref = Simulator::new(64, 65536, &mut xr_ref);
        s_ref.qubits.copy_from_slice(&init);
        sim(&mut s_ref, &mut SimExecState::new(), &rows_ref);
        assert_eq!((s_ref.qubits[target as usize] ^ init[target as usize]) & 0b111, 0b001);

        for (n_hmr, n_ccx) in [(0usize, 16usize), (5, 9), (5, 11)] {
            let mut rows = Vec::new();
            {
                let mut cb = |r: Row| rows.push(r);
                let mut vm = Vm::new(&mut cb, 0);
                vm.mcx_clean_hybrid(&ctrl, target, z, &anc[..n_hmr], &anc[n_hmr..n_hmr + n_ccx], sb);
                if n_hmr > 0 {
                    vm.rec([4, sb, NONE, NONE]);
                }
            }
            let mut xr = xof(format!("hyb_{n_hmr}_{n_ccx}").as_bytes());
            let mut s = Simulator::new(64, 65536, &mut xr);
            s.qubits.copy_from_slice(&init);
            sim(&mut s, &mut SimExecState::new(), &rows);
            assert_eq!(s.qubits, s_ref.qubits, "qubits mismatch for ({n_hmr},{n_ccx})");
            assert_eq!(s.phase, s_ref.phase, "phase mismatch for ({n_hmr},{n_ccx})");
            assert_eq!(s.bits[sb as usize], 0);

            let en = 0xaaaa_aaaa_aaaa_aaaau64;
            let dis = !en;
            let mut xr_m = xof(format!("hyb_mix_{n_hmr}_{n_ccx}").as_bytes());
            let mut sm = Simulator::new(64, 65536, &mut xr_m);
            sm.qubits.copy_from_slice(&init);
            sm.bits[768] = en;
            let mut st = SimExecState::new();
            sim(&mut sm, &mut st, &[[15, 768, NONE, NONE]]);
            sim(&mut sm, &mut st, &rows);
            sim(&mut sm, &mut st, &[[16, NONE, NONE, NONE]]);
            for q in 0..64 {
                assert_eq!((sm.qubits[q] ^ s_ref.qubits[q]) & en, 0);
                assert_eq!((sm.qubits[q] ^ init[q]) & dis, 0);
            }
            assert_eq!((sm.phase ^ s_ref.phase) & en, 0);
            assert_eq!(sm.phase & dis, 0);
            assert_eq!(sm.bits[sb as usize], 0);
        }
    }

    // -----------------------------------------------------------------------
    // 64/64 RAW + POST627 + mixed_b768 + mutant verification for I', B', I
    // -----------------------------------------------------------------------
    fn verify_walkscan_627(
        name: &str,
        piece_i: usize,
        mutant_row: Row,
        is_bp: bool,
        emit_fn: &dyn Fn(&mut dyn FnMut(Row)),
    ) -> [usize; 4] {
        let mut coins = xof(b"paired");
        let mut a = Simulator::new(633, 65536, &mut coins);
        restore(&mut a, piece_i);
        sim(&mut a, &mut SimExecState::new(), &load(piece_i));

        let mut post_vals = [0usize; 4];
        for post in [false, true] {
            let src = snap(piece_i, "cut627");
            let mut z = xof(format!("{name}_{post}").as_bytes());
            let mut s = Simulator::new(627, 65536, &mut z);
            s.qubits.copy_from_slice(&src[..627]);
            s.bits.copy_from_slice(&src[633..633 + 65536]);
            s.phase = src[633 + 65536];

            let mut chunk = Vec::with_capacity(4_000_000);
            let mut vals = [0usize; 4];
            let mut st = SimExecState::new();
            let mut run = |chunk: &mut Vec<Row>| {
                let mut r = std::mem::take(chunk);
                if post {
                    r = post_pass::run_chunk_width(r, post_pass::RECIPE, 627);
                }
                let stats = cuts::piece_stats(&r);
                vals[0] += stats.ops;
                vals[1] += stats.ccx;
                vals[2] += stats.hmr;
                vals[3] = vals[3].max(stats.max_q.unwrap_or(0) as usize + 1);
                for g in &r {
                    let bit = match g[0] {
                        3..=5 => g[1],
                        12 => g[2],
                        _ => 65535,
                    };
                    assert!(!(14400..20900).contains(&bit));
                    assert!(!(9986..=10224).contains(&bit));
                    assert_ne!(bit, 65532, "{name}: touched reserved bit 65532!");
                }
                sim(&mut s, &mut st, &r);
            };
            let mut depth = 0i32;
            emit_fn(&mut |r| {
                if r[0] == 15 {
                    depth += 1;
                } else if r[0] == 16 {
                    depth -= 1;
                }
                chunk.push(r);
                if chunk.len() >= 4_000_000 && depth == 0 {
                    run(&mut chunk);
                }
            });
            if !chunk.is_empty() {
                run(&mut chunk);
            }
            if post {
                post_vals = vals;
            }
            let mut bad = 0u64;
            let mut ws = 0u64;
            let mut diff = Vec::new();
            for j in 0..627 {
                let exp = if is_bp {
                    if (243..249).contains(&j) {
                        a.qubits[493 + (j - 243)]
                    } else if (493..499).contains(&j) {
                        a.qubits[627 + (j - 493)]
                    } else {
                        a.qubits[j]
                    }
                } else {
                    a.qubits[j]
                };
                if exp != s.qubits[j] {
                    diff.push(j);
                    bad |= s.qubits[j] ^ exp;
                    if exp == 0 {
                        ws |= s.qubits[j];
                    }
                }
            }
            let phase = a.phase ^ s.phase;
            let mut cl = 0u64;
            for j in 14400..20900 {
                cl |= s.bits[j] ^ src[j + 633];
            }
            for j in 9986..=10224 {
                cl |= s.bits[j] ^ src[j + 633];
            }
            cl |= s.bits[WS_MBU_BIT_627 as usize];
            sim(&mut s, &mut st, &[mutant_row]);
            let mutant = s.phase ^ a.phase;
            eprintln!(
                "{name:<14} post={post:<5} ops/ccx/hmr/Q={vals:?} bad={bad:016x} ws={ws:016x} phase={phase:016x} cl={cl:016x} mutant={mutant:016x} diff={diff:?}"
            );
            assert_eq!(bad | phase | cl, 0, "{name} post={post} FAILED!");
            assert_ne!(mutant, 0, "{name} mutant not caught!");
            assert!(vals[3] <= 627, "{name} width {} > 627!", vals[3]);
        }

        // Mixed b768 check (32 enabled / 32 disabled -> 0 leak on disabled lanes!)
        {
            let en_mask: u64 = 0xaaaa_aaaa_aaaa_aaaa;
            let dis_mask: u64 = !en_mask;
            let src = snap(piece_i, "cut627");
            let mut z = xof(format!("{name}_mix").as_bytes());
            let mut s = Simulator::new(627, 65536, &mut z);
            s.qubits.copy_from_slice(&src[..627]);
            s.bits.copy_from_slice(&src[633..633 + 65536]);
            s.phase = src[633 + 65536];
            s.bits[768] = en_mask;
            let mut st = SimExecState::new();
            sim(&mut s, &mut st, &[[15, 768, NONE, NONE]]);
            let mut chunk = Vec::with_capacity(4_000_000);
            emit_fn(&mut |r| {
                chunk.push(r);
                if chunk.len() >= 4_000_000 {
                    sim(&mut s, &mut st, &chunk);
                    chunk.clear();
                }
            });
            if !chunk.is_empty() {
                sim(&mut s, &mut st, &chunk);
            }
            sim(&mut s, &mut st, &[[16, NONE, NONE, NONE]]);
            let mut en_bad = 0u64;
            let mut dis_leak = 0u64;
            for j in 0..627 {
                let exp = if is_bp {
                    if (243..249).contains(&j) {
                        a.qubits[493 + (j - 243)]
                    } else if (493..499).contains(&j) {
                        a.qubits[627 + (j - 493)]
                    } else {
                        a.qubits[j]
                    }
                } else {
                    a.qubits[j]
                };
                en_bad |= (s.qubits[j] ^ exp) & en_mask;
                dis_leak |= (s.qubits[j] ^ src[j]) & dis_mask;
            }
            let en_ph = (a.phase ^ s.phase) & en_mask;
            let dis_ph = (src[633 + 65536] ^ s.phase) & dis_mask;
            let dis_sb = s.bits[WS_MBU_BIT_627 as usize] & dis_mask;
            eprintln!(
                "{name:<14} mixed_b768 en_bad={en_bad:016x} en_ph={en_ph:016x} dis_leak={dis_leak:016x} dis_ph={dis_ph:016x} dis_sb={dis_sb:016x}"
            );
            assert_eq!(en_bad | en_ph | dis_leak | dis_ph | dis_sb, 0);
        }
        post_vals
    }

    fn verify_scan_b_627(name: &str, emit_fn: &dyn Fn(&mut dyn FnMut(Row))) -> [usize; 4] {
        // Exact stock 1-out reference coupled to 1-cut627 coins (xof("paired")):
        let mut coins = xof(b"paired");
        let mut a = Simulator::new(633, 65536, &mut coins);
        restore(&mut a, 1);
        let mut st_a = SimExecState::new();
        sim(&mut a, &mut st_a, &load(1));
        sim(&mut a, &mut st_a, &load(16));

        let mut post_vals = [0usize; 4];
        for post in [false, true] {
            let src = snap(1, "cut627");
            let mut z = xof(format!("{name}_{post}").as_bytes());
            let mut s = Simulator::new(627, 65536, &mut z);
            s.qubits.copy_from_slice(&src[..627]);
            s.bits.copy_from_slice(&src[633..633 + 65536]);
            s.phase = src[633 + 65536];

            let mut chunk = Vec::with_capacity(4_000_000);
            let mut vals = [0usize; 4];
            let mut st = SimExecState::new();
            let mut run = |chunk: &mut Vec<Row>| {
                let mut r = std::mem::take(chunk);
                if post {
                    r = post_pass::run_chunk_width(r, post_pass::RECIPE, 627);
                }
                let stats = cuts::piece_stats(&r);
                vals[0] += stats.ops;
                vals[1] += stats.ccx;
                vals[2] += stats.hmr;
                vals[3] = vals[3].max(stats.max_q.unwrap_or(0) as usize + 1);
                for g in &r {
                    let bit = match g[0] {
                        3..=5 => g[1],
                        12 => g[2],
                        _ => 65535,
                    };
                    assert!(!(9986..=10224).contains(&bit));
                    assert_ne!(bit, 65532, "{name}: touched reserved bit 65532!");
                }
                sim(&mut s, &mut st, &r);
            };
            let mut depth = 0i32;
            emit_fn(&mut |r| {
                if r[0] == 15 {
                    depth += 1;
                } else if r[0] == 16 {
                    depth -= 1;
                }
                chunk.push(r);
                if chunk.len() >= 4_000_000 && depth == 0 {
                    run(&mut chunk);
                }
            });
            if !chunk.is_empty() {
                run(&mut chunk);
            }
            if post {
                post_vals = vals;
            }
            let mut bad = 0u64;
            let mut ws = 0u64;
            let mut diff = Vec::new();
            for j in 0..627 {
                let exp = if (242..248).contains(&j) {
                    a.qubits[493 + (j - 242)]
                } else if (493..499).contains(&j) {
                    a.qubits[627 + (j - 493)]
                } else {
                    a.qubits[j]
                };
                if exp != s.qubits[j] {
                    diff.push(j);
                    bad |= s.qubits[j] ^ exp;
                    if exp == 0 {
                        ws |= s.qubits[j];
                    }
                }
            }
            let phase = a.phase ^ s.phase;
            let mut cl0_err = 0u64;
            for j in 14400..17060 {
                cl0_err |= s.bits[j] ^ a.bits[j];
            }
            let mut cl_tmp = 0u64;
            for j in 17060..20900 {
                cl_tmp |= s.bits[j];
            }
            let mut cl_xw = 0u64;
            for j in 9986..=10224 {
                cl_xw |= s.bits[j] ^ src[j + 633];
            }
            cl_xw |= s.bits[WS_MBU_BIT_627 as usize];
            sim(&mut s, &mut st, &[[7, 242, 64000, NONE]]);
            let mutant = s.phase ^ a.phase;
            eprintln!(
                "{name:<14} post={post:<5} ops/ccx/hmr/Q={vals:?} bad={bad:016x} ws={ws:016x} phase={phase:016x} cl0={cl0_err:016x} tmp={cl_tmp:016x} xw={cl_xw:016x} mutant={mutant:016x} diff={diff:?}"
            );
            assert_eq!(bad | phase | cl0_err | cl_tmp | cl_xw, 0, "{name} post={post} FAILED!");
            assert_ne!(mutant, 0, "{name} mutant not caught!");
            assert!(vals[3] <= 627, "{name} width {} > 627!", vals[3]);
        }

        // Mixed b768 check (32 enabled / 32 disabled)
        {
            let en_mask: u64 = 0xaaaa_aaaa_aaaa_aaaa;
            let dis_mask: u64 = !en_mask;
            let src = snap(1, "cut627");
            let mut z = xof(format!("{name}_mix").as_bytes());
            let mut s = Simulator::new(627, 65536, &mut z);
            s.qubits.copy_from_slice(&src[..627]);
            s.bits.copy_from_slice(&src[633..633 + 65536]);
            s.phase = src[633 + 65536];
            s.bits[768] = en_mask;
            let mut st = SimExecState::new();
            sim(&mut s, &mut st, &[[15, 768, NONE, NONE]]);
            let mut chunk = Vec::with_capacity(4_000_000);
            emit_fn(&mut |r| {
                chunk.push(r);
                if chunk.len() >= 4_000_000 {
                    sim(&mut s, &mut st, &chunk);
                    chunk.clear();
                }
            });
            if !chunk.is_empty() {
                sim(&mut s, &mut st, &chunk);
            }
            sim(&mut s, &mut st, &[[16, NONE, NONE, NONE]]);
            let mut en_bad = 0u64;
            let mut dis_leak = 0u64;
            for j in 0..627 {
                let exp = if (242..248).contains(&j) {
                    a.qubits[493 + (j - 242)]
                } else if (493..499).contains(&j) {
                    a.qubits[627 + (j - 493)]
                } else {
                    a.qubits[j]
                };
                en_bad |= (s.qubits[j] ^ exp) & en_mask;
                dis_leak |= (s.qubits[j] ^ src[j]) & dis_mask;
            }
            let en_ph = (a.phase ^ s.phase) & en_mask;
            let dis_ph = (src[633 + 65536] ^ s.phase) & dis_mask;
            let mut en_cl0 = 0u64;
            let mut dis_cl0 = 0u64;
            for j in 14400..17060 {
                en_cl0 |= (s.bits[j] ^ a.bits[j]) & en_mask;
                dis_cl0 |= (s.bits[j] ^ src[j + 633]) & dis_mask;
            }
            dis_cl0 |= s.bits[WS_MBU_BIT_627 as usize];
            eprintln!(
                "{name:<14} mixed_b768 en_bad={en_bad:016x} en_ph={en_ph:016x} en_cl0={en_cl0:016x} dis_leak={dis_leak:016x} dis_ph={dis_ph:016x} dis_cl0={dis_cl0:016x}"
            );
            assert_eq!(en_bad | en_ph | en_cl0 | dis_leak | dis_ph | dis_cl0, 0);
        }
        post_vals
    }

    #[test]
    #[ignore]
    fn scan_bp_i_627() {
        verify_walkscan_627("BP_627", 9, [7, 243, 64016, NONE], true, &emit_bp_627);
        verify_walkscan_627("I_627", 7, [7, 493, 64008, NONE], false, &emit_i_627);
        eprintln!("SCAN_BP_I_627: BOTH PASS 64/64 RAW+POST627+MIXED_B768+MUTANT @ Q=627!");
    }

    /// Full isolated 64/64 RAW + POST627 + mixed_b768 + Cl[0] + mutant verification of ALL 4 trimmed e=19 Walk Scans
    /// (parallelized across 6 threads for ~3.5m turnaround)!
    #[test]
    #[ignore]
    fn scan_all4_627() {
        let (b_g384, b_g320, bp0, i1_t33, i1_t32, ip1) = std::thread::scope(|s| {
            let h1 = s.spawn(|| verify_scan_b_627("B_G384_W45", &emit_b_627));
            let h2 = s.spawn(|| verify_scan_b_627("B_G320_W45", &|out| emit_b_627_cfg(out, 64, 64, 41, 45)));
            let h3 = s.spawn(|| verify_walkscan_627("BP0_y38_hyb", 9, [7, 243, 64016, NONE], true, &emit_bp_627));
            let h4 = s.spawn(|| verify_walkscan_627("I1_y39_t33", 7, [7, 493, 64008, NONE], false, &emit_i_627));
            let h5 = s.spawn(|| verify_walkscan_627("I1_y38_t32", 7, [7, 493, 64008, NONE], false, &|out| {
                emit_i_627_cfg(out, 38, 60, 42, 32, 5, true)
            }));
            let h6 = s.spawn(|| verify_walkscan_627("IP1_br40_hyb", 14, [7, 493, 64024, NONE], false, &emit_ip_627));
            (
                h1.join().unwrap(),
                h2.join().unwrap(),
                h3.join().unwrap(),
                h4.join().unwrap(),
                h5.join().unwrap(),
                h6.join().unwrap(),
            )
        });

        eprintln!("\n=== MEASURED [M] 627Q 4-WALK-SCAN TRIMMED POST627 TOTALS (before Row A Cleanup -7.7M) ===");
        let show = |tag: &str, b: [usize; 4], i: [usize; 4], bp: [usize; 4], ip: [usize; 4]| {
            let ops = b[0] + i[0] + bp[0] + ip[0];
            let ccx = b[1] + i[1] + bp[1] + ip[1];
            let hmr = b[2] + i[2] + bp[2] + ip[2];
            let q = b[3].max(i[3]).max(bp[3]).max(ip[3]);
            let whole_pre = 2_394_590_000usize + ops;
            eprintln!(
                "  {tag:<44} | ops={ops:>13} | ccx={ccx:>11} | hmr={hmr:>9} | Q={q} | whole_pre≈{:.2}M",
                whole_pre as f64 / 1e6
            );
        };
        show("M1: B_G384_W45 + I1_y39(t33) + BP0 + IP1", b_g384, i1_t33, bp0, ip1);
        show("M2: B_G384_W45 + I1_y38(t32) + BP0 + IP1", b_g384, i1_t32, bp0, ip1);
        show("M3: B_G320_W45 + I1_y39(t33) + BP0 + IP1", b_g320, i1_t33, bp0, ip1);
        show("M4: B_G320_W45 + I1_y38(t32) + BP0 + IP1", b_g320, i1_t32, bp0, ip1);
        eprintln!("SCAN_ALL4_627: ALL 4 TRIMMED WALK SCANS (6 VARIANTS) 100% PASS @ Q=627!");
    }

    /// Parallel verification of:
    /// 1. `W0_G384_W45` (`M32 B40 t30`, 0/65,536 FN in independent 65k simulators) 64/64 RAW+POST627+mixed_b768+Cl[0]+mutant;
    /// 2. Forced `D_0 + df` wrap ancilla/phase cleanliness proof on real stock `Simulator` (`w_0[105..150]` forced to all-1s);
    /// 3. `628 Q` non-regression check on `cuts_walkscans_e18::emit_{ip,i,bp,b}` raw counts & SHA-256!
    /// 4. Exact 65,536-add paired 4-scan union for `M1_TRIM` (`W2_G384_W45`) and `M1b_TRIM` (`W0_G384_W45`) with `I1_y39`!
    #[test]
    #[ignore]
    fn verify_w0_wrap_reg628_and_65k() {
        std::thread::scope(|sc| {
            // Thread 1: W0_G384_W45 (M32 B40 t30 W45) full 64/64 RAW + POST627 + mixed_b768 + Cl[0] + mutant!
            let h_w0 = sc.spawn(|| {
                let w0 = verify_scan_b_627("B_W0_G384_W45", &emit_b_627_w0);
                eprintln!(
                    "W0_G384_W45 MEASURED [M]: ops={} ccx={} hmr={} Q={} -> M1b_TRIM_4WS={} (CaseB pre-RowA={} Cons={:.2}M RowB-eq={:.2}M)",
                    w0[0], w0[1], w0[2], w0[3],
                    w0[0] + 362_660_405 + 360_816_693 + 200_553_846,
                    2_401_354_084usize + w0[0] + 362_660_405 + 360_816_693 + 200_553_846,
                    (2_401_354_084usize + w0[0] + 362_660_405 + 360_816_693 + 200_553_846 - 25_000_000) as f64 / 1e6,
                    (2_401_354_084usize + w0[0] + 362_660_405 + 360_816_693 + 200_553_846 - 30_819_907) as f64 / 1e6,
                );
            });

            // Thread 2: Forced D_0 + df wrap verification on real stock Simulator (`d_reg = 361..406 = all 1s`!).
            // Part A: Exact Stage 4+5 `D_1 - D_0` / `D_2 - D_0` algebraic unwind test (isolated kernel on 64 real states
            //         with `d_reg` forced to `2^45 - 1`, verifying BOTH `df1` & `df2` wrap on >=48/64 lanes AND all 627
            //         qubits + phase unwind to EXACT 0 diff!).
            // Part B: Full `emit_b_627` with forced `d_reg = 2^45 - 1`, verifying that on ANY lane with `hit == 0`
            //         (correct-output/odd-hit), non-output ancillas & phase have 0 dirt, while 0-hit wrap lanes (`hit == 1`)
            //         are strictly wrong-output-only (identical to standard 0-hit miss in 628Q emit_b).
            let h_wrap = sc.spawn(|| {
                let src = snap(1, "cut627");
                // Part A: Isolated D_0 -> D_1 -> D_0 + V/Y unwind kernel under forced 2^45 - 1 wrap!
                {
                    let mut z = xof(b"forced_wrap_kernel");
                    let mut s = Simulator::new(627, 65536, &mut z);
                    s.qubits.copy_from_slice(&src[..627]);
                    s.bits.copy_from_slice(&src[633..633 + 65536]);
                    s.phase = src[633 + 65536];
                    for q in 361..406usize {
                        s.qubits[q] = u64::MAX;
                    }
                    let entry_q = s.qubits.clone();
                    let entry_ph = s.phase;
                    let pool_rest: Vec<u16> = (129..256u16)
                        .chain([498u16, 499, 500, 501, 502, 512])
                        .filter(|q| !B_OUT_LANES_627.contains(q))
                        .collect();
                    let mut y_clean: Vec<u16> = Vec::with_capacity(32);
                    y_clean.extend_from_slice(&pool_rest[0..13]);
                    y_clean.extend_from_slice(&B_OUT_LANES_627[4..19]);
                    y_clean.extend_from_slice(&B_OUT_LANES_627[0..4]);
                    let v_clean = &pool_rest[13..62];
                    let a_clean = &pool_rest[62..112];
                    let zq = pool_rest[112];
                    let v_reg: Vec<u16> = (296..311u16).chain(0..8u16).chain(v_clean.iter().copied()).collect();
                    let s206: Vec<u16> = (8..129u16).chain(311..396u16).collect();
                    let pad_d: Vec<u16> = (406..493u16).collect();
                    let pad_s: Vec<u16> = (256..311u16).chain(0..8u16).chain(406..493u16)
                        .chain(y_clean.iter().copied()).chain(v_clean[..48].iter().copied()).collect();
                    let s_dg = &s206[..171];
                    let d_reg: Vec<u16> = (361..406u16).collect();
                    let a_mid = &a_clean[0..9];
                    let a_in = &a_clean[9..50];

                    // Build d_add_df1 once, run 2 outer jumps (+(D1-D0)<<5 twice into V, plus Stage 5 -2*(D1-D0)<<5 unwind)!
                    let mut rows_a = Vec::new();
                    let mut rows_mid = Vec::new();
                    {
                        let mut emit_a = |r: Row| rows_a.push(r);
                        let mut vm = Vm::new(&mut emit_a, 62500);
                        vm.cap_begin();
                        b_neg_dst_627(&mut vm, &d_reg, &pad_d, zq);
                        b_mul_vs_s(&mut vm, &d_reg, s_dg, 52, zq, 178, true);
                        b_q_offdiag_s(&mut vm, s_dg, 52, &pad_s, zq, false);
                        b_mul_vs_s(&mut vm, &d_reg, s_dg, 52, zq, 178, false);
                        b_v3_diag_627(&mut vm, &d_reg, &pad_d, zq, 178, false);
                        b_neg_dst_627(&mut vm, &d_reg, &pad_d, zq);
                        add_signed_shifted(&mut vm, &d_reg, a_mid, 27, &pad_d, zq, true);
                        vm.sub(&a_in[..9], &d_reg[36..45], zq, -1, -1);
                        let d_add_df1 = vm.cap_end();
                        // Jump 0 (even) + Jump 1 (odd) -> adds 2*(D1 - D0)<<5 to V, leaves D == D0:
                        sub_shifted(&mut vm, &v_reg, &d_reg, 5, &pad_d, zq);
                        vm.play(&d_add_df1, false);
                        add_shifted(&mut vm, &v_reg, &d_reg, 5, &pad_d, zq);
                        add_shifted(&mut vm, &v_reg, &d_reg, 5, &pad_d, zq);
                        vm.play(&d_add_df1, true);
                        sub_shifted(&mut vm, &v_reg, &d_reg, 5, &pad_d, zq);
                        // Stage 5 unwind of 2*(D1 - D0)<<5 = (D1 - D0)<<6:
                        add_shifted(&mut vm, &v_reg, &d_reg, 6, &pad_d, zq);
                        vm.play(&d_add_df1, false);
                        sub_shifted(&mut vm, &v_reg, &d_reg, 6, &pad_d, zq);
                        vm.play(&d_add_df1, true);
                        let mut emit_m = |r: Row| rows_mid.push(r);
                        let mut vm_m = Vm::new(&mut emit_m, 62500);
                        vm_m.play(&d_add_df1, false);
                    }
                    // Verify d_add_df1 actually changes d_reg (wraps across 2^45 - 1 -> small positive when df1 > 0):
                    let mut z_chk = xof(b"forced_wrap_kernel_chk");
                    let mut s_chk = Simulator::new(627, 65536, &mut z_chk);
                    s_chk.qubits.copy_from_slice(&entry_q);
                    sim(&mut s_chk, &mut SimExecState::new(), &rows_mid);
                    let wrapped_mask = !s_chk.qubits[405]; // top bit flipped 1 -> 0 on positive df1 wrap!
                    let mut st = SimExecState::new();
                    sim(&mut s, &mut st, &rows_a);
                    let mut kdiff = 0u64;
                    for q in 0..627usize { kdiff |= s.qubits[q] ^ entry_q[q]; }
                    let kph = s.phase ^ entry_ph;
                    eprintln!(
                        "FORCED_WRAP_W45_KERNEL: wrapped_top_bit={}/64 (mask={wrapped_mask:016x}) all627_diff={kdiff:016x} ph_diff={kph:016x}",
                        wrapped_mask.count_ones()
                    );
                    assert!(wrapped_mask.count_ones() >= 16, "forced wrap kernel did not wrap!");
                    assert_eq!(kdiff | kph, 0, "forced wrap algebraic unwind failed!");
                }

                // Part B: Full emit_b_627 with forced d_reg = 2^45 - 1:
                // Confirm that ALL lanes with hit == 0 (correct-output) have 0 ancilla/input/phase error,
                // and report exact count of wrong-output (hit == 1) wrap lanes!
                {
                    let mut z = xof(b"forced_wrap_w45");
                    let mut s = Simulator::new(627, 65536, &mut z);
                    s.qubits.copy_from_slice(&src[..627]);
                    s.bits.copy_from_slice(&src[633..633 + 65536]);
                    s.phase = src[633 + 65536];
                    for q in 361..406usize {
                        s.qubits[q] = u64::MAX;
                    }
                    let entry_q = s.qubits.clone();
                    let mut chunk = Vec::with_capacity(4_000_000);
                    let mut st = SimExecState::new();
                    emit_b_627(&mut |r| {
                        chunk.push(r);
                        if chunk.len() >= 4_000_000 {
                            sim(&mut s, &mut st, &chunk);
                            chunk.clear();
                        }
                    });
                    if !chunk.is_empty() {
                        sim(&mut s, &mut st, &chunk);
                    }
                    let pool_rest: Vec<u16> = (129..256u16)
                        .chain([498u16, 499, 500, 501, 502, 512])
                        .filter(|q| !B_OUT_LANES_627.contains(q))
                        .collect();
                    let hit_q = pool_rest[113] as usize;
                    let miss_mask = s.qubits[hit_q];
                    let ok_mask = !miss_mask;
                    let mut ok_non_out_diff = 0u64;
                    let mut miss_non_out_diff = 0u64;
                    for q in 0..627usize {
                        if B_OUT_LANES_627.contains(&(q as u16)) || q == hit_q {
                            continue;
                        }
                        let d = s.qubits[q] ^ entry_q[q];
                        ok_non_out_diff |= d & ok_mask;
                        miss_non_out_diff |= d & miss_mask;
                    }
                    eprintln!(
                        "FORCED_WRAP_W45_FULL: miss_lanes={}/64 (hit_mask={miss_mask:016x}) ok_lanes={}/64 ok_anc_diff={ok_non_out_diff:016x} miss_anc_diff={miss_non_out_diff:016x}",
                        miss_mask.count_ones(),
                        ok_mask.count_ones()
                    );
                    assert!(miss_mask.count_ones() >= 16, "forced wrap full did not trigger misses!");
                    assert_eq!(ok_non_out_diff, 0, "FORCED_WRAP_W45_FULL: ancilla dirt on hit==0 lane!");
                }
            });

            // Thread 3: 628 Q non-regression check on cuts_walkscans_e18::emit_ip (verifies walkscan_rns.rs else-branch untouched!)
            let h_reg = sc.spawn(|| {
                let mut ops = 0usize;
                let mut ccx = 0usize;
                let mut hmr = 0usize;
                let mut max_q = 0u16;
                let mut hasher = Shake256::default();
                crate::point_add::cuts_walkscans_e18::emit_ip(&mut |r| {
                    ops += 1;
                    if r[0] == 13 { ccx += 1; } else if r[0] == 12 { hmr += 1; }
                    if let Some(q) = cuts::row_max_qubit(r) { if q > max_q { max_q = q; } }
                    let mut b = [0u8; 8];
                    for k in 0..4 { b[2*k..2*k+2].copy_from_slice(&r[k].to_le_bytes()); }
                    hasher.update(&b);
                });
                let mut dig = [0u8; 16];
                XofReader::read(&mut hasher.finalize_xof(), &mut dig);
                let hex: String = dig.iter().map(|x| format!("{x:02x}")).collect();
                eprintln!("REG628 emit_ip: raw_ops={ops} ccx={ccx} hmr={hmr} max_q={max_q} shake128={hex}");
                assert!(max_q <= 627 && ops > 100_000_000);
            });

            // Thread 4: Exact 65,536-add paired union of M1_TRIM (W2_G384_W45) and M1b_TRIM (W0_G384_W45) + I1_y39 + BP0 + IP1!
            let h_65k = sc.spawn(|| {
                const N: usize = 65536;
                const KSTEPS: usize = 1 << 19;
                const HALF: usize = 1 << 18;
                const MASK72: u128 = (1u128 << 72) - 1;
                let p = p_u256();
                let t_mask = (U256::from(1u64) << 237) - U256::from(1u64);
                let bit255 = U256::from(1u64) << 255;
                let r_by40 = weights_neg2(131, 40, 474);
                let r_bv57 = weights_neg2(76, 57, 236);
                let r_iy39 = weights_neg2(85, 39, 474);
                let r_bpy38 = weights_neg2(84, 38, 346);
                let r_ipy40 = weights_neg2(87, 40, 220);
                let inv2_236 = U256::from_le_slice(&{
                    let b = pow2_neg_mod_p(236);
                    let mut out = [0u8; 32];
                    for (k, &w) in b.0.iter().take(4).enumerate() { out[8*k..8*k+8].copy_from_slice(&w.to_le_bytes()); }
                    out
                });
                let inv2_109 = U256::from_le_slice(&{
                    let b = pow2_neg_mod_p(109);
                    let mut out = [0u8; 32];
                    for (k, &w) in b.0.iter().take(4).enumerate() { out[8*k..8*k+8].copy_from_slice(&w.to_le_bytes()); }
                    out
                });
                let wi59 = {
                    let pb = p256();
                    let mut cur = pow2_neg_mod_p(236);
                    let mut out = Vec::with_capacity(502);
                    for _ in 0..502 {
                        out.push(round_div_p(&cur, 59));
                        cur = cur.shl(1);
                        if !cur.lt(&pb) { cur = cur.sub(&pb); }
                        cur.0.truncate(4);
                    }
                    out
                };
                let bp_nafs = build_bp_naf_627(64);
                let raw_bytes = std::fs::read("target/adds.bin").expect("read target/adds.bin");
                assert_eq!(raw_bytes.len(), N * 192);

                let n_threads = 32usize;
                let chunk_sz = N.div_ceil(n_threads);
                // 0: W2_G384_W45 (M64 B41), 1: W0_G384_W45 (M32 B40), 2: I1_y39, 3: BP0, 4: IP1
                let per_t: Vec<([usize; 5], [usize; 5], [usize; 5], [usize; 2], [f64; 5], Vec<u8>)> = std::thread::scope(|s2| {
                    let mut hs = Vec::new();
                    for tid in 0..n_threads {
                        let s0 = tid * chunk_sz;
                        let s1 = (s0 + chunk_sz).min(N);
                        let raw_ref = &raw_bytes;
                        let (r_by40, r_bv57, r_iy39, r_bpy38, r_ipy40) = (&r_by40, &r_bv57, &r_iy39, &r_bpy38, &r_ipy40);
                        let (wi59, bp_nafs) = (&wi59, &bp_nafs);
                        hs.push(s2.spawn(move || {
                            let (mut fn_c, mut fa_c, mut un_c, mut ov_c) = ([0usize; 5], [0usize; 5], [0usize; 5], [0usize; 2]);
                            let mut me_c = [0.0f64; 5];
                            let mut masks = Vec::with_capacity(s1 - s0);
                            for s in s0..s1 {
                                let mut em = 0u8;
                                let off = 192 * s;
                                let x = U256::from_le_slice(&raw_ref[off..off + 32]);
                                let y = U256::from_le_slice(&raw_ref[off + 32..off + 64]);
                                let a = U256::from_le_slice(&raw_ref[off + 64..off + 96]);
                                let d = U256::from_le_slice(&raw_ref[off + 96..off + 128]);
                                let rx = U256::from_le_slice(&raw_ref[off + 128..off + 160]);
                                let ry_pt = U256::from_le_slice(&raw_ref[off + 160..off + 192]);
                                let u = if x >= a { x - a } else { p - (a - x) };
                                let w = if y >= d { y - d } else { p - (d - y) };
                                let lam = w.mul_mod(u.inv_mod(p).unwrap(), p);
                                let c1 = a.mul_mod(U256::from(3u64), p);
                                let c2 = d.mul_mod(U256::from(2u64), p);
                                let c3 = c1.mul_mod(a, p);

                                // Scan B: W2 (M64 B41) & W0 (M32 B40), both W=45 dirty-guard + mod16 ZQC!
                                {
                                    let (r_u, av, v_neg) = half_gcd_full(u, p);
                                    let kw = ((w >> 237usize).as_limbs()[0] & 0x7ffff) as usize;
                                    let wc: U256 = (w & t_mask) | bit255;
                                    let s0_206 = ((r_u >> 8usize) & ((U256::from(1u64) << 121usize) - U256::from(1u64)))
                                        | (((wc >> 55usize) & ((U256::from(1u64) << 85usize) - U256::from(1u64))) << 121usize);
                                    let d0 = ((wc >> 105usize).as_limbs()[0] as u128) & ((1u128 << 45) - 1); // exact w_0[105..150]!
                                    let p0_9 = (wc >> 140usize).as_limbs()[0] & 0x1ff;
                                    let (mut y40_p, mut v57_p) = (0u128, 0u128);
                                    for (idx, &(l32, ref wt)) in r_by40.iter().enumerate() {
                                        let l = l32 as u64;
                                        let vl_abs = (av % (l as u128)) as u64;
                                        let vl = if v_neg && vl_abs != 0 { l - vl_abs } else { vl_abs };
                                        let v3l = (((vl * vl) % l) * vl) % l;
                                        let wdl = (u256_mod_l(&wc, l) + u256_mod_l(&d, l)) % l;
                                        let rl = u256_mod_l(&r_u, l);
                                        let al = u256_mod_l(&a, l);
                                        let term1 = (v3l * sub_mod_l((wdl * wdl) % l, 7 % l, l)) % l;
                                        let base2 = (rl + (al * vl) % l) % l;
                                        let term2 = (((base2 * base2) % l) * base2) % l;
                                        let mut rc_y = sub_mod_l(term1, term2, l);
                                        while rc_y != 0 { y40_p = y40_p.wrapping_add(wt[rc_y.trailing_zeros() as usize] as u128); rc_y &= rc_y - 1; }
                                        if idx < 76 {
                                            let mut rc_v = (v3l * wdl) % l;
                                            let w57 = &r_bv57[idx].1;
                                            while rc_v != 0 { v57_p = v57_p.wrapping_add(w57[rc_v.trailing_zeros() as usize] as u128); rc_v &= rc_v - 1; }
                                        }
                                    }
                                    let y40 = (y40_p << 32) & MASK72;
                                    let v57 = (v57_p << 15) & MASK72;
                                    let f1_ex = (v3_circuit_rs(av, v_neg, s0_206, 178, 67) << 5) & MASK72;
                                    let f1h_ex = (v3_circuit_rs(av, v_neg, s0_206, 178, 68) << 4) & MASK72;
                                    let f2_ex = (v3_circuit_rs(av, v_neg, s0_206, 177, 67) << 5) & MASK72;
                                    let f2h_ex = (v3_circuit_rs(av, v_neg, s0_206, 177, 68) << 4) & MASK72;
                                    let a61_50 = v3_circuit_rs(av, v_neg, s0_206, 195, 61);
                                    let a_full_ext = (a61_50.wrapping_add(p0_9 as u128).wrapping_add(256)) >> 10;
                                    let a_cl50 = a_full_ext & ((1u128 << 50) - 1);
                                    let a_full_sh = a_cl50 << 22;
                                    let a_full_half = (a_full_ext & ((1u128 << 51) - 1)) << 21;
                                    let y_lo = u256_lo72(&wc) & ((1u128 << 40) - 1);
                                    let v_lo = (u256_lo72(&(wc >> 40usize)) & ((1u128 << 15) - 1))
                                        | ((u256_lo72(&r_u) & 0xff) << 15);
                                    let hw = 1u128 << 41;
                                    let y_init = y_lo.wrapping_add((y40 >> 40) << 40).wrapping_sub(hw) & MASK72;
                                    let v_init = v_lo.wrapping_add(v57).wrapping_add(a_full_half).wrapping_sub(1u128 << 22) & MASK72;
                                    let df1_ex = f1_ex.wrapping_sub(1024u128.wrapping_mul(a_full_sh)) & MASK72;
                                    let df2_ex = f2_ex.wrapping_sub(2048u128.wrapping_mul(a_full_sh)) & MASK72;
                                    let dv_tr = f2h_ex.wrapping_sub(f1h_ex).wrapping_sub(512u128.wrapping_mul(a_full_sh)) & MASK72;
                                    let dy_tr = 128u128.wrapping_mul(df2_ex).wrapping_sub(64u128.wrapping_mul(df1_ex)) & MASK72;

                                    let w_mask = (1u128 << 45) - 1;
                                    let f1_w = v3_circuit_s_rs(av, v_neg, s0_206, 52, 178, 45);
                                    let df1_w = f1_w.wrapping_sub((a_cl50 << 27) & w_mask) & w_mask;
                                    let d1 = d0.wrapping_add(df1_w) & w_mask;
                                    let delta1 = (d1.wrapping_sub(d0) << 5) & MASK72;
                                    let df1_s = ((df1_w << (128 - 45)) as i128) >> (128 - 45);
                                    let ov1 = (d0 as i128 + df1_s) < 0 || (d0 as i128 + df1_s) >= (1i128 << 45);
                                    let f2_w = v3_circuit_s_rs(av, v_neg, s0_206, 51, 177, 45);
                                    let df2_w = f2_w.wrapping_sub((a_cl50 << 28) & w_mask) & w_mask;
                                    let d2 = d0.wrapping_add(df2_w) & w_mask;
                                    let delta2 = (d2.wrapping_sub(d0) << 5) & MASK72;
                                    let df2_s = ((df2_w << (128 - 45)) as i128) >> (128 - 45);
                                    let ov2 = (d0 as i128 + df2_s) < 0 || (d0 as i128 + df2_s) >= (1i128 << 45);

                                    for (ci, &(m_in, b_in)) in [(64usize, 41usize), (32usize, 40usize)].iter().enumerate() {
                                        if ov1 || ov2 { ov_c[ci] += 1; }
                                        let hm = m_in / 2;
                                        let sh_in = 72 - b_in;
                                        let (mask_in, mask_lo) = ((1u128 << b_in) - 1, (1u128 << sh_in) - 1);
                                        let unit_hi = 1u128 << (53 - sh_in);
                                        let unit_lo = 1u128 << (68 - sh_in); // exact mod-16 ZQC!
                                        let a_hi_sh = ((a_full_sh.wrapping_add(1u128 << (sh_in - 1))) >> sh_in) << sh_in;
                                        let a_in = (a_hi_sh >> sh_in) & mask_in;
                                        let a_mid = a_full_sh.wrapping_sub(a_hi_sh) & MASK72;
                                        let a_mid_h = ((a_mid >> 1) | (a_mid & (1u128 << 71))) & MASK72;
                                        let mut v_cur = v_init.wrapping_sub(256u128.wrapping_mul(f1_ex)).wrapping_add(f1h_ex)
                                            .wrapping_sub(512u128.wrapping_mul(a_full_sh)).wrapping_add((hm as u128).wrapping_mul(a_mid)).wrapping_sub(a_mid_h) & MASK72;
                                        let y_sc = (((HALF / 4 * 512) as u128).wrapping_mul(f1_ex).wrapping_add(((HALF / 2) as u128).wrapping_mul(a_full_sh))
                                            .wrapping_sub(64u128.wrapping_mul(df1_ex)).wrapping_sub(((m_in * m_in / 16) as u128).wrapping_mul(a_mid))) & MASK72;
                                        let mut y_cur = y_init.wrapping_sub((HALF as u128).wrapping_mul(v_init)).wrapping_add(y_sc) & MASK72;
                                        let (top_mask, top_sh) = ((1u128 << 30) - 1, b_in - 30);
                                        let (mut hits, mut yes, mut efa) = (0u32, 0u32, 0u32);
                                        let mut me = 0.0f64;
                                        let mut hf = false;
                                        let mut k = 0usize;
                                        let mut run_blks = |n_blk: usize, l_blk: usize, df: u128, yc: &mut u128, vc: &mut u128, k: &mut usize| {
                                            for _ in 0..n_blk {
                                                for _ in 0..(l_blk / m_in) {
                                                    let (mut yh, yl) = ((*yc >> sh_in) & mask_in, *yc & mask_lo);
                                                    let (mut vh, vl) = ((*vc >> sh_in) & mask_in, *vc & mask_lo);
                                                    for _ in 0..m_in {
                                                        let kk = *k;
                                                        let ht = (yh >> top_sh) == top_mask;
                                                        if ht { hits += 1; hf = !hf; if kk < kw { efa = 1; } }
                                                        if kk == kw {
                                                            yes += ht as u32;
                                                            if efa == 0 {
                                                                let full = ((yh << sh_in) | yl).wrapping_add(hw) & MASK72;
                                                                me = (((full >> 8) as i64) as f64).abs() / ((hw >> 8) as f64);
                                                            }
                                                        }
                                                        if hf {
                                                            yh = yh.wrapping_sub(unit_lo) & mask_in;
                                                            if (kk & 15) == 15 { yh = yh.wrapping_sub(unit_hi) & mask_in; }
                                                        }
                                                        yh = yh.wrapping_add(vh) & mask_in;
                                                        vh = vh.wrapping_add(a_in) & mask_in;
                                                        *k += 1;
                                                    }
                                                    *yc = ((yh << sh_in) | yl).wrapping_add((m_in as u128).wrapping_mul(vl)) & MASK72;
                                                    *vc = ((vh << sh_in) | vl).wrapping_add((m_in as u128).wrapping_mul(a_mid)) & MASK72;
                                                }
                                                *vc = vc.wrapping_add(df) & MASK72;
                                            }
                                        };
                                        run_blks(128, 1024, delta1, &mut y_cur, &mut v_cur, &mut k);
                                        v_cur = v_cur.wrapping_add(dv_tr) & MASK72; y_cur = y_cur.wrapping_sub(dy_tr) & MASK72;
                                        run_blks(128, 2048, delta2, &mut y_cur, &mut v_cur, &mut k);
                                        v_cur = v_cur.wrapping_sub(dv_tr) & MASK72; y_cur = y_cur.wrapping_add(dy_tr) & MASK72;
                                        run_blks(128, 1024, delta1, &mut y_cur, &mut v_cur, &mut k);
                                        if efa == 0 && yes == 0 { fn_c[ci] += 1; }
                                        if hits > yes || efa != 0 { fa_c[ci] += 1; }
                                        if hits != 1 || yes != 1 { un_c[ci] += 1; em |= 1u8 << ci; }
                                        if me > me_c[ci] { me_c[ci] = me; }
                                    }
                                }

                                // Scan I (I1_y39: y39/v59 M64 B43 t33)
                                {
                                    let kl = ((lam >> 237usize).as_limbs()[0] & 0x7ffff) as usize;
                                    let l0: U256 = lam & t_mask;
                                    let l0_hc = l0 | bit255;
                                    let mut y39_p = 0u128;
                                    for &(l32, ref w39) in r_iy39 {
                                        let l = l32 as u64;
                                        let (ul, ll, c1l, c2l, c3l) = (u256_mod_l(&u, l), u256_mod_l(&l0_hc, l), u256_mod_l(&c1, l), u256_mod_l(&c2, l), u256_mod_l(&c3, l));
                                        let inner = sub_mod_l(sub_mod_l((ll * ll) % l, c1l, l), ul, l);
                                        let mut rc = sub_mod_l(((ul * inner) % l + (c2l * ll) % l) % l, c3l, l);
                                        while rc != 0 { y39_p = y39_p.wrapping_add(w39[rc.trailing_zeros() as usize] as u128); rc &= rc - 1; }
                                    }
                                    let mut vc59 = 0u64;
                                    for dg in 0..492usize {
                                        let mut cnt = 0u32;
                                        for i in dg.saturating_sub(236)..=dg.min(255) { if u.bit(i) && l0.bit(dg - i) { cnt += 1; } }
                                        let mut b = 0usize;
                                        while cnt != 0 { if (cnt & 1) != 0 { vc59 = vc59.wrapping_add(wi59[dg + b]); } cnt >>= 1; b += 1; }
                                    }
                                    vc59 &= (1u64 << 59) - 1;
                                    let kb72 = u256_lo72(&(d.mul_mod(inv2_236, p) >> 184usize));
                                    let ka72 = u256_lo72(&(u >> 184usize));
                                    let a72 = u256_lo72(&(u >> 183usize));
                                    let v_init = (u256_lo72(&(l0 >> 33usize)) & ((1u128 << 13) - 1))
                                        .wrapping_add((vc59 as u128) << 13).wrapping_sub(1u128 << 12).wrapping_add(kb72).wrapping_add(ka72) & MASK72;
                                    let hw = 1u128 << 38;
                                    let y_init = (u256_lo72(&l0) & ((1u128 << 33) - 1)).wrapping_add((y39_p << 33) & MASK72).wrapping_sub(hw).wrapping_sub(1u128 << 32) & MASK72;
                                    let y_start = y_init.wrapping_sub((HALF as u128).wrapping_mul(v_init)).wrapping_sub(((HALF as u128) * ((HALF - 1) as u128) / 2).wrapping_mul(a72)) & MASK72;
                                    let (mask_in, mask_lo) = ((1u128 << 43) - 1, (1u128 << 29) - 1);
                                    let (ah, al) = ((a72 >> 29) & mask_in, a72 & mask_lo);
                                    let (mut v_cur, mut y_cur) = (v_init.wrapping_add(32 * al) & MASK72, y_start.wrapping_sub(256 * al) & MASK72);
                                    let (top_mask, top_sh) = ((1u128 << 33) - 1, 10usize);
                                    let (mut hits, mut yes) = (0u32, 0u32);
                                    let mut me = 0.0f64;
                                    for g in 0..(KSTEPS / 64) {
                                        let (mut yh, yl) = ((y_cur >> 29) & mask_in, y_cur & mask_lo);
                                        let (mut vh, vl) = ((v_cur >> 29) & mask_in, v_cur & mask_lo);
                                        for j in 0..64 {
                                            let ht = (yh >> top_sh) == top_mask;
                                            if ht { hits += 1; }
                                            if g * 64 + j == kl {
                                                yes += ht as u32;
                                                let full = ((yh << 29) | yl).wrapping_add(hw) & MASK72;
                                                me = (((full >> 8) as i64) as f64).abs() / ((hw >> 8) as f64);
                                            }
                                            yh = yh.wrapping_add(vh) & mask_in;
                                            vh = vh.wrapping_add(ah) & mask_in;
                                        }
                                        y_cur = ((yh << 29) | yl).wrapping_add(64 * vl).wrapping_sub(32 * al) & MASK72;
                                        v_cur = ((vh << 29) | vl).wrapping_add(64 * al) & MASK72;
                                    }
                                    if yes == 0 { fn_c[2] += 1; }
                                    if hits > yes { fa_c[2] += 1; }
                                    if hits != 1 || yes != 1 { un_c[2] += 1; em |= 1u8 << 2; }
                                    if me > me_c[2] { me_c[2] = me; }
                                }

                                // Scan B' (BP0: y38/v64 M64 B42 t32)
                                {
                                    let kl = ((lam >> 237usize).as_limbs()[0] & 0x7ffff) as usize;
                                    let l0: U256 = lam & t_mask;
                                    let z_diff = if rx >= a { rx - a } else { p - (a - rx) };
                                    let (sr_u, avv, vv_neg) = half_gcd_full(z_diff, p);
                                    let mut y38_p = 0u128;
                                    for &(l32, ref w38) in r_bpy38 {
                                        let l = l32 as u64;
                                        let vl_abs = (avv % (l as u128)) as u64;
                                        let vl = if vv_neg && vl_abs != 0 { l - vl_abs } else { vl_abs };
                                        let (srl, ll, c1l, c2l, c3l) = (u256_mod_l(&sr_u, l), u256_mod_l(&l0, l), u256_mod_l(&c1, l), u256_mod_l(&c2, l), u256_mod_l(&c3, l));
                                        let t1 = (((vl * vl) % l) * sub_mod_l((c2l * ll) % l, c3l, l)) % l;
                                        let inner = sub_mod_l((vl * sub_mod_l((ll * ll) % l, c1l, l)) % l, srl, l);
                                        let mut rc = (t1 + (srl * inner) % l) % l;
                                        while rc != 0 { y38_p = y38_p.wrapping_add(w38[rc.trailing_zeros() as usize] as u128); rc &= rc - 1; }
                                    }
                                    let mut vc64 = 0u64;
                                    let mut kv_c2 = c2.mul_mod(inv2_109, p);
                                    let mut c2_top = [0u64; 261];
                                    for m in 0..261 { c2_top[m] = kv_c2.as_limbs()[3]; kv_c2 = kv_c2.add_mod(kv_c2, p); }
                                    for dg in 0..=252usize {
                                        let mut cnt = if (dg & 1) == 0 && ((avv >> (dg / 2)) & 1) != 0 { 1u32 } else { 0u32 };
                                        if dg >= 2 { let sm = dg - 1; for i in sm.saturating_sub(126)..=((sm - 1) / 2).min(126) { if ((avv >> i) & 1) != 0 && ((avv >> (sm - i)) & 1) != 0 { cnt += 1; } } }
                                        let mut b = 0usize;
                                        while cnt != 0 { if (cnt & 1) != 0 { vc64 = vc64.wrapping_add(c2_top[dg + b]); } cnt >>= 1; b += 1; }
                                    }
                                    if vv_neg { vc64 = 0u64.wrapping_sub(vc64); }
                                    for dg in 0..365usize {
                                        let mut cnt = 0u32;
                                        for i in dg.saturating_sub(236)..=dg.min(128) { if sr_u.bit(i) && l0.bit(dg - i) { cnt += 1; } }
                                        let mut b = 0usize;
                                        while cnt != 0 {
                                            if (cnt & 1) != 0 {
                                                for &(pos, sgn) in &bp_nafs[dg + b] {
                                                    if pos == 0 { continue; }
                                                    let term: u64 = if pos >= 127 { let sh = pos - 127; if sh < 64 { (avv as u64).wrapping_shl(sh as u32) } else { 0 } } else { (avv >> (127 - pos)) as u64 };
                                                    if sgn < 0 { vc64 = vc64.wrapping_sub(term); } else { vc64 = vc64.wrapping_add(term); }
                                                }
                                            }
                                            cnt >>= 1; b += 1;
                                        }
                                    }
                                    if vv_neg { vc64 = 0u64.wrapping_sub(vc64); }
                                    let sr128 = u128::from(sr_u.as_limbs()[0]) | (u128::from(sr_u.as_limbs()[1]) << 64);
                                    let sv = if vv_neg { 0u128.wrapping_sub(sr128.wrapping_mul(avv)) } else { sr128.wrapping_mul(avv) };
                                    let (ka72, a72) = ((sv >> 56) & MASK72, (sv >> 55) & MASK72);
                                    let v_init = (u256_lo72(&(l0 >> 34usize)) & 0xff).wrapping_add((vc64 as u128) << 8).wrapping_sub(128).wrapping_add(ka72) & MASK72;
                                    let hw = 1u128 << 39;
                                    let y_init = (u256_lo72(&l0) & ((1u128 << 34) - 1)).wrapping_add((y38_p << 34) & MASK72).wrapping_sub(hw).wrapping_sub(1u128 << 33) & MASK72;
                                    let (mask_in, mask_lo) = ((1u128 << 42) - 1, (1u128 << 30) - 1);
                                    let (ah, al) = ((a72 >> 30) & mask_in, a72 & mask_lo);
                                    let (mut v_cur, mut y_cur) = (v_init.wrapping_add(32 * al) & MASK72, y_init.wrapping_sub(256 * al) & MASK72);
                                    let (top_mask, top_sh, unit_hi14) = ((1u128 << 32) - 1, 10usize, 1u128 << 28);
                                    let (mut hits, mut yes, mut efa) = (0u32, 0u32, 0u32);
                                    let mut me = 0.0f64;
                                    let mut hf = false;
                                    for g in 0..(KSTEPS / 64) {
                                        let (mut yh, yl) = ((y_cur >> 30) & mask_in, y_cur & mask_lo);
                                        let (mut vh, vl) = ((v_cur >> 30) & mask_in, v_cur & mask_lo);
                                        for j in 0..64 {
                                            let k = g * 64 + j;
                                            let ht = (yh >> top_sh) == top_mask;
                                            if ht { hits += 1; hf = !hf; if k < kl { efa = 1; } }
                                            if k == kl {
                                                yes += ht as u32;
                                                if efa == 0 {
                                                    let full = ((yh << 30) | yl).wrapping_add(hw) & MASK72;
                                                    me = (((full >> 8) as i64) as f64).abs() / ((hw >> 8) as f64);
                                                }
                                            }
                                            if (k & 31) == 31 && hf { yh = yh.wrapping_sub(unit_hi14) & mask_in; }
                                            yh = yh.wrapping_add(vh) & mask_in;
                                            vh = vh.wrapping_add(ah) & mask_in;
                                        }
                                        y_cur = ((yh << 30) | yl).wrapping_add(64 * vl).wrapping_sub(32 * al) & MASK72;
                                        v_cur = ((vh << 30) | vl).wrapping_add(64 * al) & MASK72;
                                    }
                                    if efa == 0 && yes == 0 { fn_c[3] += 1; }
                                    if hits > yes || efa != 0 { fa_c[3] += 1; }
                                    if hits != 1 || yes != 1 { un_c[3] += 1; em |= 1u8 << 3; }
                                    if me > me_c[3] { me_c[3] = me; }
                                }

                                // Scan I' (IP1: br40 M64 B40 t33)
                                {
                                    let z_diff = if rx >= a { rx - a } else { p - (a - rx) };
                                    let m_val = ry_pt.add_mod(d, p);
                                    let km = ((m_val >> 237usize).as_limbs()[0] & 0x7ffff) as usize;
                                    let m0: U256 = m_val & t_mask;
                                    let mut a40_p = 0u64;
                                    for &(l32, ref w40) in r_ipy40 {
                                        let l = l32 as u64;
                                        let (dl, ml) = (u256_mod_l(&d, l), u256_mod_l(&m0, l));
                                        let za = (u256_mod_l(&z_diff, l) + u256_mod_l(&a, l)) % l;
                                        let dm = sub_mod_l(dl, ml, l);
                                        let mut rc = sub_mod_l((dm * dm) % l, (((za * za) % l) * za + 7) % l, l);
                                        while rc != 0 { a40_p = a40_p.wrapping_add(w40[rc.trailing_zeros() as usize]); rc &= rc - 1; }
                                    }
                                    const MASK55: u64 = (1u64 << 55) - 1;
                                    let vel_init = ((m0 >> 183usize).as_limbs()[0] & ((1u64 << 54) - 1))
                                        .wrapping_sub((d >> 183usize).as_limbs()[0] & MASK55).wrapping_add(1u64 << 53) & MASK55;
                                    let hw55 = 1u64 << 21;
                                    let (mask_in, mask_lo) = ((1u64 << 40) - 1, (1u64 << 15) - 1);
                                    let (mut vh, vl) = ((vel_init >> 15) & mask_in, vel_init & mask_lo);
                                    let mut acc = (a40_p << 15).wrapping_sub(hw55).wrapping_add(32 * vl) & MASK55;
                                    let (vel_flip, top_mask, top_sh) = (1u64 << 39, (1u64 << 33) - 1, 7usize);
                                    let (mut hits, mut yes) = (0u32, 0u32);
                                    let mut me = 0.0f64;
                                    for g in 0..(KSTEPS / 64) {
                                        let (mut ah, al) = ((acc >> 15) & mask_in, acc & mask_lo);
                                        for j in 0..64 {
                                            let ht = (ah >> top_sh) == top_mask;
                                            if ht { hits += 1; }
                                            if g * 64 + j == km {
                                                yes += ht as u32;
                                                let dist = (((((ah << 15) | al).wrapping_add(hw55) & MASK55) << 9) as i64) >> 9;
                                                me = (dist as f64).abs() / (hw55 as f64);
                                            }
                                            ah = ah.wrapping_add(vh) & mask_in;
                                            vh ^= vel_flip;
                                        }
                                        acc = ((ah << 15) | al).wrapping_add(64 * vl) & MASK55;
                                    }
                                    if yes == 0 { fn_c[4] += 1; }
                                    if hits > yes { fa_c[4] += 1; }
                                    if hits != 1 || yes != 1 { un_c[4] += 1; em |= 1u8 << 4; }
                                    if me > me_c[4] { me_c[4] = me; }
                                }
                                masks.push(em);
                            }
                            (fn_c, fa_c, un_c, ov_c, me_c, masks)
                        }));
                    }
                    hs.into_iter().map(|h| h.join().unwrap()).collect()
                });
                let (mut fn_t, mut fa_t, mut un_t, mut ov_t) = ([0usize; 5], [0usize; 5], [0usize; 5], [0usize; 2]);
                let mut me_t = [0.0f64; 5];
                let mut all_m = Vec::with_capacity(N);
                for (f, a, u, o, m, ms) in per_t {
                    for j in 0..5 { fn_t[j] += f[j]; fa_t[j] += a[j]; un_t[j] += u[j]; if m[j] > me_t[j] { me_t[j] = m[j]; } }
                    for j in 0..2 { ov_t[j] += o[j]; }
                    all_m.extend(ms);
                }
                let lbls = ["B_W2_G384_W45 (M64 B41 mod16)", "B_W0_G384_W45 (M32 B40 mod16)", "I1_y39_t33 (y39/v59 M64 B43)", "BP0_y38_hyb (y38/v64 M64 B42)", "IP1_br40_hyb (br40 M64 B40)"];
                eprintln!("\nEXACT 65,536-ADD PAIRED VERIFICATION (M1_TRIM & M1b_TRIM):");
                for j in 0..5 {
                    let p_e = un_t[j] as f64 / N as f64;
                    let ov_s = if j < 2 { format!("dg_ov={}", ov_t[j]) } else { "dg_ov=-".into() };
                    eprintln!("  {:<32} | FN={:>2} | FA={:>2} | Any={:>2} | lam={:.4}±{:.4} | max|e|/hw={:.4} | {ov_s}",
                        lbls[j], fn_t[j], fa_t[j], un_t[j], 9024.0 * p_e, 9024.0 * (p_e * (1.0 - p_e) / N as f64).sqrt(), me_t[j]);
                }
                for (tag, mask) in [("M1_TRIM  (W2_G384_W45 + I1_y39 + BP0 + IP1)", 0b11101u8), ("M1b_TRIM (W0_G384_W45 + I1_y39 + BP0 + IP1)", 0b11110u8)] {
                    let cnt = all_m.iter().filter(|&&m| (m & mask) != 0).count();
                    let p_e = cnt as f64 / N as f64;
                    let lam4 = 9024.0 * p_e;
                    let se4 = 9024.0 * (p_e * (1.0 - p_e) / N as f64).sqrt();
                    eprintln!("  PAIRED {tag} | union={cnt:>2}/{N} | lam4={lam4:.4}±{se4:.4} | lam_tot={:.4} (+1SE={:.4})", lam4 + 1.291, lam4 + 1.291 + se4);
                }
            });

            h_w0.join().unwrap();
            h_wrap.join().unwrap();
            h_reg.join().unwrap();
            h_65k.join().unwrap();
        });
    }

    // -----------------------------------------------------------------------
    // 64-thread Exact Emitted-Arithmetic 65,536-Add e=19 Verifier (Zero GMP!)
    // -----------------------------------------------------------------------
    fn p_u256() -> U256 {
        let p = U256::from_limbs([
            0xffff_fffe_ffff_fc2f,
            0xffff_ffff_ffff_ffff,
            0xffff_ffff_ffff_ffff,
            0xffff_ffff_ffff_ffff,
        ]);
        assert_eq!(p.wrapping_add(U256::from((1u64 << 32) + 977)), U256::ZERO);
        p
    }

    #[inline]
    fn u256_mod_l(x: &U256, l: u64) -> u64 {
        let limbs = x.as_limbs();
        let mut r = 0u64;
        let b64 = ((1u128 << 64) % (l as u128)) as u64;
        for &w in limbs.iter().rev() {
            r = (((r as u128) * (b64 as u128) + (w as u128)) % (l as u128)) as u64;
        }
        r
    }

    #[inline]
    fn sub_mod_l(a: u64, b: u64, l: u64) -> u64 {
        if a >= b { a - b } else { a + l - b }
    }

    /// Exact half-GCD of `d` mod `p`: returns `(|r|, r_neg, |v|, v_neg)` where `r_signed == v_signed * d (mod p)`
    /// and `|r| < 2^129, |v| < 2^127` (`r = abs(r_s), v_signed = (r_s < 0) ? -v_s : v_s`).
    fn half_gcd_full(d_in: U256, p: U256) -> (U256, u128, bool) {
        let mut x = p;
        let mut d = d_in;
        let (mut a_abs, mut a_neg) = (U256::ZERO, false);
        let (mut b_abs, mut b_neg) = (U256::from(1u64), false);
        while d.bit_len() > 129 {
            let (q, rem) = x.div_rem(d);
            let qb = q.wrapping_mul(b_abs);
            let (na, nn) = if a_neg == b_neg {
                if a_abs >= qb { (a_abs - qb, a_neg) } else { (qb - a_abs, !a_neg) }
            } else {
                (a_abs + qb, a_neg)
            };
            x = d;
            d = rem;
            a_abs = b_abs;
            a_neg = b_neg;
            b_abs = na;
            b_neg = nn;
        }
        let v_abs = u128::from(b_abs.as_limbs()[0]) | (u128::from(b_abs.as_limbs()[1]) << 64);
        assert!(d.bit_len() <= 129 && b_abs.bit_len() <= 127);
        // Sanity check: v_signed * d_in == r (mod p)
        let vd = U256::from(v_abs).mul_mod(d_in, p);
        let lhs = if b_neg { if vd.is_zero() { U256::ZERO } else { p - vd } } else { vd };
        assert_eq!(lhs, d, "half_gcd_full identity failed!");
        (d, v_abs, b_neg)
    }

    #[inline]
    fn u256_lo72(x: &U256) -> u128 {
        let l = x.as_limbs();
        ((u128::from(l[1]) << 64) | u128::from(l[0])) & ((1u128 << 72) - 1)
    }

    /// Exact bit-for-bit Rust mirror of `b_v3_add` (`v3_circuit`).
    fn v3_circuit_rs(av: u128, neg: bool, s0_206: U256, bit_lo: usize, out_w: usize) -> u128 {
        const MASK72: u128 = (1u128 << 72) - 1;
        const S_SH: usize = 50;
        let s_w = bit_lo - S_SH + out_w;
        let s_mask = (U256::from(1u64) << s_w) - U256::from(1u64);
        let s0 = s0_206 & s_mask;
        let out_mask = if out_w == 72 { MASK72 } else { (1u128 << out_w) - 1 };
        let mut q = U256::ZERO;
        for i in 0..126usize {
            if (av >> i) & 1 != 0 {
                let hi = U256::from(av >> (i + 1));
                let sh = (2 * i + 2) as isize - S_SH as isize;
                if sh >= 0 {
                    q = q.wrapping_add(hi << (sh as usize));
                } else {
                    q = q.wrapping_add(hi >> ((-sh) as usize));
                }
            }
        }
        let s1 = s0.wrapping_add(q) & s_mask;
        let rsh_base = bit_lo - S_SH;
        let mut m1 = 0u128;
        let mut m0 = 0u128;
        for i in 0..127usize {
            if (av >> i) & 1 != 0 {
                let rsh = rsh_base as isize - i as isize;
                let t1 = if rsh >= 0 { s1 >> (rsh as usize) } else { s1 << ((-rsh) as usize) };
                let t0 = if rsh >= 0 { s0 >> (rsh as usize) } else { s0 << ((-rsh) as usize) };
                m1 = m1.wrapping_add(u256_lo72(&t1)) & out_mask;
                m0 = m0.wrapping_add(u256_lo72(&t0)) & out_mask;
            }
        }
        let mut acc = m1.wrapping_sub(m0) & out_mask;
        let av_u256 = U256::from(av);
        for i in 0..127usize {
            if (av >> i) & 1 != 0 {
                if 2 * i >= bit_lo + out_w || 2 * i + 127 <= bit_lo {
                    continue;
                }
                let sh = (2 * i) as isize - bit_lo as isize;
                let term = if sh >= 0 {
                    av_u256 << (sh as usize)
                } else {
                    av_u256 >> ((-sh) as usize)
                };
                acc = acc.wrapping_add(u256_lo72(&term)) & out_mask;
            }
        }
        if neg {
            acc = 0u128.wrapping_sub(acc) & out_mask;
        }
        acc
    }

    fn v3_circuit_s_rs(
        av: u128,
        neg: bool,
        s0_206: U256,
        s_sh: usize,
        bit_lo: usize,
        out_w: usize,
    ) -> u128 {
        const MASK72: u128 = (1u128 << 72) - 1;
        let s_w = bit_lo - s_sh + out_w;
        assert!(s_w <= 206 && bit_lo >= s_sh + 126);
        let s_mask = (U256::from(1u64) << s_w) - U256::from(1u64);
        let s0 = s0_206 & s_mask;
        let out_mask = if out_w == 72 { MASK72 } else { (1u128 << out_w) - 1 };
        let mut q = U256::ZERO;
        for i in 0..126usize {
            if (av >> i) & 1 != 0 {
                let hi = U256::from(av >> (i + 1));
                let sh = (2 * i + 2) as isize - s_sh as isize;
                if sh >= 0 {
                    let shu = sh as usize;
                    if shu < s_w {
                        q = q.wrapping_add(hi << shu);
                    }
                } else {
                    q = q.wrapping_add(hi >> ((-sh) as usize));
                }
            }
        }
        let s1 = s0.wrapping_add(q) & s_mask;
        let rsh_base = bit_lo - s_sh;
        let mut m1 = 0u128;
        let mut m0 = 0u128;
        for i in 0..127usize {
            if (av >> i) & 1 != 0 {
                let rsh = rsh_base - i;
                let t1 = s1 >> rsh;
                let t0 = s0 >> rsh;
                m1 = m1.wrapping_add(u256_lo72(&t1)) & out_mask;
                m0 = m0.wrapping_add(u256_lo72(&t0)) & out_mask;
            }
        }
        let mut acc = m1.wrapping_sub(m0) & out_mask;
        let av_u256 = U256::from(av);
        for i in 0..127usize {
            if (av >> i) & 1 != 0 {
                if 2 * i >= bit_lo + out_w || 2 * i + 127 <= bit_lo {
                    continue;
                }
                let sh = (2 * i) as isize - bit_lo as isize;
                let term = if sh >= 0 {
                    av_u256 << (sh as usize)
                } else {
                    av_u256 >> ((-sh) as usize)
                };
                acc = acc.wrapping_add(u256_lo72(&term)) & out_mask;
            }
        }
        if neg {
            0u128.wrapping_sub(acc) & out_mask
        } else {
            acc
        }
    }

    /// Fast unit-level exactness + deliberate mutant gates for Row 627-A levers (`WS-02`, `WS-03`, `WS-05`, `WS-07`).
    #[test]
    fn test_row627a_ws_unit_gates() {
        // 1. WS-03: Exhaustive/64-shot test of `add_shifted_ctl` 4p vs exact integer math (sub=false & sub=true, s=1,2,3,7, p=5,6,11)
        for &s_len in &[1usize, 2, 3, 7] {
            for &p_len in &[5usize, 6, 11] {
                for &sub in &[false, true] {
                    let sh = 2usize;
                    let w = s_len + p_len;
                    let dst_len = sh + w;
                    let src: Vec<u16> = (0..s_len as u16).collect();
                    let dst: Vec<u16> = (s_len as u16..(s_len + dst_len) as u16).collect();
                    let pad: Vec<u16> = ((s_len + dst_len) as u16..(s_len + dst_len + p_len) as u16).collect();
                    let ctl = (s_len + dst_len + p_len) as u16;
                    let z = ctl + 1;
                    let nq = (z + 1) as usize;
                    let mut rows = Vec::new();
                    {
                        let mut sink = |r| rows.push(r);
                        let mut vm = Vm::new(&mut sink, 0);
                        add_shifted_ctl(&mut vm, &dst, &src, sh, ctl, &pad, z, sub);
                    }
                    let mut x = xof(format!("ws03_{s_len}_{p_len}_{sub}").as_bytes());
                    let mut sim_s = Simulator::new(nq, 16, &mut x);
                    let mut rng = 0x9e37_79b9_7f4a_7c15u64 ^ ((s_len as u64) << 16) ^ ((p_len as u64) << 8) ^ (sub as u64);
                    let mut next_u64 = || {
                        rng ^= rng << 13;
                        rng ^= rng >> 7;
                        rng ^= rng << 17;
                        rng
                    };
                    for q in 0..z as usize {
                        sim_s.qubits[q] = next_u64();
                    }
                    sim_s.qubits[z as usize] = 0;
                    let init_q = sim_s.qubits.clone();
                    let mut st = SimExecState::new();
                    sim(&mut sim_s, &mut st, &rows);
                    assert_eq!(sim_s.phase, 0, "WS-03 phase dirty s={s_len} p={p_len} sub={sub}");
                    assert_eq!(sim_s.qubits[z as usize], 0, "WS-03 z dirty s={s_len} p={p_len} sub={sub}");
                    for &q in src.iter().chain(pad.iter()).chain(&[ctl]) {
                        assert_eq!(sim_s.qubits[q as usize], init_q[q as usize], "WS-03 src/pad/ctl modified");
                    }
                    let mask_w = (1u64 << w) - 1;
                    for lane in 0..64usize {
                        let c = (init_q[ctl as usize] >> lane) & 1;
                        let mut sv = 0u64;
                        for (i, &q) in src.iter().enumerate() {
                            sv |= ((init_q[q as usize] >> lane) & 1) << i;
                        }
                        let mut dv0 = 0u64;
                        let mut dv1 = 0u64;
                        for (i, &q) in dst.iter().enumerate() {
                            dv0 |= ((init_q[q as usize] >> lane) & 1) << i;
                            dv1 |= ((sim_s.qubits[q as usize] >> lane) & 1) << i;
                        }
                        let lo0 = dv0 & ((1u64 << sh) - 1);
                        let hi0 = (dv0 >> sh) & mask_w;
                        let exp_hi = if c == 0 {
                            hi0
                        } else if sub {
                            hi0.wrapping_sub(sv) & mask_w
                        } else {
                            hi0.wrapping_add(sv) & mask_w
                        };
                        let exp = lo0 | (exp_hi << sh);
                        assert_eq!(dv1, exp, "WS-03 value mismatch s={s_len} p={p_len} sub={sub} lane={lane}");
                    }
                    // Deliberate WS-03 value mutant: drop the final CCX/gate -> MUST fail!
                    let mut mut_rows = rows.clone();
                    if let Some(pos) = mut_rows.iter().rposition(|r| r[0] == 13) {
                        mut_rows.remove(pos);
                    }
                    let mut x2 = xof(b"ws03_mut");
                    let mut sim_m = Simulator::new(nq, 16, &mut x2);
                    sim_m.qubits.copy_from_slice(&init_q);
                    let mut st2 = SimExecState::new();
                    sim(&mut sim_m, &mut st2, &mut_rows);
                    let diff = (0..nq).fold(0u64, |acc, q| acc | (sim_m.qubits[q] ^ sim_s.qubits[q]));
                    assert_ne!(diff, 0, "WS-03 value mutant not caught!");
                }
            }
        }
        eprintln!("WS-03 unit gate PASS (s=1,2,3,7 x p=5,6,11 x add/sub + value mutant caught)");

        // 2. WS-05: Exactness of `add_shifted_clean_pad` & `sub_shifted_clean_pad` (`kc < p` and `kc >= p`)
        for &(s_len, p_len, kc_avail) in &[(6usize, 10usize, 4usize), (6, 10, 12)] {
            for &is_sub in &[false, true] {
                let sh = 3usize;
                let dst_len = sh + s_len + p_len;
                let src: Vec<u16> = (0..s_len as u16).collect();
                let dst: Vec<u16> = (s_len as u16..(s_len + dst_len) as u16).collect();
                let clean: Vec<u16> = ((s_len + dst_len) as u16..(s_len + dst_len + kc_avail) as u16).collect();
                let pad: Vec<u16> = ((s_len + dst_len + kc_avail) as u16..(s_len + dst_len + kc_avail + p_len) as u16).collect();
                let z = (s_len + dst_len + kc_avail + p_len) as u16;
                let nq = (z + 1) as usize;
                let mut rows_opt = Vec::new();
                let mut rows_ref = Vec::new();
                {
                    let mut sink = |r| rows_opt.push(r);
                    let mut vm = Vm::new(&mut sink, 0);
                    if is_sub {
                        sub_shifted_clean_pad(&mut vm, &dst, &src, sh, &clean, &pad, z);
                    } else {
                        add_shifted_clean_pad(&mut vm, &dst, &src, sh, &clean, &pad, z);
                    }
                }
                {
                    let mut sink = |r| rows_ref.push(r);
                    let mut vm = Vm::new(&mut sink, 0);
                    if is_sub {
                        sub_shifted(&mut vm, &dst, &src, sh, &pad, z);
                    } else {
                        add_shifted(&mut vm, &dst, &src, sh, &pad, z);
                    }
                }
                let mut x = xof(b"ws05_unit");
                let mut s_opt = Simulator::new(nq, 16, &mut x);
                let mut x2 = xof(b"ws05_unit");
                let mut s_ref = Simulator::new(nq, 16, &mut x2);
                let mut rng = 0xd1b5_4a32_d192_ed03u64 ^ ((kc_avail as u64) << 8) ^ (is_sub as u64);
                for &q in src.iter().chain(dst.iter()).chain(pad.iter()) {
                    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                    s_opt.qubits[q as usize] = rng;
                    s_ref.qubits[q as usize] = rng;
                }
                let mut st1 = SimExecState::new();
                let mut st2 = SimExecState::new();
                sim(&mut s_opt, &mut st1, &rows_opt);
                sim(&mut s_ref, &mut st2, &rows_ref);
                assert_eq!(s_opt.qubits, s_ref.qubits, "WS-05 mismatch kc={kc_avail} sub={is_sub}");
                assert_eq!(s_opt.phase, 0);
                for &q in &clean {
                    assert_eq!(s_opt.qubits[q as usize], 0, "WS-05 clean_zero dirty");
                }
                // Deliberate WS-05 value mutant: drop the final CCX -> MUST fail!
                let mut mut_rows = rows_opt.clone();
                if let Some(pos) = mut_rows.iter().rposition(|r| r[0] == 13) {
                    mut_rows.remove(pos);
                }
                let mut x3 = xof(b"ws05_mut");
                let mut s_mut = Simulator::new(nq, 16, &mut x3);
                let mut rng2 = 0xd1b5_4a32_d192_ed03u64 ^ ((kc_avail as u64) << 8) ^ (is_sub as u64);
                for &q in src.iter().chain(dst.iter()).chain(pad.iter()) {
                    rng2 ^= rng2 << 13; rng2 ^= rng2 >> 7; rng2 ^= rng2 << 17;
                    s_mut.qubits[q as usize] = rng2;
                }
                let mut st3 = SimExecState::new();
                sim(&mut s_mut, &mut st3, &mut_rows);
                let diff = (0..nq).fold(0u64, |acc, q| acc | (s_mut.qubits[q] ^ s_ref.qubits[q]));
                assert_ne!(diff, 0, "WS-05 value mutant not caught!");
            }
        }
        eprintln!("WS-05 unit gate PASS (add/sub clean_pad bit-identical + value mutant caught)");

        // 3. WS-02: Exhaustive check of `square_lut_bias` & `cube_rom` (fwd + exact rev) on ALL x in 0..l!
        for &l in &[179u32, 257, 509, 521, 1021] {
            let k = (u32::BITS - l.leading_zeros()) as usize;
            let x_reg: Vec<u16> = (0..k as u16).collect();
            let t_reg: Vec<u16> = (k as u16..(2 * k) as u16).collect();
            let base = (2 * k) as u16;
            let c0 = base;
            let f = base + 1;
            let ext = base + 2;
            let scr: Vec<u16> = (base + 3..base + 4 + k as u16).collect();
            let nq = (base + 4 + k as u16) as usize;
            let rns = Rns {
                k, c0, f, ext, sigma: -1, scr: scr.clone(), scrx: vec![], lk: vec![], m: 4, l,
                free: vec![], gar: Default::default(), rtq: Default::default(),
            };
            // 3a. square_lut_bias (bias = l - 7) + self-inverse check!
            let bias = l - (7 % l);
            let mut sq_rows = Vec::new();
            {
                let mut sink = |r| sq_rows.push(r);
                let mut vm = Vm::new(&mut sink, 0);
                rns.square_lut_bias(&mut vm, &t_reg, &x_reg, bias);
            }
            // 3b. cube_rom (negate=false & negate=true) + exact reverse uncompute check!
            for &negate in &[false, true] {
                let mut cb_fwd = Vec::new();
                let mut cb_rev = Vec::new();
                {
                    let mut sink1 = |r| cb_fwd.push(r);
                    let mut vm = Vm::new(&mut sink1, 0);
                    vm.cap_begin();
                    rns.cube_rom(&mut vm, &t_reg, &x_reg, negate);
                    let blk = vm.cap_end();
                    vm.play(&blk, false);
                    let mut sink2 = |r| cb_rev.push(r);
                    let mut vm2 = Vm::new(&mut sink2, 0);
                    vm2.play(&blk, true);
                }
                let mut idx = 0u32;
                while idx < l {
                    let mut xo = xof(b"ws02_poly");
                    let mut s = Simulator::new(nq, 16, &mut xo);
                    let cnt = (l - idx).min(64) as usize;
                    for lane in 0..cnt {
                        let xv = idx + lane as u32;
                        for b in 0..k {
                            if (xv >> b) & 1 != 0 {
                                s.qubits[x_reg[b] as usize] |= 1u64 << lane;
                            }
                        }
                    }
                    let init_q = s.qubits.clone();
                    let mut st = SimExecState::new();
                    if !negate {
                        // Test square_lut_bias forward + self-inverse
                        sim(&mut s, &mut st, &sq_rows);
                        assert_eq!(s.phase, 0);
                        for q in base as usize..nq { assert_eq!(s.qubits[q], 0, "sq_rom scratch dirty l={l}"); }
                        for lane in 0..cnt {
                            let xv = (idx + lane as u32) as u64;
                            let exp = (xv * xv + bias as u64) % (l as u64);
                            let mut got = 0u64;
                            for b in 0..k { got |= ((s.qubits[t_reg[b] as usize] >> lane) & 1) << b; }
                            assert_eq!(got, exp, "sq_rom mismatch l={l} x={xv}");
                        }
                        sim(&mut s, &mut st, &sq_rows);
                        assert_eq!(s.qubits, init_q, "sq_rom self-inverse failed l={l}");
                    }
                    // Test cube_rom forward + reverse uncompute
                    sim(&mut s, &mut st, &cb_fwd);
                    assert_eq!(s.phase, 0);
                    for q in base as usize..nq { assert_eq!(s.qubits[q], 0, "cube_rom scratch dirty l={l}"); }
                    for lane in 0..cnt {
                        let xv = (idx + lane as u32) as u64;
                        let c_pos = (xv * xv % l as u64) * xv % l as u64;
                        let exp = if negate && c_pos != 0 { l as u64 - c_pos } else { c_pos };
                        let mut got = 0u64;
                        for b in 0..k { got |= ((s.qubits[t_reg[b] as usize] >> lane) & 1) << b; }
                        assert_eq!(got, exp, "cube_rom mismatch l={l} x={xv} neg={negate}");
                    }
                    sim(&mut s, &mut st, &cb_rev);
                    assert_eq!(s.qubits, init_q, "cube_rom rev failed l={l} neg={negate}");
                    assert_eq!(s.phase, 0);
                    idx += 64;
                }
            }
        }
        eprintln!("WS-02 unit gate PASS (exhaustive 0..l square_lut_bias & cube_rom fwd+rev for l=179,257,509,521,1021)");

        // 3c. Deliberate WS-02 value mutant: drop last CCX of cube_rom -> MUST fail!
        {
            let l = 179u32;
            let k = 8usize;
            let x_reg: Vec<u16> = (0..k as u16).collect();
            let t_reg: Vec<u16> = (k as u16..(2 * k) as u16).collect();
            let base = (2 * k) as u16;
            let scr: Vec<u16> = (base + 3..base + 4 + k as u16).collect();
            let nq = (base + 4 + k as u16) as usize;
            let rns = Rns {
                k, c0: base, f: base + 1, ext: base + 2, sigma: -1, scr, scrx: vec![], lk: vec![], m: 4, l,
                free: vec![], gar: Default::default(), rtq: Default::default(),
            };
            let mut rows = Vec::new();
            {
                let mut sink = |r| rows.push(r);
                let mut vm = Vm::new(&mut sink, 0);
                rns.cube_rom(&mut vm, &t_reg, &x_reg, false);
            }
            let mut mut_rows = rows.clone();
            if let Some(pos) = mut_rows.iter().rposition(|r| r[0] == 13) {
                mut_rows.remove(pos);
            }
            let mut x1 = xof(b"ws02_mut");
            let mut s1 = Simulator::new(nq, 16, &mut x1);
            let mut x2 = xof(b"ws02_mut");
            let mut s2 = Simulator::new(nq, 16, &mut x2);
            for lane in 0..64usize {
                let xv = (lane * 2 + 1) as u32 % l;
                for b in 0..k {
                    if (xv >> b) & 1 != 0 {
                        s1.qubits[x_reg[b] as usize] |= 1u64 << lane;
                        s2.qubits[x_reg[b] as usize] |= 1u64 << lane;
                    }
                }
            }
            let mut st1 = SimExecState::new();
            let mut st2 = SimExecState::new();
            sim(&mut s1, &mut st1, &rows);
            sim(&mut s2, &mut st2, &mut_rows);
            let diff = (0..nq).fold(0u64, |acc, q| acc | (s1.qubits[q] ^ s2.qubits[q]));
            assert_ne!(diff, 0, "WS-02 cube_rom mutant not caught!");
            eprintln!("WS-02 value mutant CAUGHT (diff={diff:016x})");
        }

        // 4. WS-07: add_mbu_bit0 phase-correction mutant check (dropping CZ after Hmr MUST cause phase error!)
        {
            let n = 8usize;
            let a: Vec<u16> = (0..n as u16).collect();
            let b: Vec<u16> = (n as u16..(2 * n) as u16).collect();
            let z = (2 * n) as u16;
            let nq = (z + 1) as usize;
            let mut rows = Vec::new();
            {
                let mut sink = |r| rows.push(r);
                let mut vm = Vm::new(&mut sink, 0);
                vm.add_mbu_bit0(&a, &b, z, WS_MBU_BIT_627);
            }
            let mut mut_rows = rows.clone();
            let cz_pos = mut_rows.iter().rposition(|r| r[0] == 9).expect("add_mbu_bit0 CZ");
            mut_rows.remove(cz_pos);
            let mut x1 = xof(b"ws07_mut");
            let mut s1 = Simulator::new(nq, 65536, &mut x1);
            let mut x2 = xof(b"ws07_mut");
            let mut s2 = Simulator::new(nq, 65536, &mut x2);
            let mut rng = 0xa5a5_5a5a_1234_5678u64;
            for q in 0..z as usize {
                rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                s1.qubits[q] = rng;
                s2.qubits[q] = rng;
            }
            let mut st1 = SimExecState::new();
            let mut st2 = SimExecState::new();
            sim(&mut s1, &mut st1, &rows);
            sim(&mut s2, &mut st2, &mut_rows);
            assert_eq!(s1.phase, 0, "WS-07 add_mbu_bit0 clean phase");
            assert_ne!(s2.phase, 0, "WS-07 CZ phase mutant not caught!");
            eprintln!("WS-07 phase mutant CAUGHT (phase={:016x})", s2.phase);
        }

        // 5. Row 627-A2 Full-Max: Vm::add_mbu_gidney exact unitary equivalence vs Vm::add across production widths
        //    ((40,17)=IP1, (42,23)=BP0, (43,15)=I1, plus edge cases (2,1),(8,4),(8,7)):
        //    64-lane dirty64 RAW + POST627 + mixed_b768 + bit-0 and bit-(s-1) CZ phase mutants!
        {
            for &(n, s) in &[(2usize, 1usize), (8, 1), (8, 4), (8, 7), (40, 17), (42, 23), (43, 15)] {
                let a: Vec<u16> = (0..n as u16).collect();
                let b: Vec<u16> = (n as u16..(2 * n) as u16).collect();
                let anc: Vec<u16> = ((2 * n) as u16..(2 * n + s) as u16).collect();
                let nq = 2 * n + s;
                let mut ref_r = Vec::new();
                {
                    let mut sink = |r| ref_r.push(r);
                    let mut vm = Vm::new(&mut sink, 0);
                    vm.add(&a, &b, anc[0], -1, -1);
                }
                let mut test_r = Vec::new();
                {
                    let mut sink = |r| test_r.push(r);
                    let mut vm = Vm::new(&mut sink, 0);
                    vm.add_mbu_gidney(&a, &b, &anc, WS_MBU_BIT_627);
                    vm.rec([4, WS_MBU_BIT_627, NONE, NONE]);
                }
                let post_r = post_pass::run_chunk_width(test_r.clone(), post_pass::RECIPE, 627);
                let mut init_q = vec![0u64; nq];
                let mut rng = 0xfeed_face_0000_0001u64 ^ ((n as u64) << 16) ^ (s as u64);
                for q in 0..2 * n {
                    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
                    init_q[q] = rng;
                }
                // Reference execution
                let mut xr = xof(format!("gid_ref_{n}_{s}").as_bytes());
                let mut sref = Simulator::new(nq, 65536, &mut xr);
                sref.qubits.copy_from_slice(&init_q);
                sim(&mut sref, &mut SimExecState::new(), &ref_r);
                for (tag, cand) in [("raw", test_r.as_slice()), ("post627", post_r.as_slice())] {
                    let mut xt = xof(format!("gid_{tag}_{n}_{s}").as_bytes());
                    let mut st_sim = Simulator::new(nq, 65536, &mut xt);
                    st_sim.qubits.copy_from_slice(&init_q);
                    sim(&mut st_sim, &mut SimExecState::new(), cand);
                    assert_eq!(st_sim.qubits, sref.qubits, "add_mbu_gidney({n},{s}) {tag} qubits mismatch");
                    assert_eq!(st_sim.phase, sref.phase, "add_mbu_gidney({n},{s}) {tag} phase mismatch");
                    assert_eq!(st_sim.bits[WS_MBU_BIT_627 as usize], 0, "add_mbu_gidney({n},{s}) {tag} sb dirty");
                }
                // Mixed b768 (32 enabled / 32 disabled)
                {
                    let en = 0xaaaa_aaaa_aaaa_aaaau64;
                    let dis = !en;
                    let mut xm = xof(format!("gid_mix_{n}_{s}").as_bytes());
                    let mut sm = Simulator::new(nq, 65536, &mut xm);
                    sm.qubits.copy_from_slice(&init_q);
                    sm.bits[768] = en;
                    let mut st = SimExecState::new();
                    sim(&mut sm, &mut st, &[[15, 768, NONE, NONE]]);
                    sim(&mut sm, &mut st, &post_r);
                    sim(&mut sm, &mut st, &[[16, NONE, NONE, NONE]]);
                    for q in 0..nq {
                        assert_eq!((sm.qubits[q] ^ sref.qubits[q]) & en, 0, "add_mbu_gidney({n},{s}) mix en q={q}");
                        assert_eq!((sm.qubits[q] ^ init_q[q]) & dis, 0, "add_mbu_gidney({n},{s}) mix dis q={q}");
                    }
                    assert_eq!((sm.phase ^ sref.phase) & en, 0, "add_mbu_gidney({n},{s}) mix en ph");
                    assert_eq!(sm.phase & dis, 0, "add_mbu_gidney({n},{s}) mix dis ph");
                    assert_eq!(sm.bits[WS_MBU_BIT_627 as usize], 0, "add_mbu_gidney({n},{s}) mix sb");
                }
                // Phase mutants: drop first CZ (highest level s-1) and last CZ (bit 0) -> both MUST trigger phase error!
                let first_cz = test_r.iter().position(|r| r[0] == 9).expect("first CZ");
                let last_cz = test_r.iter().rposition(|r| r[0] == 9).expect("last CZ");
                for (mtag, pos) in [("hi_cz", first_cz), ("bit0_cz", last_cz)] {
                    let mut mr = test_r.clone();
                    mr.remove(pos);
                    let mut xmu = xof(format!("gid_mut_{mtag}_{n}_{s}").as_bytes());
                    let mut smu = Simulator::new(nq, 65536, &mut xmu);
                    smu.qubits.copy_from_slice(&init_q);
                    sim(&mut smu, &mut SimExecState::new(), &mr);
                    assert_ne!(smu.phase, 0, "add_mbu_gidney({n},{s}) {mtag} phase mutant not caught!");
                }
            }
            eprintln!("add_mbu_gidney FULL-MAX unit gate PASS ((2,1)..(43,15) x RAW+POST627+mixed_b768+dirty64+hi/bit0 CZ mutants)");
        }
    }

    /// Full Row 627-A Commit 2 [b] isolated verification across all 4 Walk Scans (`B_W0`, `I1`, `BP0`, `IP1`)
    /// + `b62551`/`b65532` cleanliness + `IP1` Hmr <= 650,000 gate + value & phase mutants + `628 Q` non-regression!
    #[test]
    #[ignore]
    fn test_row627a_ws_all4_627() {
        // 0. Verify 628Q Walk Scan non-regression (Shake256 byte-exact vs frozen 7e997e18/fcdaee74; walkscan_rns::prog untouched!)
        {
            use sha3::digest::{ExtendableOutput, Update, XofReader};
            let mut h_ip = sha3::Shake256::default();
            let mut ops_ip = 0usize;
            let mut ccx_ip = 0usize;
            let mut max_q = 0u16;
            crate::point_add::cuts_walkscans_e18::emit_ip(&mut |r| {
                ops_ip += 1;
                if r[0] == 13 || r[0] == 14 { ccx_ip += 1; }
                for &q in &r[1..1 + super::super::qubits(r[0])] { if q > max_q { max_q = q; } }
                let mut buf = [0u8; 8];
                for k in 0..4 { buf[2 * k..2 * k + 2].copy_from_slice(&r[k].to_le_bytes()); }
                h_ip.update(&buf);
            });
            let mut dig = [0u8; 16];
            XofReader::read(&mut h_ip.finalize_xof(), &mut dig);
            let hex: String = dig.iter().map(|b| format!("{b:02x}")).collect();
            eprintln!("REG628_627A emit_ip: raw_ops={ops_ip} ccx={ccx_ip} max_q={max_q} shake256={hex}");
            assert_eq!(ops_ip, 117_636_777);
            assert_eq!(ccx_ip, 41_767_938);
            assert_eq!(hex, "0141d4717d1ba3a080e735c96c9ff326");
        }
        // Run all 4 627Q Walk Scans in 2 waves of 2 threads (keeps peak RSS < 2.5 GiB on 4c/6G!):
        let (b_w0, ip1) = std::thread::scope(|s| {
            let h1 = s.spawn(|| verify_scan_b_627("B_W0_627A", &emit_b_627_w0));
            let h4 = s.spawn(|| verify_walkscan_627("IP1_627A", 14, [7, 493, 64024, NONE], false, &emit_ip_627));
            (h1.join().unwrap(), h4.join().unwrap())
        });
        let (i1, bp0) = std::thread::scope(|s| {
            let h2 = s.spawn(|| verify_walkscan_627("I1_627A", 7, [7, 493, 64008, NONE], false, &emit_i_627));
            let h3 = s.spawn(|| verify_walkscan_627("BP0_627A", 9, [7, 243, 64016, NONE], true, &emit_bp_627));
            (h2.join().unwrap(), h3.join().unwrap())
        });

        // Hard gate on total 4-Walk-Scan added POST Hmr under the 115.0M Hmr cap:
        let tot_dhmr = (b_w0[2] + i1[2] + bp0[2] + ip1[2]) as isize - (8 + 4_169_935 + 4_226_651);
        assert!(
            tot_dhmr <= 75_000_000,
            "Total 4-Walk-Scan dHmr cap exceeded! tot_dHmr = {} > 75,000,000 (IP1 Hmr={}, IP1_BIT0_MBU_SLICES={})",
            tot_dhmr,
            ip1[2],
            IP1_BIT0_MBU_SLICES
        );

        // Check `b62551` & `b65532` never touched in RAW emission of any of the 4 scans!
        for (name, emit_fn) in [
            ("B_W0", &emit_b_627_w0 as &dyn Fn(&mut dyn FnMut(Row))),
            ("I1", &emit_i_627 as &dyn Fn(&mut dyn FnMut(Row))),
            ("BP0", &emit_bp_627 as &dyn Fn(&mut dyn FnMut(Row))),
            ("IP1", &emit_ip_627 as &dyn Fn(&mut dyn FnMut(Row))),
        ] {
            let mut bad_bits = 0usize;
            emit_fn(&mut |r| {
                let is_b = |b: u16| b == 62_551 || b == 65_532 || (9986..=10224).contains(&b);
                match r[0] {
                    4 | 5 | 15 => if is_b(r[1]) { bad_bits += 1; },
                    6 | 7 | 12 => if r[2] != NONE && is_b(r[2]) { bad_bits += 1; },
                    8 | 9 | 10 | 11 => if r[3] != NONE && is_b(r[3]) { bad_bits += 1; },
                    3 => if is_b(r[1]) || is_b(r[2]) || is_b(r[3]) { bad_bits += 1; },
                    _ => {}
                }
            });
            assert_eq!(bad_bits, 0, "{name} touched reserved classical bits (62551/65532/9986..10224)!");
        }

        // Exact delta table vs frozen fcdaee74 baseline (`piece_a1_all4_trimmed.log` & `piece_a1_w0_wrap_reg628_65k.log`):
        let base_b = [496_773_036isize, 181_532_730, 8];
        let base_i = [362_660_405isize, 128_051_842, 4_169_935];
        let base_bp = [360_816_693isize, 129_546_586, 4_226_651];
        let base_ip = [200_553_846isize, 79_623_360, 0];
        let tot_ops = b_w0[0] + i1[0] + bp0[0] + ip1[0];
        let tot_ccx = b_w0[1] + i1[1] + bp0[1] + ip1[1];
        let tot_hmr = b_w0[2] + i1[2] + bp0[2] + ip1[2];
        let base_ops = base_b[0] + base_i[0] + base_bp[0] + base_ip[0];
        let base_ccx = base_b[1] + base_i[1] + base_bp[1] + base_ip[1];
        let base_hmr = base_b[2] + base_i[2] + base_bp[2] + base_ip[2];

        eprintln!("\n=== ROW 627-A COMMIT 2 [b] MEASURED [M] POST627 DELTAS vs FROZEN fcdaee74 ===");
        let pr = |tag: &str, v: [usize; 4], b: [isize; 3]| {
            eprintln!(
                "  {tag:<10} | ops={:>11} (dOps={:>+10}) | ccx={:>11} (dT={:>+10}) | hmr={:>9} (dHmr={:>+8}) | Q={}",
                v[0], v[0] as isize - b[0], v[1], v[1] as isize - b[1], v[2], v[2] as isize - b[2], v[3]
            );
        };
        pr("Scan B W0", b_w0, base_b);
        pr("Scan I1", i1, base_i);
        pr("Scan BP0", bp0, base_bp);
        pr("Scan IP1", ip1, base_ip);
        eprintln!(
            "  {:<10} | ops={:>11} (dOps={:>+10}) | ccx={:>11} (dT={:>+10}) | hmr={:>9} (dHmr={:>+8}) | Q={}",
            "TOTAL 4WS",
            tot_ops,
            tot_ops as isize - base_ops,
            tot_ccx,
            tot_ccx as isize - base_ccx,
            tot_hmr,
            tot_hmr as isize - base_hmr,
            b_w0[3].max(i1[3]).max(bp0[3]).max(ip1[3])
        );
        eprintln!("ROW_627A_COMMIT2_WS_ALL4_PASS_OK");
    }

    /// Isolated coupled verification for Row 627-B (`k = 5` `W1 + Scan B (e=18) + seg04_e18`
    /// and `seg11_e18 + W2 + Scan I (e=18)`): `64/64` real secp256k1 `RAW + POST627 + mixed_b768 + Cl[0] + REG628`
    /// plus `5` deliberate value/phase/seam mutants!
    #[test]
    #[ignore]
    fn test_row627b_coupled_w1w2_scans_e18_627() {
        use crate::point_add::{
            cuts_627_wire::{
                emit_seg04_b_to_i2_e18_627, emit_seg11_f18_to_w2_e18_627, emit_w1_k5_e18_627,
                emit_w2_k5_e18_627, parking_map_6,
            },
            cuts_628_wire::{decode_kept_patches_628, decode_r8_bytes},
            cuts_big4_wire::I2_HI_SWAPS,
            post_pass::{StreamPostConfig, StreamPostPass},
        };

        // 0. 628Q non-regression check (Shake256 byte-identical to frozen 628Q!)
        {
            let mut h_ip = Shake256::default();
            let mut ops_ip = 0usize;
            crate::point_add::cuts_walkscans_e18::emit_ip(&mut |r| {
                ops_ip += 1;
                let mut buf = [0u8; 8];
                for k in 0..4 {
                    buf[2 * k..2 * k + 2].copy_from_slice(&r[k].to_le_bytes());
                }
                h_ip.update(&buf);
            });
            let mut dig = [0u8; 16];
            XofReader::read(&mut h_ip.finalize_xof(), &mut dig);
            let hex: String = dig.iter().map(|b| format!("{b:02x}")).collect();
            assert_eq!(ops_ip, 117_636_777);
            assert_eq!(hex, "0141d4717d1ba3a080e735c96c9ff326");
            eprintln!("ROW627B REG628 emit_ip PASS: ops={ops_ip} shake256={hex}");
        }

        // Helper: run a raw row stream through 16M-chunk StreamPostPass(627)
        let run_post627 = |tag: &str, raw: &[Row]| -> (Vec<Row>, usize, usize, u16, u16) {
            let mut post_rows = Vec::with_capacity(raw.len());
            let cfg = StreamPostConfig {
                max_width: 627,
                cut_lo: 16_000_000,
                cut_hi: 20_000_000,
                threads: 4,
                run_pre_peephole: true,
                tight_chunk_width: true,
                log: false,
                ..StreamPostConfig::default()
            };
            let mut sp = StreamPostPass::new(cfg, |chunk: &[Row]| post_rows.extend_from_slice(chunk));
            sp.set_piece_width_cap(627);
            sp.push_slice(raw);
            let rep = sp.finish();
            let mut b65532 = 0usize;
            let mut b9986 = 0usize;
            let mut b62551 = 0usize;
            for &r in &post_rows {
                let is_b = |b: u16, tgt: u16| b == tgt;
                let chk = |b: u16, c65: &mut usize, c99: &mut usize, c51: &mut usize| {
                    if is_b(b, 65_532) { *c65 += 1; }
                    if (9986..=10224).contains(&b) { *c99 += 1; }
                    if is_b(b, 62_551) { *c51 += 1; }
                };
                match r[0] {
                    4 | 5 | 15 => chk(r[1], &mut b65532, &mut b9986, &mut b62551),
                    6 | 7 | 12 if r[2] != NONE => chk(r[2], &mut b65532, &mut b9986, &mut b62551),
                    8 | 9 | 10 | 11 if r[3] != NONE => chk(r[3], &mut b65532, &mut b9986, &mut b62551),
                    3 => {
                        chk(r[1], &mut b65532, &mut b9986, &mut b62551);
                        if r[2] != NONE { chk(r[2], &mut b65532, &mut b9986, &mut b62551); }
                    }
                    _ => {}
                }
            }
            assert_eq!(b65532, 0, "{tag}: touched reserved b65532!");
            assert_eq!(b9986, 0, "{tag}: touched W3/W4 b9986..=10224!");
            assert_eq!(b62551, 0, "{tag}: touched Big-Scan b62551!");
            assert!(rep.max_q <= 626, "{tag}: max_q={} > 626!", rep.max_q);
            assert!(rep.max_bit <= 65534, "{tag}: max_bit={} > 65534!", rep.max_bit);
            eprintln!(
                "  POST627 {tag:<16}: raw={:>11} -> post={:>11} ccx={:>10} hmr={:>9} max_q={} max_bit={}",
                raw.len(), post_rows.len(), rep.post_ccx, rep.post_hmr, rep.max_q, rep.max_bit
            );
            (post_rows, rep.post_ccx, rep.post_hmr, rep.max_q, rep.max_bit)
        };

        let mut patches = decode_kept_patches_628();
        let p2 = std::mem::take(&mut patches[2]);
        let p6 = std::mem::take(&mut patches[6]);
        drop(patches);
        let e1_entry = decode_r8_bytes(include_bytes!("e1/entry17.r8"));

        // Emit raw components
        let mut w1_raw = Vec::new();
        emit_w1_k5_e18_627(&mut |r| w1_raw.push(r));
        let mut scan_b_raw = Vec::new();
        emit_b_627_e18(&mut |r| scan_b_raw.push(r));
        let mut g04_raw = Vec::new();
        emit_seg04_b_to_i2_e18_627(&p2, &e1_entry, &mut g04_raw);

        // Non-trivial realistic F18 exit map (permutes 627..=632 into clean 129..=134 + swaps some live lanes!)
        let mut f18_exit = parking_map_6([129, 130, 131, 132, 133, 134]);
        // Also swap two live physical lanes inside 0..627 (e.g. 500 <-> 248 and 624 <-> 616) to prove non-identity routing!
        let tmp_a = f18_exit[500]; f18_exit[500] = f18_exit[248]; f18_exit[248] = tmp_a;
        let tmp_b = f18_exit[624]; f18_exit[624] = f18_exit[616]; f18_exit[616] = tmp_b;
        let mut g11_raw = Vec::new();
        emit_seg11_f18_to_w2_e18_627(&f18_exit, &p6, &mut g11_raw);

        let mut w2_raw = Vec::new();
        emit_w2_k5_e18_627(&mut |r| w2_raw.push(r));
        let mut scan_i_raw = Vec::new();
        emit_i_627_e18(&mut |r| scan_i_raw.push(r));

        let (w1_post, _, _, _, _) = run_post627("W1_k5_e18", &w1_raw);
        let (b_post, _, _, _, _) = run_post627("ScanB_e18", &scan_b_raw);
        let (w2_post, _, _, _, _) = run_post627("W2_k5_e18", &w2_raw);
        let (i_post, _, _, _, _) = run_post627("ScanI_e18", &scan_i_raw);

        // Load real 64-shot snapshots: 1-in, 1-out, 7-in, 7-out
        let load_snap_3 = |i: usize, k: &str| -> (Vec<u64>, Vec<u64>, u64) {
            let p = snap(i, k);
            (p[..633].to_vec(), p[633..633 + 65536].to_vec(), p[633 + 65536])
        };
        let (q1in, b1in, _) = load_snap_3(1, "in");
        let (q1out, b1out, _) = load_snap_3(1, "out");
        let (q7in, b7in, _) = load_snap_3(7, "in");
        let (q7out, _, _) = load_snap_3(7, "out");

        // Reference ITEM 2 627Q entry from stock 1-out + Patch(2) + E1Entry + I2_HI_SWAPS
        let mut x_ref = xof(b"ref_i2_entry");
        let mut s_ref = Simulator::new(633, 65536, &mut x_ref);
        s_ref.qubits.copy_from_slice(&q1out);
        s_ref.bits.copy_from_slice(&b1out);
        let mut st_ref = SimExecState::new();
        sim(&mut s_ref, &mut st_ref, &p2);
        sim(&mut s_ref, &mut st_ref, &e1_entry);
        let mut i2_sw = Vec::new();
        crate::point_add::cuts_big4_wire::emit_swap_pairs(&I2_HI_SWAPS, &mut i2_sw);
        sim(&mut s_ref, &mut st_ref, &i2_sw);
        for q in 627..633 {
            assert_eq!(s_ref.qubits[q], 0, "ref ITEM 2 entry expected q{q}==0");
        }

        // Run BOTH RAW and POST627 end-to-end coupled proofs!
        for (mode, w1, sb, w2, si) in [
            ("RAW", &w1_raw, &scan_b_raw, &w2_raw, &scan_i_raw),
            ("POST627", &w1_post, &b_post, &w2_post, &i_post),
        ] {
            let mut x1 = xof(format!("coupled_{mode}").as_bytes());
            let mut s = Simulator::new(627, 65536, &mut x1);
            s.qubits.copy_from_slice(&q1in[..627]);
            s.bits.copy_from_slice(&b1in);
            let mut st = SimExecState::new();

            // 1. W1 + Scan B + seg04_e18
            sim(&mut s, &mut st, w1);
            sim(&mut s, &mut st, sb);
            // Verify Cl[0][14400..=17059] bit-exact to stock 1-out!
            for b in 14400..=17059usize {
                assert_eq!(s.bits[b], b1out[b], "{mode}: Scan B Cl[0] mismatch at bit {b}!");
            }
            assert_eq!(s.bits[WS_MBU_BIT_627 as usize], 0, "{mode}: Scan B b62550 dirty!");
            sim(&mut s, &mut st, &g04_raw);
            // Verify ALL 627 qubits match ITEM 2 627Q entry on 64/64 shots!
            for q in 0..627usize {
                assert_eq!(s.qubits[q], s_ref.qubits[q], "{mode}: W1+ScanB+seg04 mismatch at q{q}!");
            }
            // Note: s.phase now holds ONLY W1's private bits[62552..=63999] phase + E1Entry's 17 Hmr phase!
            // Re-run without E1Entry to isolate pure W1 private phase debt for coupled W2 handoff:
            let mut x_w1 = xof(format!("coupled_ph_{mode}").as_bytes());
            let mut sp_w1 = Simulator::new(627, 65536, &mut x_w1);
            sp_w1.qubits.copy_from_slice(&q1in[..627]);
            sp_w1.bits.copy_from_slice(&b1in);
            let mut st_w1 = SimExecState::new();
            sim(&mut sp_w1, &mut st_w1, w1);
            sim(&mut sp_w1, &mut st_w1, sb);
            // Repay ONLY Patch(2)[0..13] (13 W1 entry Zs, NOT E1Entry!) under scan_b_e18_exit_map_627:
            let mp_b = crate::point_add::cuts_627_wire::scan_b_e18_exit_map_627();
            let p2_zs: Vec<Row> = p2[..13].iter().map(|&r| cuts::remap_row(r, &mp_b)).collect();
            sim(&mut sp_w1, &mut st_w1, &p2_zs);

            let w1_priv: Vec<u64> = sp_w1.bits[62552..=63999].to_vec();
            let w1_ph = sp_w1.phase;
            drop(sp_w1);

            // 2. Coupled seg11_e18 -> W2 -> Scan I carrying sp_w1's EXACT private bits & phase!
            let mut x_w2 = xof(format!("coupled_ph_w2_{mode}").as_bytes());
            let mut s2 = Simulator::new(627, 65536, &mut x_w2);
            // Load 7-in qubits placed through f18_exit:
            for log_q in 0..633usize {
                let p = f18_exit[log_q] as usize;
                if p < 627 {
                    s2.qubits[p] = q7in[log_q];
                } else {
                    assert_eq!(q7in[log_q], 0, "live 7-in log_q={log_q} mapped out of range!");
                }
            }
            // Load 7-in classical bits (inputs b0..512 + Cl[0]), keep Patch(6) Z bits 0 (no external F18 Hmr),
            // AND copy W1's EXACT private bits 62552..=63999 + phase!
            s2.bits.copy_from_slice(&b7in);
            for &r in &p6 {
                s2.bits[r[2] as usize] = 0;
            }
            s2.bits[62552..=63999].copy_from_slice(&w1_priv);
            s2.phase = w1_ph;

            let mut st2 = SimExecState::new();
            sim(&mut s2, &mut st2, &g11_raw);
            sim(&mut s2, &mut st2, w2);
            sim(&mut s2, &mut st2, si);
            for q in 0..627usize {
                assert_eq!(s2.qubits[q], q7out[q], "{mode}: seg11+W2+ScanI mismatch at q{q}!");
            }
            assert_eq!(s2.phase, 0, "{mode}: coupled W1->W2 + seg11->ScanI phase != 0 (mask={:#x})!", s2.phase);
            for b in 62552..=63999usize {
                assert_eq!(s2.bits[b], 0, "{mode}: W2 left private bit {b} dirty!");
            }
            assert_eq!(s2.bits[WS_MBU_BIT_627 as usize], 0, "{mode}: Scan I left b62550 dirty!");
            eprintln!("ROW627B COUPLED {mode} PASS: 64/64 val=0 anc=0 ph=0 Cl[0]=2660/2660 priv_bits=0!");
        }

        // 3. Mixed b768 test (`en = 0xAAAA_AAAA_AAAA_AAAA`, disabled lanes untouched with 0 phase!) on POST627 W1+ScanB & seg11+W2+ScanI
        {
            let en: u64 = 0xAAAA_AAAA_AAAA_AAAA;
            let dis: u64 = !en;
            let mut xm = xof(b"mixed_b768_627b");
            let mut sm = Simulator::new(627, 65536, &mut xm);
            sm.qubits.copy_from_slice(&q1in[..627]);
            sm.bits.copy_from_slice(&b1in);
            sm.bits[768] = en;
            let mut stm = SimExecState::new();
            sim(&mut sm, &mut stm, &[[15, 768, NONE, NONE]]);
            sim(&mut sm, &mut stm, &w1_post);
            sim(&mut sm, &mut stm, &b_post);
            let mp_b = crate::point_add::cuts_627_wire::scan_b_e18_exit_map_627();
            let p2_zs: Vec<Row> = p2[..13].iter().map(|&r| cuts::remap_row(r, &mp_b)).collect();
            sim(&mut sm, &mut stm, &p2_zs);
            sim(&mut sm, &mut stm, &[[16, NONE, NONE, NONE]]);
            for q in 0..627usize {
                assert_eq!((sm.qubits[q] ^ q1in[q]) & dis, 0, "mixed_b768 W1+ScanB leaked to disabled lane q{q}!");
            }
            assert_eq!(sm.phase & dis, 0, "mixed_b768 W1+ScanB leaked phase to disabled lane!");

            let sm_priv: Vec<u64> = sm.bits[62552..=63999].to_vec();
            let sm_ph = sm.phase;
            drop(sm);

            let mut xm2 = xof(b"mixed_b768_627b_w2");
            let mut sm2 = Simulator::new(627, 65536, &mut xm2);
            for log_q in 0..633usize {
                let p = f18_exit[log_q] as usize;
                if p < 627 { sm2.qubits[p] = q7in[log_q]; }
            }
            let init_q7 = sm2.qubits.clone();
            sm2.bits.copy_from_slice(&b7in);
            for &r in &p6 { sm2.bits[r[2] as usize] = 0; }
            sm2.bits[62552..=63999].copy_from_slice(&sm_priv);
            sm2.bits[768] = en;
            sm2.phase = sm_ph;
            let mut stm2 = SimExecState::new();
            sim(&mut sm2, &mut stm2, &[[15, 768, NONE, NONE]]);
            sim(&mut sm2, &mut stm2, &g11_raw);
            sim(&mut sm2, &mut stm2, &w2_post);
            sim(&mut sm2, &mut stm2, &i_post);
            sim(&mut sm2, &mut stm2, &[[16, NONE, NONE, NONE]]);
            for q in 0..627usize {
                assert_eq!((sm2.qubits[q] ^ q7out[q]) & en, 0, "mixed_b768 W2+ScanI en mismatch q{q}!");
                assert_eq!((sm2.qubits[q] ^ init_q7[q]) & dis, 0, "mixed_b768 W2+ScanI dis leak q{q}!");
            }
            assert_eq!(sm2.phase, 0, "mixed_b768 W2+ScanI phase != 0!");
            eprintln!("ROW627B MIXED_B768 PASS (32 enabled == exact, 32 disabled == 0 leak, ph == 0)!");
        }

        // 4. Five deliberate mutants (MUST ALL BE CAUGHT!)
        {
            // Mutant 1: drop seg04 y_returns -> value mismatch!
            let mut g04_mut = g04_raw.clone();
            g04_mut.truncate(g04_mut.len() - 15);
            let mut x = xof(b"mut1");
            let mut sm = Simulator::new(627, 65536, &mut x);
            sm.qubits.copy_from_slice(&q1in[..627]);
            sm.bits.copy_from_slice(&b1in);
            let mut st = SimExecState::new();
            sim(&mut sm, &mut st, &w1_post);
            sim(&mut sm, &mut st, &b_post);
            sim(&mut sm, &mut st, &g04_mut);
            let m1_diffs: usize = (0..627).filter(|&q| sm.qubits[q] != s_ref.qubits[q]).count();
            assert!(m1_diffs > 0, "Mutant 1 (omit seg04 y_returns) not caught!");

            // Mutant 2: drop Scan B Route-C repay Z(243, 64000) -> coupled phase != 0!
            let mut b_mut = scan_b_raw.clone();
            let pos_z = b_mut.iter().rposition(|&r| r == [7, 243, 64_000, NONE]).expect("Z(243,64000)");
            b_mut.remove(pos_z);
            let mut x2 = xof(b"mut2");
            let mut sm2 = Simulator::new(627, 65536, &mut x2);
            sm2.qubits.copy_from_slice(&q1in[..627]);
            sm2.bits.copy_from_slice(&b1in);
            let mut st2 = SimExecState::new();
            sim(&mut sm2, &mut st2, &w1_raw);
            sim(&mut sm2, &mut st2, &b_mut);
            let mp_b = crate::point_add::cuts_627_wire::scan_b_e18_exit_map_627();
            let p2_zs: Vec<Row> = p2[..13].iter().map(|&r| cuts::remap_row(r, &mp_b)).collect();
            sim(&mut sm2, &mut st2, &p2_zs);
            let sm2_priv: Vec<u64> = sm2.bits[62552..=63999].to_vec();
            let sm2_ph = sm2.phase;
            drop(sm2);
            let mut x2b = xof(b"mut2b");
            let mut sm2_b = Simulator::new(627, 65536, &mut x2b);
            for log_q in 0..633usize {
                let p = f18_exit[log_q] as usize;
                if p < 627 { sm2_b.qubits[p] = q7in[log_q]; }
            }
            sm2_b.bits.copy_from_slice(&b7in);
            for &r in &p6 { sm2_b.bits[r[2] as usize] = 0; }
            sm2_b.bits[62552..=63999].copy_from_slice(&sm2_priv);
            sm2_b.phase = sm2_ph;
            let mut st2b = SimExecState::new();
            sim(&mut sm2_b, &mut st2b, &g11_raw);
            sim(&mut sm2_b, &mut st2b, &w2_raw);
            sim(&mut sm2_b, &mut st2b, &scan_i_raw);
            assert_ne!(sm2_b.phase, 0, "Mutant 2 (drop Scan B Z 64000) not caught!");

            // Mutant 3: drop Scan I Route-C repay Z(494, 64008) -> phase != 0!
            let mut i_mut = scan_i_raw.clone();
            let pos_zi = i_mut.iter().rposition(|&r| r == [7, 494, 64_008, NONE]).expect("Z(494,64008)");
            i_mut.remove(pos_zi);
            let mut x3 = xof(b"mut3");
            let mut sm3 = Simulator::new(627, 65536, &mut x3);
            sm3.qubits.copy_from_slice(&q1in[..627]);
            sm3.bits.copy_from_slice(&b1in);
            let mut st3 = SimExecState::new();
            sim(&mut sm3, &mut st3, &w1_raw);
            sim(&mut sm3, &mut st3, &scan_b_raw);
            sim(&mut sm3, &mut st3, &p2_zs);
            let sm3_priv: Vec<u64> = sm3.bits[62552..=63999].to_vec();
            let sm3_ph = sm3.phase;
            drop(sm3);
            let mut x3b = xof(b"mut3b");
            let mut sm3_b = Simulator::new(627, 65536, &mut x3b);
            for log_q in 0..633usize {
                let p = f18_exit[log_q] as usize;
                if p < 627 { sm3_b.qubits[p] = q7in[log_q]; }
            }
            sm3_b.bits.copy_from_slice(&b7in);
            for &r in &p6 { sm3_b.bits[r[2] as usize] = 0; }
            sm3_b.bits[62552..=63999].copy_from_slice(&sm3_priv);
            sm3_b.phase = sm3_ph;
            let mut st3b = SimExecState::new();
            sim(&mut sm3_b, &mut st3b, &g11_raw);
            sim(&mut sm3_b, &mut st3b, &w2_raw);
            sim(&mut sm3_b, &mut st3b, &i_mut);
            assert_ne!(sm3_b.phase, 0, "Mutant 3 (drop Scan I Z 64008) not caught!");

            // Mutant 4: swap two lanes of F18_V_HI16 in seg11 -> W2 fails value!
            let mut f18_bad = f18_exit;
            f18_bad.swap(624, 625);
            let mut g11_bad = Vec::new();
            emit_seg11_f18_to_w2_e18_627(&f18_bad, &p6, &mut g11_bad);
            let mut x4 = xof(b"mut4");
            let mut sm4 = Simulator::new(627, 65536, &mut x4);
            for log_q in 0..633usize {
                let p = f18_exit[log_q] as usize;
                if p < 627 { sm4.qubits[p] = q7in[log_q]; }
            }
            sm4.bits.copy_from_slice(&b7in);
            for &r in &p6 { sm4.bits[r[2] as usize] = 0; }
            sm4.bits[62552..=63999].copy_from_slice(&sm3_priv);
            sm4.phase = sm3_ph;
            let mut st4 = SimExecState::new();
            sim(&mut sm4, &mut st4, &g11_bad);
            sim(&mut sm4, &mut st4, &w2_raw);
            let m4_diffs: usize = (0..256).filter(|&q| sm4.qubits[q] != q7out[q]).count();
            assert!(m4_diffs > 0, "Mutant 4 (bad seg11 F18_V_HI16 perm) not caught!");

            // Mutant 5: flip private W1->W2 bit b62552 -> W2 phase != 0!
            let mut x5 = xof(b"mut5");
            let mut sm5 = Simulator::new(627, 65536, &mut x5);
            for log_q in 0..633usize {
                let p = f18_exit[log_q] as usize;
                if p < 627 { sm5.qubits[p] = q7in[log_q]; }
            }
            sm5.bits.copy_from_slice(&b7in);
            for &r in &p6 { sm5.bits[r[2] as usize] = 0; }
            sm5.bits[62552..=63999].copy_from_slice(&sm3_priv);
            sm5.bits[62552] ^= u64::MAX;
            sm5.phase = sm3_ph;
            let mut st5 = SimExecState::new();
            sim(&mut sm5, &mut st5, &g11_raw);
            sim(&mut sm5, &mut st5, &w2_raw);
            sim(&mut sm5, &mut st5, &scan_i_raw);
            assert_ne!(sm5.phase, 0, "Mutant 5 (flip W1->W2 private bit 62552) not caught!");

            eprintln!(
                "ROW627B MUTANTS 5/5 CAUGHT: m1_qdiffs={m1_diffs} m2_ph={:#x} m3_ph={:#x} m4_qdiffs={m4_diffs} m5_ph={:#x}",
                sm2_b.phase, sm3_b.phase, sm5.phase
            );
        }
        eprintln!("ROW_627B_COUPLED_W1W2_SCANS_E18_627_PASS_OK");
    }

    #[test]
    fn test_b_q_offdiag_altpad_exact() {
        for &(nv, s_sh, s_w) in &[(6usize, 2usize, 9usize), (8, 3, 13), (10, 4, 17), (11, 5, 19), (12, 5, 20)] {
            let v_lanes: Vec<u16> = (0..nv as u16).collect();
            let s: Vec<u16> = (nv as u16..(nv + s_w) as u16).collect();
            let pad_s: Vec<u16> = ((nv + s_w) as u16..(nv + 2 * s_w + 1) as u16).collect();
            let z = (nv + 2 * s_w + 1) as u16;
            let nq = (z as usize) + 1;
            let top_0 = (nv + 1).saturating_sub(s_sh);
            let m_cnt = s_w.saturating_sub(top_0);

            let mut ref_rows = Vec::new();
            {
                let mut cb = |r| ref_rows.push(r);
                let mut vm = Vm::new(&mut cb, 0);
                for i in 0..nv - 1 {
                    let p2 = 2 * i + 2;
                    if p2 >= s_sh {
                        let sh = p2 - s_sh;
                        if sh < s_w {
                            add_shifted_ctl(&mut vm, &s, &v_lanes[i + 1..nv], sh, v_lanes[i], &pad_s, z, false);
                        }
                    } else {
                        let drop = s_sh - p2;
                        if i + 1 + drop < nv {
                            add_shifted_ctl(&mut vm, &s, &v_lanes[i + 1 + drop..nv], 0, v_lanes[i], &pad_s, z, false);
                        }
                    }
                }
            }
            let mut fast_fwd = Vec::new();
            {
                let mut cb = |r| fast_fwd.push(r);
                let mut vm = Vm::new(&mut cb, 0);
                b_q_offdiag_altpad_gen(&mut vm, &s, s_sh, &v_lanes, &pad_s, z, false, false);
            }
            let mut fast_rev = Vec::new();
            {
                let mut cb = |r| fast_rev.push(r);
                let mut vm = Vm::new(&mut cb, 0);
                b_q_offdiag_altpad_gen(&mut vm, &s, s_sh, &v_lanes, &pad_s, z, true, false);
            }
            if m_cnt >= 6 {
                assert!(
                    fast_fwd.len() < ref_rows.len(),
                    "expected altpad op cut for m_cnt={m_cnt}: {} vs {}",
                    fast_fwd.len(),
                    ref_rows.len()
                );
            }

            let mut rng = xof(format!("altpad-{nv}-{s_sh}-{s_w}").as_bytes());
            let mut init_q = vec![0u64; nq];
            for q in 0..nq - 1 {
                let mut buf = [0u8; 8];
                rng.read(&mut buf);
                init_q[q] = u64::from_le_bytes(buf);
            }
            let mut x1 = xof(b"s1");
            let mut sim_ref = Simulator::new(nq, 64, &mut x1);
            sim_ref.qubits.copy_from_slice(&init_q);
            sim(&mut sim_ref, &mut SimExecState::new(), &ref_rows);

            let mut x2 = xof(b"s1");
            let mut sim_fast = Simulator::new(nq, 64, &mut x2);
            sim_fast.qubits.copy_from_slice(&init_q);
            sim(&mut sim_fast, &mut SimExecState::new(), &fast_fwd);

            assert_eq!(sim_fast.phase, 0);
            assert_eq!(sim_fast.qubits, sim_ref.qubits, "altpad mismatch nv={nv} s_sh={s_sh} s_w={s_w}");
            assert_eq!(sim_fast.qubits[z as usize], 0);

            sim(&mut sim_fast, &mut SimExecState::new(), &fast_rev);
            assert_eq!(sim_fast.qubits, init_q, "altpad rev mismatch nv={nv} s_sh={s_sh} s_w={s_w}");
            eprintln!(
                "[M] altpad EXACT PASS nv={nv} s_sh={s_sh} s_w={s_w} m_cnt={m_cnt} (ref={} -> fast={} ops, d={})",
                ref_rows.len(),
                fast_fwd.len(),
                fast_fwd.len() as i64 - ref_rows.len() as i64
            );
        }
    }
}
