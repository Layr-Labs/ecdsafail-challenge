//! Kept `Q = 625` mid-bridge & walk-config helpers shared by `Q = 624` and unit tests.
#![allow(dead_code)]

use super::cl::{Big, Cl};
use super::walkpair_k5;
use super::walkscan_vm::Vm;
use super::Row;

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


pub fn resolve_walk_cfg_625() -> walkpair_k5::WalkConfig {
    match std::env::var("Q625_WALK_CFG").ok().as_deref() {
        Some("c16_k123") => walkpair_k5::WalkConfig::n256_q626_tail([16, 16, 16, 16, 16, 16], 123),
        Some("c18_k123") => walkpair_k5::WalkConfig::n256_q626_c18_k123(),
        Some("sel242018") => walkpair_k5::WalkConfig::n256_q626_tail([24, 20, 20, 20, 18, 18], 123),
        Some("sel242020") => walkpair_k5::WalkConfig::n256_q626_tail([24, 20, 20, 20, 16, 16], 123),
        _ => walkpair_k5::WalkConfig::n256_q626_c20_k123(),
    }
}

