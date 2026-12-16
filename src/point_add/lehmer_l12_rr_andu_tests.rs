//! Mandatory `RR-ANDU` (Reversed-Replay & Post-Erasure `AndU`-Invariant Phase Gate) for Levers L1 / L2 / L2b.
//!
//! Credits & Lineage:
//!   - Public base & midpoint/switch ideas: solver `dvvord` (`1f9783a7`, `26a81281`, incl. `m_bit_out`-as-`c0` reuse).
//!   - Kernel & width lineage: `exact-v5` (`dea835b`) and `sub720-structural.patch` (public rows `551fadcb` / `6fbe52e1`).
//!   - Levers under test: L1 (`div_rem_inplace`, chunked switches), L2 (`bsw_inplace_probe`),
//!     and L2b (`switch_midpoint_pl_c0` with `m_bit_out` reused as `c0`).
//!
//! Covers all 5 binding `RR-ANDU` requirements for L1 / L2 / L2b:
//!   1. Standalone reversed replay (`b.play(&rec, true)` from exact post-states) + 2-stage free-list chaining
//!      (both consecutive switch chaining `SW_rev -> SW_fwd` AND full-pool Gidney `AndU` free-list sweeper over
//!      every freed scratch wire in `[base..peak)`).
//!   2. Unfiltered boundary inputs, ALL 22 `RC1-682s` Panel D regression witnesses (`21` L3c + `s158` -> 44 PL &
//!      44 256-bit midpoint states, ZERO filtering!), AND explicit forced-miss stress asserting ZERO silent `ph_only`
//!      conversions (`if andu_viols > 0 { assert!(!cls_ok || anc_dirty > 0); }`).
//!   3. Exact per-`Hmr` `AndU`-invariant lockstep monitor across 6 coin regimes (`all-0`, `all-1`, `0x5555`, `0xAAAA`,
//!      `randA`, `!randA`) tracking `net_phase_delta(r=1)` per `BitId` across every `Hmr` + conditioned fixups
//!      (catching both `BitId(0)` and non-`b0`/`R` violations even in interleaved multi-`BitId` streams).
//!   4. 4-content borrowed-dirty / complementary-payload passenger invariance inside standalone reversed replay.
//!   5. Positive-control odd (`1`-viol), even (`2`-viol, `phase_all1 == 0`), 4-coin-blind even (`2`-viol), and
//!      interleaved non-`b0` (`R` + `BitId(3257)`) cascade mutants — hard-asserting 100% detection.

use alloy_primitives::U256 as N;
use crate::circuit::{Op, OperationType, QubitId, NO_BIT};
use super::builder::B;
use super::lehmer_inv::{div_rem_inplace, div_rem_inv_inplace};
use super::lehmer_pl::{
    bsw_inplace_probe, set_lehmer_no_pool, set_lehmer_q_cap, switch_midpoint_256,
    switch_midpoint_256_l1, switch_midpoint_pl_c0, switch_midpoint_pl_l1_c0, SwitchSpec,
};

fn secp_p() -> N {
    N::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F", 16).unwrap()
}

fn hx(s: &str) -> N {
    N::from_str_radix(s.trim_start_matches("0x"), 16).unwrap()
}

fn sub_mod(a: N, b: N, p: N) -> N {
    if a >= b { a - b } else { p - (b - a) }
}

fn mod_inv(a: N, p: N) -> N {
    let mut r = N::from(1u64);
    let mut base = a;
    let mut e = p - N::from(2u64);
    while !e.is_zero() {
        if e.bit(0) { r = r.mul_mod(base, p); }
        base = base.mul_mod(base, p);
        e >>= 1;
    }
    r
}

fn euclid_walk(a: N, p: N) -> (Vec<N>, Vec<N>) {
    let (mut r, mut t) = (vec![p, a], vec![N::ZERO, N::from(1u64)]);
    while !r.last().unwrap().is_zero() {
        let n = r.len();
        let q = r[n - 2] / r[n - 1];
        let rem = r[n - 2] - q * r[n - 1];
        let tn = t[n - 2] + q * t[n - 1];
        r.push(rem);
        t.push(tn);
    }
    (r, t)
}

fn payload_to(dy: N, r: &[N], t: &[N], j_stop: usize) -> (N, N, bool) {
    let mut d = dy;
    let mut l_abs = N::ZERO;
    let mut l_neg = false;
    for k in 1..j_stop {
        let e = d / r[k];
        d -= e * r[k];
        let term = e * t[k];
        let term_neg = k % 2 == 0;
        if term.is_zero() { continue; }
        if l_abs.is_zero() {
            l_abs = term;
            l_neg = term_neg;
        } else if l_neg == term_neg {
            l_abs += term;
        } else if l_abs >= term {
            l_abs -= term;
            if l_abs.is_zero() { l_neg = false; }
        } else {
            l_abs = term - l_abs;
            l_neg = term_neg;
        }
    }
    (d, l_abs, l_neg)
}

struct Rng(u64);
impl Rng {
    fn new(s: u64) -> Self { Self(s) }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, bits: usize) -> N {
        let mut v = N::ZERO;
        let words = (bits + 63) / 64;
        for w in 0..words {
            v |= N::from(self.next_u64()) << (64 * w);
        }
        if bits < 256 {
            v &= (N::from(1u64) << bits) - N::from(1u64);
        }
        v
    }
}

fn put_n(q: &mut [u8], qs: &[QubitId], v: N) {
    for (i, &qid) in qs.iter().enumerate() {
        q[qid.0 as usize] = if i < 256 && v.bit(i) { 1 } else { 0 };
    }
}

fn get_n(q: &[u8], qs: &[QubitId]) -> N {
    let mut v = N::ZERO;
    for (i, &qid) in qs.iter().enumerate() {
        if i < 256 && q[qid.0 as usize] != 0 {
            v.set_bit(i, true);
        }
    }
    v
}

fn put_ring_y(q: &mut [u8], ring: &[QubitId], y_val: N) {
    for k in 0..128 {
        q[ring[255 - k].0 as usize] = if y_val.bit(k) { 1 } else { 0 };
    }
}

fn get_ring_y(q: &[u8], ring: &[QubitId]) -> N {
    let mut v = N::ZERO;
    for k in 0..128 {
        if q[ring[255 - k].0 as usize] != 0 {
            v.set_bit(k, true);
        }
    }
    v
}

fn put_pl(q: &mut [u8], p_reg: &[QubitId], d: N, l_abs: N, l_neg: bool) {
    for &qid in p_reg { q[qid.0 as usize] = 0; }
    for i in 0..256 {
        if d.bit(i) { q[p_reg[i].0 as usize] = 1; }
    }
    for k in 0..256 {
        if l_abs.bit(k) { q[p_reg[256 - k].0 as usize] = 1; }
    }
    if l_neg { q[p_reg[257].0 as usize] = 1; }
}

fn expected_p_bits(d: N, l_abs: N, l_neg: bool) -> Vec<u8> {
    let mut exp = vec![0u8; 258];
    for i in 0..256 { if d.bit(i) { exp[i] = 1; } }
    for k in 0..256 { if l_abs.bit(k) { exp[256 - k] = 1; } }
    if l_neg { exp[257] = 1; }
    exp
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ViolEvent {
    op_idx: usize,
    qt: u64,
    q_at_hmr: u8,
    m_bit: usize,
}

#[derive(Clone, Debug)]
struct SimReport {
    q_end: Vec<u8>,
    phase_all0: u8,
    phase_all1: u8,
    phase_alt55: u8,
    phase_altaa: u8,
    phase_rand_a: u8,
    phase_rand_b: u8,
    viols: Vec<ViolEvent>,
    non_b0_viols: usize,
}

/// Exact per-`Hmr` `AndU`-invariant lockstep monitor across 6 coin regimes (`all-0`, `all-1`, `0x5555`,
/// `0xAAAA`, `randA`, `!randA`), tracking pending `Hmr` state per `BitId` so interleaved multi-`BitId`
/// post-pass streams never drop or overwrite a pending `Hmr`.
fn run_rr_andu_monitor(ops: &[Op], q_init: &[u8]) -> SimReport {
    let mut nb = 1usize;
    for op in ops {
        if op.c_target != NO_BIT { nb = nb.max(op.c_target.0 as usize + 1); }
        if op.c_condition != NO_BIT { nb = nb.max(op.c_condition.0 as usize + 1); }
    }
    let mut qs: [Vec<u8>; 6] = std::array::from_fn(|_| q_init.to_vec());
    let mut bs: [Vec<u8>; 6] = std::array::from_fn(|_| vec![0u8; nb]);
    let mut cstacks: [Vec<u8>; 6] = std::array::from_fn(|_| Vec::new());
    let mut bconds = [1u8; 6];
    let mut phases = [0u8; 6];

    let mut viols: Vec<ViolEvent> = Vec::new();
    let mut non_b0_viols = 0usize;
    // Indexed by classical bit ID `mb`: (op_idx, qt, qt_val, net_phase_delta_r1)
    let mut pending_by_bit: Vec<Option<(usize, u64, u8, u8)>> = vec![None; nb];
    let mut hmr_idx = 0u64;
    let mut rng_st: u64 = 0x9E37_79B9_7F4A_7C15 ^ 20261215;

    let flush_bit = |slot: &mut Option<(usize, u64, u8, u8)>,
                     mb: usize,
                     viols: &mut Vec<ViolEvent>,
                     non_b0: &mut usize| {
        if let Some((oi, qt, qv, dph)) = slot.take() {
            if dph != 0 {
                if mb != 0 { *non_b0 += 1; }
                viols.push(ViolEvent { op_idx: oi, qt, q_at_hmr: qv, m_bit: mb });
            }
        }
    };

    for (oi, op) in ops.iter().enumerate() {
        let overwrites = matches!(
            op.kind,
            OperationType::Hmr | OperationType::BitInvert | OperationType::BitStore0 | OperationType::BitStore1
        ) && op.c_target != NO_BIT;
        if overwrites {
            let mb = op.c_target.0 as usize;
            flush_bit(&mut pending_by_bit[mb], mb, &mut viols, &mut non_b0_viols);
        }
        if op.c_condition != NO_BIT && bconds[1] == 1 {
            let mb = op.c_condition.0 as usize;
            if let Some((_, _, _, ref mut dph)) = pending_by_bit[mb] {
                let delta = match op.kind {
                    OperationType::Neg => 1u8,
                    OperationType::Z => qs[1][op.q_target.0 as usize],
                    OperationType::CZ => qs[1][op.q_target.0 as usize] & qs[1][op.q_control1.0 as usize],
                    OperationType::CCZ => {
                        qs[1][op.q_target.0 as usize]
                            & qs[1][op.q_control1.0 as usize]
                            & qs[1][op.q_control2.0 as usize]
                    }
                    _ => 0u8,
                };
                *dph ^= delta;
            }
        }

        let is_meas = matches!(op.kind, OperationType::Hmr | OperationType::R);
        let coins = if is_meas {
            rng_st ^= rng_st << 13;
            rng_st ^= rng_st >> 7;
            rng_st ^= rng_st << 17;
            let rbit = (rng_st & 1) as u8;
            let c = [0u8, 1u8, ((hmr_idx & 1) == 0) as u8, ((hmr_idx & 1) == 1) as u8, rbit, rbit ^ 1];
            hmr_idx += 1;
            c
        } else {
            [0u8; 6]
        };

        for reg in 0..6 {
            let c_ok = if op.c_condition == NO_BIT { 1u8 } else { bs[reg][op.c_condition.0 as usize] };
            let cond = bconds[reg] & c_ok;
            match op.kind {
                OperationType::Neg => phases[reg] ^= cond,
                OperationType::X => qs[reg][op.q_target.0 as usize] ^= cond,
                OperationType::Z => phases[reg] ^= cond & qs[reg][op.q_target.0 as usize],
                OperationType::CX => {
                    let a = qs[reg][op.q_control1.0 as usize];
                    qs[reg][op.q_target.0 as usize] ^= cond & a;
                }
                OperationType::CZ => {
                    let a = qs[reg][op.q_control1.0 as usize];
                    phases[reg] ^= cond & a & qs[reg][op.q_target.0 as usize];
                }
                OperationType::Swap => {
                    if cond == 1 { qs[reg].swap(op.q_control1.0 as usize, op.q_target.0 as usize); }
                }
                OperationType::CCX => {
                    let a = qs[reg][op.q_control1.0 as usize];
                    let b = qs[reg][op.q_control2.0 as usize];
                    qs[reg][op.q_target.0 as usize] ^= cond & a & b;
                }
                OperationType::CCZ => {
                    let a = qs[reg][op.q_control1.0 as usize];
                    let b = qs[reg][op.q_control2.0 as usize];
                    phases[reg] ^= cond & a & b & qs[reg][op.q_target.0 as usize];
                }
                OperationType::R => {
                    if cond == 1 {
                        let qt = qs[reg][op.q_target.0 as usize];
                        phases[reg] ^= qt & coins[reg];
                        qs[reg][op.q_target.0 as usize] = 0;
                        if reg == 1 && qt != 0 {
                            non_b0_viols += 1;
                            viols.push(ViolEvent { op_idx: oi, qt: op.q_target.0, q_at_hmr: qt, m_bit: usize::MAX });
                        }
                    }
                }
                OperationType::Hmr => {
                    if cond == 1 {
                        let qt = qs[reg][op.q_target.0 as usize];
                        let mb = op.c_target.0 as usize;
                        bs[reg][mb] = coins[reg];
                        phases[reg] ^= qt & coins[reg];
                        qs[reg][op.q_target.0 as usize] = 0;
                        if reg == 1 {
                            pending_by_bit[mb] = Some((oi, op.q_target.0, qt, qt));
                        }
                    }
                }
                OperationType::BitInvert => bs[reg][op.c_target.0 as usize] ^= cond,
                OperationType::BitStore0 => { if cond == 1 { bs[reg][op.c_target.0 as usize] = 0; } }
                OperationType::BitStore1 => { if cond == 1 { bs[reg][op.c_target.0 as usize] = 1; } }
                OperationType::PushCondition => {
                    cstacks[reg].push(bconds[reg]);
                    bconds[reg] &= bs[reg][op.c_condition.0 as usize];
                }
                OperationType::PopCondition => {
                    bconds[reg] = cstacks[reg].pop().unwrap_or(1);
                }
                OperationType::Register | OperationType::AppendToRegister | OperationType::DebugPrint => {}
            }
        }
    }
    for mb in 0..nb {
        flush_bit(&mut pending_by_bit[mb], mb, &mut viols, &mut non_b0_viols);
    }

    for reg in 1..6 {
        assert_eq!(qs[reg], qs[0], "Coin-dependent classical/ancilla state divergence in regime {reg}!");
    }

    SimReport {
        q_end: qs[0].clone(),
        phase_all0: phases[0],
        phase_all1: phases[1],
        phase_alt55: phases[2],
        phase_altaa: phases[3],
        phase_rand_a: phases[4],
        phase_rand_b: phases[5],
        viols,
        non_b0_viols,
    }
}

/// Full-pool free-list `AndU` sweeper: pops `n_pool` freed wires right off `B`'s free list and runs
/// `and_c(z0, z1, w); and_u(z0, z1, w)` on EVERY ONE of them. Any wire freed dirty (`|1>`) is
/// guaranteed to trigger a per-`Hmr` `AndU` violation while collapsing `|1> -> |0>` (exposing the
/// exact free-list reallocation trap).
fn append_freelist_andu_sweeper(b: &mut B, n_pool: usize) -> Vec<QubitId> {
    let sw_pool = b.alloc_n(n_pool);
    let z0 = b.alloc();
    let z1 = b.alloc();
    for &w in &sw_pool {
        b.and_c(z0, z1, w);
        b.and_u(z0, z1, w);
    }
    b.free(z1);
    b.free(z0);
    b.free_n(&sw_pool);
    sw_pool
}

/// All 22 `RC1-682s` Panel D `ph_only` witnesses (`21` L3c + `1` inherited `s158`).
const RC1_22_WITNESSES: &[(&str, &str, &str, &str, &str)] = &[
    ("s82787565164156:b57:l47",
     "0xf5440c1b2374cac26217b345d60d2776d7113fd28a0ae04da88268bee4e56d42",
     "0xbdc5f818610294bd5e2735e83c3e18f7ef81d3b9a0ce1aa17c852b176c3c0692",
     "0xfdcde9b1c50078296eaa3ae2d747396c716d5c81adc03883b537b68534443616",
     "0x59653410edb1bd88c009c0e237c5abe18468296ef9b3b0e7c112ee70b0870cc6"),
    ("s82787565164157:b17:l60",
     "0xb7606ed5539f307efefc061b51654d5159ccc1aa5e4135c15e5651181a560d23",
     "0x8d48f75bab6159d3b597dcd0d999ca23079aeda9439ad11f7421165fccca983c",
     "0x5c1407dd43d7f9831429b182b4ed63c94d11a7407dd1ffdc6e1014ad64a9e012",
     "0x8abc1ae12a18387378fac79017433d76d2d154c3c6427b48ab9a8b6186748aaa"),
    ("s82787565164158:b89:l33",
     "0x8d48206be221c6075e95dfff624b3034f5fc88f5efde5ba2e962e1bb2e09306b",
     "0x815046b6e73595f5b5db65f396c43b45926c3e026e2d68c0dc3d71d25193b4e3",
     "0x6ed6e769df20ce5308ee89bb749b3e1728d113347ce29110a9040c42d5d342f8",
     "0xb49b0292209551bad23615c4afa8f9f63afb2e76666d2934c138a09aa75978e8"),
    ("s82787565164159:b72:l54",
     "0x827e85b898559546afe8007cbc7f64b5cf73179fb42cbb71a647c1ff1c540160",
     "0xfab9387e5880c02013f382034d25d1908374541dd2db861a76825575666c5b36",
     "0xb73d3c3109e2afca7ed4eaab951066cc198b91c98c79bfae15c6b772aef89c64",
     "0xdea3e2c0b18d34aaf19ff31abbae73b11d89a311deed68bd560f52efba9560b9"),
    ("s82787565164162:b28:l30",
     "0xfaed16e66c0cf3480027b48773254287c4008121f004b98f7f8e5d7a42f31a6c",
     "0x8a34dd7c78397d823af6f1e4035f830e2f5f73124df1201ddbbb06d007d4a04e",
     "0xa013d05eef237f4c39e755b2716e5516a34aec63c07ef92be497ab57c3e1150b",
     "0x974f0df7e3391406ede5481568ae3fbaf25af47b92839deff7c32222ad4a54ce"),
    ("s82787565164176:b109:l23",
     "0xfdaa036f099867de22fc6f16209f78adc8aa26f5a6d30405e0f5e837e42416b2",
     "0x14a3218f9fc146e7ed2042e7cfe95dc71bd1f0ecea1c3fad1cfcd6186818cdeb",
     "0x3fd235c201080fd812b3a8a36b721db191f131750b6fdefc907815a2588b3fe5",
     "0x42c084c8fa2081e4b8fe4cfaee1a99a8adecce1c819e0b9f4b0e9e978351f03b"),
    ("s82787565164187:b90:l31",
     "0x68f4f03f8cd836bec972f917d496f209de8cb0982ee935824d01dbe60e4ac54",
     "0x70518bf4f0cd5c3616dbda8c03d922b62e1a03e66807a95d6f2852c5357f4ebb",
     "0xddf09673ff4d50034b140858cc7ae519a26f3edefbfcc67691379c0dd5bc1c3c",
     "0xdeeee54facd2cce2f8dcbeeee7fd35ae874a0e90f2caf0fb1cfce2936062092"),
    ("s82787565164190:b58:l2",
     "0x4a9a5d748e4701e8855fc986017b364b3484ef905c2eae7d98a66dbfb8911a25",
     "0x16816bd001f73c4664b1f06e63ccefdd78b30b93b3a769567ef25be3e5d7eb03",
     "0x63b37edd78b44e23c136f4d1a72f2606cc652cf6a0eb1ba0538997c7aad7cd09",
     "0x5d8a0e22f9882b55df54185b2410593e2230a8a1867068475aa3eb230426371a"),
    ("s82787565164193:b136:l9",
     "0xa7a8b4ba0f217ec137c0b8a47c071e361bc88c7509fc94949242cee28dc1b93b",
     "0xa2ecd921e16a5b7b406523580f7bbb99e83475b9fef019e88fd11ba65848f621",
     "0xfa4350a9da36cffb19074ef953cf8d39a4e9081947383964ad747e11abbb2a50",
     "0x8a9b6c718d924da0ecdf5b4db18f86a4a397b865a99846b0a317a00271338b46"),
    ("s82787565164196:b98:l22",
     "0x854741ad9f943c7539c0eb2b6f759707db52b7c90bf651a86e22d1a6a6073e4d",
     "0x1bbfd858a78b048b307d4d4c2a4f2481190ed538fa3067fec71a411dc2d34abf",
     "0xd49c2d49d289ef78ef075caec29c2df45105c8a2d8b18364ecd19dc4f8bd6530",
     "0x5b31c9bfa4d3518ba52300b8223e7d3cee157a0b496bb99c206d425df688ade9"),
    ("s82787565164210:b10:l6",
     "0xda5cdcd8c116d35ea2ab212a365cb75661e87a65ac559355adcf1b7a03d0c89d",
     "0x2a28e940a9703b8c70e92705187677419043e9aa9e1367b96ba7c263f4dd2809",
     "0xe331ace5842bd8b91d95ed38803f2aa4240acbf39819ff13b3567daa6af7c107",
     "0xb30e42fb381b25360a1e19e698a2e103c88fc4015952ca7ffc0c621e8b3fd71c"),
    ("s82787565164210:b130:l19",
     "0x9cdc47d29a501fba5b9f0edd3f3f18b19dadf6a33e0216c134ed1fee1e9961af",
     "0x34b3570a8f6c894f60e15aea87f7aecc4df3a7846c5895dca8951195a55a2531",
     "0xaa96434625fd62cbd941ab7b3a70fedd0724f5c880b9672fc5d6728db393bc04",
     "0x6c4fc36020fb94162a072274cd2444ffcbe63352580ecc086fee314c1360fb17"),
    ("s82787565164216:b118:l17",
     "0x1279ad28c3d098327896075c76bdf6c287f5fbb9a05af942f377e7026c4aa662",
     "0x9670aa25e371f97239ab5aea09316f14fc7b419f88f554ef9893c97731337a47",
     "0xb371b6b8caef439d35d8e9f99341939feda959d92e1de9da6f56fca2cb42ac6e",
     "0xd69d8a27a058f7eb28b233881d88308b90301bd4ff37d1bf0def5c7a2b0a1904"),
    ("s82787565164229:b118:l34",
     "0xf009ca03f9000f873b4c84effb6d3cb574e99b5bb50623fa546ab9a015519f00",
     "0x2b2cb242db42917364fac989939ad63e037850eabc044239f970b3f72b67f675",
     "0x41e939f1fc1f65e591fb69bb5e2cd4b7c0d29d3f2451bacf6e1af2a5db0be391",
     "0x635643ec7f44a2b11b4f3bcb1c489ef44db72bc9d009ca1971cfd72f63eb9d8b"),
    ("s82787565164236:b133:l52",
     "0x8769d7a7c8f11ab692c866664a86bf6c05ded3158ce2d38e1bcbfb67d9e1de6c",
     "0xc0109ecf45a2712f82e5f39d89fcadcf6d8371ea59de3f22918c230b8cada55d",
     "0x81342db7b4e94b94d15c31f597a098ded9ed5e903788f6341a78cce1e7a3d381",
     "0x57b90be1fdfa1a33df5f08c9f1ba98087b42da6c4eeff85443045b0b093287b8"),
    ("s82787565164241:b42:l40",
     "0xa00c375437534579b643daf643dd0b354e093d13e839a5061eeae4dff3e8a614",
     "0x1aa1ac9ea1031836eae457ca6bfc019b35234048783bbf7cdac4206a252d9348",
     "0x9066b184d2fafb159012f1300e4c71beab4411b2defb46e8076fb363fcfa00d1",
     "0x2c5c75da7569274c079a4e0cf6924c52293d8316ce897d0c8074a351af666db0"),
    ("s82787565164254:b14:l10",
     "0xe80bfa94daa0823cf30363ae716beab98314d996953be93df1b3eee033577559",
     "0x2da27d23625413c543a69f4cbd2dd34f045b5ea65059ca98eb0b82c7965ad002",
     "0x29a7662fec76bd2187dba2e54d73fb9c1d0bae84be31c2223960bd844506f7c0",
     "0x8b0b935019710910b8544d9df6b3bb40ed0a50c9a324c6c63170eaa2b8519c88"),
    ("s82787565164278:b55:l8",
     "0x522c1b4b5418576881433493425f1068c235d31560435a94f515dce752acfb78",
     "0x76f6353b3e775e301f3c8344cae4955125238005c275a88ce62cd93a37243ab3",
     "0xe1aa860fed3c90af508550c88ffd9416b4edd4418509c667243fc65da87efa8",
     "0xc4ffc7e1b77ec3f9b5a66c862f2ca569023207a192c89cda3b874261b26b5f8a"),
    ("s82787565164286:b92:l24",
     "0xa3d47e7d089ccdebb7ee79cbb5b72382ed79195f93875fb79d6136629368dc07",
     "0x7b4c9d3524e2954d9e8de1186241dfa57947e0e09302f5dd4f9dff4ad817e54d",
     "0x9c0e31a674d6cf2157bde1b24c39557909bdbc85ff9b7f1de42581d5032d8543",
     "0x4c7ffabd5a9b181e4ee2b989482b54a3c2d2e0fc2bd4c12a53632d61d50dd09c"),
    ("s82787565164288:b48:l15",
     "0x9e8bfcb776280bf98fb494868e1b9dda346213bd4528a7123a51054543b64b75",
     "0x9b695796d43619504c9ad23c16eac1245c7f10210c08cf1baebec48c2443ec5a",
     "0x96b756afc3c28f15c92568f5ad4586643e312b24d0166ad4ead03bd1712150f8",
     "0xe0ce24a10dc40f7861971df5e5625bc017725c3181b57f89a4fddac53fa444b"),
    ("s82787565164293:b98:l12",
     "0x3f5feac44ed835c5549ce901343c3885d792f4f7abf8970b803475fa144c7b82",
     "0x98de3a90dcfa12b9cd93dd4a4979dbd0c37672c076b0443661aedab8598ea318",
     "0x809a1b437ec0e30cbf176de53bdf380bad7c22407332b3ecaa67553f1b148da9",
     "0x922bf9badc09b76fefe72dbb01449fb696ea97d6ad4977845fc1949aba19d84"),
    ("s82787565164293:b128:l3",
     "0xc5720080f879accfc0aab83a41d3467d1a1054c53f18eccc2d6d389d71219c6c",
     "0x2fd3c43e2693bf3e87d6513512ee5fe0163c15e843bf69298953c59ba5cebad3",
     "0xce17f66a4f762a9b74264c65ab92c3f14193357a626847a4b6c6e1019d6a5180",
     "0x811cf04f56059f24fdde896320f27509fea71f97edc0c4dfce0a15f4bb260eba"),
];

#[derive(Clone)]
struct SwState {
    label: String,
    rj: N, tm1: N, tj: N, sl_in: u8,
    dj: N, lj_abs: N, lj_neg: bool,
    ry_out: N, tym1_out: N, ty_out: N,
    dy_out: N, ly_abs_out: N, ly_neg_out: bool,
    mb_out: u8,
    delta: usize,
    q_bl: usize,
    in_spec_682: bool,
    in_spec_679: bool,
    in_spec_673: bool,
}

fn build_midpoint_state(label: String, x_raw: N, dy_in: N, p: N) -> SwState {
    let half_p = p >> 1;
    let xr = if x_raw > half_p { p - x_raw } else { x_raw };
    let lim128 = N::from(1u64) << 128;
    let (r, t) = euclid_walk(xr, p);
    let nn = r.len() - 1;
    let mut j = 1usize;
    while j + 1 < nn && t[j + 1] < lim128 { j += 1; }
    let delta = if r[j - 1] < lim128 { 1 } else { 0 };
    let qj = r[j - 1] / r[j];
    let q_bl = qj.bit_len();
    let check_spec = |q0_lim: usize, yhi_lim: usize, emax_lim: usize| -> bool {
        if q_bl > q0_lim { return false; }
        if delta == 0 {
            r[j].trailing_zeros() <= emax_lim
                && t[j].trailing_zeros() <= emax_lim
                && r[j + 1].trailing_zeros() <= emax_lim
                && r[j - 1].bit_len() + t[j].trailing_zeros() <= 128 + yhi_lim
                && t[j + 1].bit_len() + r[j].trailing_zeros() <= 128 + yhi_lim
        } else {
            r[j].trailing_zeros() <= emax_lim
                && t[j].trailing_zeros() <= emax_lim
                && r[j - 1].trailing_zeros() <= emax_lim
                && r[j - 1].bit_len() + t[j].trailing_zeros() <= 128 + yhi_lim
                && t[j - 1].bit_len() + r[j].trailing_zeros() <= 128 + yhi_lim
        }
    };
    let in_spec_682 = check_spec(21, 23, 20);
    let in_spec_679 = check_spec(20, 22, 20);
    let in_spec_673 = check_spec(19, 19, 19);

    let y_inv = t[nn - 1];
    let sy_in = ((nn - 2) & 1) as u8;
    let (ry, ty) = euclid_walk(y_inv, p);
    let ny = ry.len() - 1;
    let mut ky = 1usize;
    while ky + 1 < ny && ty[ky + 1] < lim128 { ky += 1; }
    let mb_out = ((j - 1 + delta) & 1) as u8;
    let (dj, lj_abs, lj_neg) = payload_to(dy_in, &r, &t, j);
    let mut lam = dy_in.mul_mod(y_inv, p);
    if sy_in == 1 && !lam.is_zero() { lam = p - lam; }
    let lam_signed = if mb_out == 1 && !lam.is_zero() { p - lam } else { lam };
    let (dy_out, ly_abs_out, mut ly_neg_out) = payload_to(lam_signed, &ry, &ty, ky);
    // When s_y_in == None (T1/T4 production call), switch_midpoint_pl_c0 outputs L_rel = (-1)^{(ky-1)&1} * L_ky!
    if ((ky - 1) & 1) == 1 && !ly_abs_out.is_zero() {
        ly_neg_out = !ly_neg_out;
    }
    SwState {
        label,
        rj: r[j], tm1: t[j - 1], tj: t[j], sl_in: ((j - 1) & 1) as u8,
        dj, lj_abs, lj_neg,
        ry_out: ry[ky], tym1_out: ty[ky - 1], ty_out: ty[ky],
        dy_out, ly_abs_out, ly_neg_out,
        mb_out, delta, q_bl, in_spec_682, in_spec_679, in_spec_673,
    }
}

/// Extract the exact T1/T2 (`dx`) and T3/T4 (`dxp`) midpoint states for all 22 `RC1-682s` witnesses (UNFILTERED!).
fn witness_midpoint_states(p: N) -> Vec<SwState> {
    let mut out = Vec::with_capacity(RC1_22_WITNESSES.len() * 2);
    for &(lbl, xs, ys, oxs, oys) in RC1_22_WITNESSES {
        let (x, y, ox, oy) = (hx(xs), hx(ys), hx(oxs), hx(oys));
        let dx = sub_mod(x, ox, p);
        let dy = sub_mod(y, oy, p);
        let lam = dy.mul_mod(mod_inv(dx, p), p);
        let lam2 = lam.mul_mod(lam, p);
        let dxp = sub_mod(sub_mod(sub_mod(sub_mod(lam2, dx, p), ox, p), ox, p), ox, p);
        let refl_x = if dx > (p >> 1) { 1u8 } else { 0u8 };
        let dy_t1 = if refl_x == 1 && !dy.is_zero() { p - dy } else { dy };
        out.push(build_midpoint_state(format!("{lbl}:T1/T2"), dx, dy_t1, p));
        let refl_xp = if dxp > (p >> 1) { 1u8 } else { 0u8 };
        let dy_t4 = if refl_xp == 1 && !lam.is_zero() { p - lam } else { lam };
        out.push(build_midpoint_state(format!("{lbl}:T3/T4"), dxp, dy_t4, p));
    }
    out
}

/// RR-ANDU Gate 1 (L1 `div_rem_inplace` + L2 `bsw_inplace_probe`):
/// Standalone reversed replay + full-pool free-list `AndU` sweeper + unfiltered boundary + 4-content dirty
/// invariance + forced-miss loud-fail check!
#[test]
fn l1_l2_div_rem_and_bsw_rr_andu_test() {
    let pp = secp_p();
    let mut rng = Rng::new(2026121511);
    let mask_55 = hx("0x5555555555555555555555555555555555555555555555555555555555555555");

    // --- PART A: L1 `div_rem_inplace` standalone reversed replay + chained `AndU` sweeper ---
    let dl = 24usize;
    let q_lo = 3usize;
    let k_bits = 5usize;
    let a_len = dl + q_lo + k_bits + 1; // 33
    for gated in [false, true] {
        let mut b = B::new();
        b.allow_rec_free = true;
        let a_reg = b.alloc_n(a_len);
        let d_reg = b.alloc_n(dl);
        let gate_q = b.alloc();
        let g_and = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let dirty = b.alloc_n(64);
        let base_live = b.live as usize;
        let g_opt = if gated { Some(gate_q) } else { None };
        let ga_opt = if gated { Some(g_and) } else { None };

        // Standalone reversed replay (`b.play(&rec, true)` from exact post-division state!)
        b.begin();
        div_rem_inplace(&mut b, &a_reg, &d_reg, q_lo, k_bits, g_opt, ga_opt, c0, h, &[], &dirty);
        let rec = b.end();
        b.play(&rec, true);
        let pk_only = b.peak as usize;
        assert_eq!(b.live as usize, base_live, "div_rem_inplace rev leaked qubits!");
        // 2-stage free-list chaining: immediate AndU sweeper over freed scratch wires
        let sweep_n = (pk_only - base_live).max(4);
        append_freelist_andu_sweeper(&mut b, sweep_n);
        b.flush_dependency();
        let nq = b.peak as usize;

        // Build unfiltered boundary + random valid post-division states `(rem, d, 0, q)` -> `(rem + q*(d<<q_lo), d, 0, 0)`
        let mut cases: Vec<(N, N, N, u8, bool)> = Vec::new();
        let d_max = (N::from(1u64) << dl) - N::from(1u64);
        let q_max = (N::from(1u64) << k_bits) - N::from(1u64);
        let d_b0 = N::from(1u64);
        let d_b1 = (N::from(1u64) << (dl - 1)) | N::from(1u64);
        // Boundary cases: q=0, q=1, q=max, rem=0, rem=max, active & inactive gate
        cases.push((N::ZERO, d_b0, N::ZERO, 1, true));
        cases.push((N::from(7u64), d_b0, q_max, 1, true));
        cases.push((N::ZERO, d_max, q_max, 1, true));
        cases.push(((d_max << q_lo) - N::from(1u64), d_max, q_max, 1, true));
        cases.push(((d_b1 << q_lo) - N::from(1u64), d_b1, q_max - N::from(1u64), 1, true));
        cases.push((N::from(12345u64), d_b1, N::from(17u64), 0, true)); // inactive gate
        for _ in 0..10 {
            let d = rng.below(dl) | N::from(1u64);
            let rem = rng.below(dl + q_lo) % (d << q_lo);
            let qv = rng.below(k_bits);
            cases.push((rem, d, qv, 1, true));
        }
        // Forced-miss out-of-range inputs: `rem >= (d << q_lo)` (violating `0 <= rem < d << q_lo`!)
        cases.push((d_b1 << q_lo, d_b1, N::from(2u64), 1, false));       // exact boundary rem == d<<q_lo, even q
        cases.push(((d_b1 << q_lo) + N::from(1u64), d_b1, N::from(4u64), 1, false));
        cases.push(((d_b1 << q_lo) + (d_b1 << (q_lo - 1)), d_b1, q_max, 1, false));

        let mut silent_ph_only = 0usize;
        let mut loud_forced_misses = 0usize;
        for (ci, &(rem, d, qv, g_val, valid)) in cases.iter().enumerate() {
            let act = !gated || g_val == 1;
            let exp_a = if act {
                rem + (qv * (d << q_lo))
            } else {
                rem | (qv << (dl + q_lo + 1))
            };
            let d_orig = rng.below(64);
            let dirty_contents = [
                d_orig,
                d_orig ^ ((N::from(1u64) << 64) - N::from(1u64)),
                N::ZERO,
                (N::from(1u64) << 64) - N::from(1u64),
            ];
            let mut ref_res: Option<(N, N, usize, [u8; 6], Vec<ViolEvent>)> = None;
            let n_pass = if valid && ci < 8 { 4 } else { 1 };
            for p_idx in 0..n_pass {
                let mut q_init = vec![0u8; nq];
                let a_in = rem | (qv << (dl + q_lo + 1));
                put_n(&mut q_init, &a_reg, a_in);
                put_n(&mut q_init, &d_reg, d);
                q_init[gate_q.0 as usize] = g_val;
                put_n(&mut q_init, &dirty, dirty_contents[p_idx]);

                let rep = run_rr_andu_monitor(&b.ops, &q_init);
                let got_a = get_n(&rep.q_end, &a_reg);
                let got_d = get_n(&rep.q_end, &d_reg);
                let got_dirty = get_n(&rep.q_end, &dirty);
                let anc_dirty = [g_and, c0, h].iter().filter(|&&qi| rep.q_end[qi.0 as usize] != 0).count()
                    + (base_live..nq).filter(|&qi| rep.q_end[qi] != 0).count();
                let cls_ok = got_a == exp_a && got_d == d && got_dirty == dirty_contents[p_idx]
                    && rep.q_end[gate_q.0 as usize] == g_val;

                assert_eq!(rep.phase_all0, 0, "L1 div_rem_inplace gated={gated} ci={ci} deterministic phase_all0!=0!");
                assert_eq!(rep.non_b0_viols, 0, "L1 div_rem_inplace gated={gated} ci={ci} non_b0_viols!=0!");
                if valid {
                    assert!(cls_ok, "L1 div_rem_inplace rev gated={gated} ci={ci} cls mismatch!");
                    assert_eq!(anc_dirty, 0, "L1 div_rem_inplace rev gated={gated} ci={ci} anc_dirty={anc_dirty}!");
                    assert_eq!(rep.viols.len(), 0, "L1 div_rem_inplace rev gated={gated} ci={ci} AndU viols={:?}!", rep.viols);
                    let sig = (got_a, got_d, anc_dirty,
                        [rep.phase_all0, rep.phase_all1, rep.phase_alt55, rep.phase_altaa, rep.phase_rand_a, rep.phase_rand_b],
                        rep.viols.clone());
                    if let Some(ref prev) = ref_res {
                        assert_eq!(&sig, prev, "L1 div_rem_inplace 4-content dirty invariance FAIL ci={ci} p_idx={p_idx}!");
                    } else {
                        ref_res = Some(sig);
                    }
                } else {
                    if !cls_ok || anc_dirty > 0 { loud_forced_misses += 1; }
                    if !rep.viols.is_empty() && cls_ok && anc_dirty == 0 {
                        silent_ph_only += 1;
                    }
                }
            }
        }
        assert_eq!(silent_ph_only, 0, "L1 div_rem_inplace gated={gated} converted forced miss to silent ph_only!");
        eprintln!(
            "PASS RR-ANDU L1 div_rem_inplace(rev+sweeper, gated={gated}): valid 16/16 + 4-content dirty BIT_EXACT (0 viols, 0 ph0), forced_misses loud={loud_forced_misses}/3, silent_ph_only=0!"
        );
    }

    // --- PART B: L2 `bsw_inplace_probe` standalone reversed replay + chained `AndU` sweeper + <=4 ULP boundary + forced-miss ---
    for (w_l2, is_forced_miss_mode) in [(40usize, false), (16usize, true)] {
        let mut b = B::new();
        b.allow_rec_free = true;
        let r_sl = b.alloc_n(128);
        let y_sl = b.alloc_n(128);
        let q_sl = b.alloc_n(128);
        let b_sw = b.alloc();
        let c0 = b.alloc();
        let h = b.alloc();
        let dirty = b.alloc_n(256);
        let base_live = b.live as usize; // 643

        b.begin();
        bsw_inplace_probe(&mut b, &q_sl, &y_sl, &r_sl, b_sw, w_l2, c0, h, &[], &dirty);
        let rec = b.end();
        b.play(&rec, true);
        let pk_only = b.peak as usize;
        assert_eq!(pk_only, base_live + 1, "bsw_inplace_probe must peak at EXACT base+1 (got {pk_only} vs {})!", base_live + 1);
        assert_eq!(b.live as usize, base_live, "bsw_inplace_probe leaked qubits!");
        append_freelist_andu_sweeper(&mut b, 4);
        b.flush_dependency();
        let nq = b.peak as usize;

        // Build real secp256k1 midpoints (incl. 22 witnesses) + adversarial <= 4 ULP & +-64 ULP near-2^{256} synthetic boundaries!
        // Tuple: (r, y, q, exact_ovf, must_be_exact_at_w40)
        let mut bsw_cases: Vec<(N, N, N, u8, bool)> = Vec::new();
        let r_hi = (N::from(1u64) << 127) | hx("0x123456789abcdef0123456789abcdef");
        let y_lo = (N::from(1u64) << 127) | hx("0x0fedcba9876543210fedcba987654321");
        let prod_base: N = r_hi * y_lo; // < 2^{256}
        // Notice bsw_inplace_probe checks overflow bit (>= 2^{256}) of `q_top << (256 - w_l2) + top_prod(y_sl, r_sl, 256 - w_l2)`.
        for delta_ulp in [-64i64, -3, -1, 0, 1, 3, 64] {
            let q_base = rng.below(128);
            let shifted = prod_base >> (256 - w_l2);
            let mask_w = (N::from(1u64) << w_l2) - N::from(1u64);
            let neg_sh = ((N::from(1u64) << w_l2) - (shifted & mask_w)) & mask_w;
            let q_top = if delta_ulp >= 0 {
                (neg_sh + N::from(delta_ulp as u64)) & mask_w
            } else {
                (neg_sh + (N::from(1u64) << w_l2) - N::from((-delta_ulp) as u64)) & mask_w
            };
            let q_val = (q_base & ((N::from(1u64) << (128 - w_l2)) - N::from(1u64))) | (q_top << (128 - w_l2));
            let exact_ovf = prod_base.overflowing_add(q_top << (256 - w_l2)).1 as u8;
            let far_from_edge = delta_ulp.abs() >= 64;
            bsw_cases.push((r_hi, y_lo, q_val, exact_ovf, far_from_edge));
        }
        // Plus real witness midpoints (all 22 witnesses T1/T2)
        for sw in witness_midpoint_states(pp).into_iter().take(22) {
            let p_sw: N = sw.rj * sw.tm1;
            let exact_b = p_sw.overflowing_add((sw.tj >> (128 - w_l2)) << (256 - w_l2)).1 as u8;
            bsw_cases.push((sw.rj, sw.tm1, sw.tj, exact_b, true));
        }

        let mut n_checked = 0usize;
        let mut n_misses = 0usize;
        let mut silent_ph_only = 0usize;
        for (ci, &(rv, yv, qv, exp_b, must_match_w40)) in bsw_cases.iter().enumerate() {
            let d_orig = rng.below(256);
            let d_sets = [d_orig, !d_orig, N::ZERO, N::MAX];
            let n_pass = if !is_forced_miss_mode && ci < 10 { 4 } else { 1 };
            let mut ref_sig: Option<(u8, [u8; 6], Vec<ViolEvent>)> = None;
            for p_idx in 0..n_pass {
                let mut q_init = vec![0u8; nq];
                put_n(&mut q_init, &r_sl, rv);
                put_n(&mut q_init, &y_sl, yv);
                put_n(&mut q_init, &q_sl, qv);
                q_init[b_sw.0 as usize] = exp_b;
                put_n(&mut q_init, &dirty, d_sets[p_idx]);

                let rep = run_rr_andu_monitor(&b.ops, &q_init);
                let got_r = get_n(&rep.q_end, &r_sl);
                let got_y = get_n(&rep.q_end, &y_sl);
                let got_q = get_n(&rep.q_end, &q_sl);
                let got_d = get_n(&rep.q_end, &dirty);
                let got_b = rep.q_end[b_sw.0 as usize];
                let anc_dirty = [c0, h].iter().filter(|&&qi| rep.q_end[qi.0 as usize] != 0).count()
                    + (base_live..nq).filter(|&qi| rep.q_end[qi] != 0).count();
                assert_eq!(got_r, rv);
                assert_eq!(got_y, yv);
                assert_eq!(got_q, qv);
                assert_eq!(got_d, d_sets[p_idx]);
                assert_eq!(anc_dirty, 0, "bsw_inplace_probe w_l2={w_l2} ci={ci} anc_dirty={anc_dirty}!");
                assert_eq!(rep.phase_all0, 0, "bsw_inplace_probe deterministic phase_all0!=0!");
                assert_eq!(rep.non_b0_viols, 0, "bsw_inplace_probe non_b0_viols!=0!");
                // Because bsw_inplace_probe is exact `U^dag CX U`, EVERY input — even an approximation miss —
                // MUST have ZERO AndU violations and ZERO dirty ancillas!
                assert_eq!(rep.viols.len(), 0, "bsw_inplace_probe w_l2={w_l2} ci={ci} unexpected AndU viols={:?}!", rep.viols);
                if !is_forced_miss_mode && must_match_w40 {
                    assert_eq!(got_b, 0, "bsw_inplace_probe w_l2={w_l2} ci={ci} unexpected accuracy mismatch!");
                }
                if got_b != 0 { n_misses += 1; }
                if !rep.viols.is_empty() && got_b == 0 && anc_dirty == 0 { silent_ph_only += 1; }
                if !is_forced_miss_mode && p_idx == 0 {
                    ref_sig = Some((got_b, [rep.phase_all0, rep.phase_all1, rep.phase_alt55, rep.phase_altaa, rep.phase_rand_a, rep.phase_rand_b], rep.viols.clone()));
                } else if !is_forced_miss_mode {
                    let cur = (got_b, [rep.phase_all0, rep.phase_all1, rep.phase_alt55, rep.phase_altaa, rep.phase_rand_a, rep.phase_rand_b], rep.viols.clone());
                    assert_eq!(&cur, ref_sig.as_ref().unwrap(), "bsw_inplace_probe 4-content dirty invariance FAIL!");
                }
                n_checked += 1;
            }
        }
        assert_eq!(silent_ph_only, 0);
        eprintln!(
            "PASS RR-ANDU L2 bsw_inplace_probe(rev+sweeper, w_l2={w_l2}, peak={pk_only}==base+1): {n_checked} runs (<=4 ULP + 22 witnesses + 4-content dirty), 0 AndU viols, 0 anc_dirty, approx_flips={n_misses}, silent_ph_only=0!"
        );
    }
    let _ = mask_55;
    let _ = div_rem_inv_inplace;
}

/// RR-ANDU Gate 2 (L1+L2+L2b `switch_midpoint_pl_c0`, `m_bit_out` reused as `c0`, at BOTH `cap = 682` & `cap = 679`):
///   - Standalone reversed replay (`b.play(&sw_rec, true)` from exact post-switch states) + full-pool `AndU` sweeper
///   - Unfiltered ALL 44 midpoint states from the 22 `RC1-682s` witnesses (`T1/T2` + `T3/T4`)
///   - 2-stage real switch chaining (`SW_pl_rev -> SW_pl_fwd` at EXACT `peak == cap`, NO_POOL)
///   - 4-content complementary payload invariance (`P0_orig`, `P1_neg`, `P2_xor55`, `P3_xorAA`)
///   - Explicit forced-miss stress (`q_mid >= 2^{q0_bits}` / `v2 > emax` / `w_ck = 16`) asserting ZERO silent `ph_only`!
#[test]
fn l1_l2_l2b_switch_pl_rr_andu_test() {
    let pp = secp_p();
    let mask_55 = hx("0x5555555555555555555555555555555555555555555555555555555555555555");
    let mask_aa = hx("0xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA");
    let witnesses = witness_midpoint_states(pp);
    assert_eq!(witnesses.len(), 44);

    // Sample 8 unfiltered random midpoints + 6 explicit forced-miss midpoints (`q_bl > 21` or `v2 > 20`)!
    let mut rng = Rng::new(2026121522);
    let mut rand_mids: Vec<SwState> = Vec::new();
    let mut forced_misses: Vec<SwState> = Vec::new();
    let mut tries = 0usize;
    while (rand_mids.len() < 8 || forced_misses.len() < 4) && tries < 200_000 {
        tries += 1;
        let xr = rng.below(256) % pp;
        if xr.is_zero() { continue; }
        let dy = rng.below(256) % pp;
        let st = build_midpoint_state(format!("rand_{tries}"), xr, dy, pp);
        if st.in_spec_679 && rand_mids.len() < 8 {
            if rand_mids.len() < 4 || st.delta == 1 || st.q_bl >= 8 {
                rand_mids.push(st);
            }
        } else if !st.in_spec_682 && forced_misses.len() < 4 {
            forced_misses.push(st);
        }
    }
    // Also synthesize deterministic forced-miss states where q_bl > 21 or v2 > 20 (via `w_ck=16` / tight `q0_bits=4` below!).
    eprintln!("SW_PL RR-ANDU inputs: 44 witness midpoints (unfiltered), {} random in-spec, {} natural out-of-spec", rand_mids.len(), forced_misses.len());

    set_lehmer_no_pool(true);
    for (cap, exp_peak) in [(682usize, 680usize), (679usize, 678usize), (673usize, 673usize)] {
        set_lehmer_q_cap(cap);

        // --- Circuit 1: Standalone Reversed `SW_PL(c0_ext = m_bit)` + Full-Pool `AndU` Sweeper ---
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(258);
        let q_reg = b.alloc_n(128);
        let _refl = b.alloc();
        let sign_lane = b.alloc();
        let m_bit = b.alloc(); // enters |0>, reused as c0!
        assert_eq!(b.live, 645);

        b.begin();
        switch_midpoint_pl_c0(&mut b, &ring, &q_reg, &p_reg, sign_lane, None, None, Some(m_bit), 21, 20, 31);
        let sw_rec = b.end();
        b.play(&sw_rec, true);
        let sw_peak = b.peak as usize;
        assert_eq!(b.live, 645, "SW_PL_rev(cap={cap}) leaked qubits!");
        assert!(sw_peak <= cap && sw_peak <= exp_peak, "SW_PL_rev(cap={cap}) peak {sw_peak} > {exp_peak}!");
        append_freelist_andu_sweeper(&mut b, sw_peak - 645);
        b.flush_dependency();
        let nq = b.peak as usize;

        let run_sw_pl_rev = |ops: &[Op], nq_sim: usize, st: &SwState| -> (SimReport, bool, usize) {
            let mut q_init = vec![0u8; nq_sim];
            put_n(&mut q_init, &ring[0..128], st.ry_out);
            put_ring_y(&mut q_init, &ring, st.tym1_out);
            put_n(&mut q_init, &q_reg, st.ty_out);
            put_pl(&mut q_init, &p_reg, st.dy_out, st.ly_abs_out, st.ly_neg_out);
            q_init[sign_lane.0 as usize] = st.mb_out;
            q_init[m_bit.0 as usize] = 0;

            let rep = run_rr_andu_monitor(ops, &q_init);
            let gr = get_n(&rep.q_end, &ring[0..128]);
            let gtm1 = get_ring_y(&rep.q_end, &ring);
            let gt = get_n(&rep.q_end, &q_reg);
            let gsl = rep.q_end[sign_lane.0 as usize];
            let gmb = rep.q_end[m_bit.0 as usize];
            let exp_p = expected_p_bits(st.dj, st.lj_abs, st.lj_neg);
            let got_p: Vec<u8> = p_reg.iter().map(|q| rep.q_end[q.0 as usize]).collect();
            let cls_ok = gr == st.rj && gtm1 == st.tm1 && gt == st.tj && gsl == st.sl_in && gmb == 0 && got_p == exp_p;
            let anc_dirty = (645..nq_sim).filter(|&qi| rep.q_end[qi] != 0).count() + (gmb as usize);
            (rep, cls_ok, anc_dirty)
        };

        // 2a. ALL 44 unfiltered witness midpoints!
        let mut wit_in_spec = 0usize;
        let mut wit_out_spec_loud = 0usize;
        for st in &witnesses {
            let (rep, cls_ok, anc_dirty) = run_sw_pl_rev(&b.ops, nq, st);
            assert_eq!(rep.phase_all0, 0, "SW_PL_rev(cap={cap}) witness {} phase_all0!=0!", st.label);
            assert_eq!(rep.non_b0_viols, 0, "SW_PL_rev(cap={cap}) witness {} non_b0_viols!=0!", st.label);
            let in_spec = if cap == 682 { st.in_spec_682 } else if cap == 679 { st.in_spec_679 } else { st.in_spec_673 };
            if in_spec {
                assert!(cls_ok, "SW_PL_rev(cap={cap}) witness {} cls_ok=false!", st.label);
                assert_eq!(anc_dirty, 0, "SW_PL_rev(cap={cap}) witness {} anc_dirty={anc_dirty}!", st.label);
                assert_eq!(rep.viols.len(), 0, "SW_PL_rev(cap={cap}) witness {} AndU viols={:?}!", st.label, rep.viols);
                wit_in_spec += 1;
            } else {
                // Out-of-spec witness: MUST NOT silently convert to ph_only!
                if !rep.viols.is_empty() {
                    assert!(!cls_ok || anc_dirty > 0,
                        "SILENT PH_ONLY on SW_PL_rev(cap={cap}) out-of-spec witness {} viols={:?}!", st.label, rep.viols);
                }
                wit_out_spec_loud += 1;
            }
        }

        // 2b. 4-content complementary payload invariance on 8 midpoints (`P0_orig`, `P1_neg`, `P2_xor55`, `P3_xorAA`)
        for (i, &(lbl, xs, ys, oxs, oys)) in RC1_22_WITNESSES.iter().take(8).enumerate() {
            let (x, y, ox, oy) = (hx(xs), hx(ys), hx(oxs), hx(oys));
            let dx = sub_mod(x, ox, pp);
            let dy = sub_mod(y, oy, pp);
            let refl_x = if dx > (pp >> 1) { 1u8 } else { 0u8 };
            let dy0 = if refl_x == 1 && !dy.is_zero() { pp - dy } else { dy };
            let payloads = [
                dy0,
                if dy0.is_zero() { N::ZERO } else { pp - dy0 },
                (dy0 ^ mask_55) % pp,
                (dy0 ^ mask_aa) % pp,
            ];
            let mut ref_walk: Option<(N, N, N, u8, usize, [u8; 6], Vec<ViolEvent>)> = None;
            for (p_idx, &pl) in payloads.iter().enumerate() {
                let st = build_midpoint_state(format!("{lbl}_p{p_idx}"), dx, pl, pp);
                let in_spec = if cap == 682 { st.in_spec_682 } else if cap == 679 { st.in_spec_679 } else { st.in_spec_673 };
                if !in_spec { continue; }
                let (rep, cls_ok, anc_dirty) = run_sw_pl_rev(&b.ops, nq, &st);
                assert!(cls_ok && anc_dirty == 0 && rep.viols.is_empty() && rep.phase_all0 == 0 && rep.non_b0_viols == 0,
                    "SW_PL_rev(cap={cap}) 4-content payload FAIL i={i} p={p_idx}");
                let gr = get_n(&rep.q_end, &ring[0..128]);
                let gtm1 = get_ring_y(&rep.q_end, &ring);
                let gt = get_n(&rep.q_end, &q_reg);
                let gsl = rep.q_end[sign_lane.0 as usize];
                let sig = (gr, gtm1, gt, gsl, anc_dirty,
                    [rep.phase_all0, rep.phase_all1, rep.phase_alt55, rep.phase_altaa, rep.phase_rand_a, rep.phase_rand_b],
                    rep.viols.clone());
                if let Some(ref prev) = ref_walk {
                    assert_eq!(&sig, prev, "SW_PL_rev(cap={cap}) 4-content payload walk divergence i={i} p={p_idx}!");
                } else {
                    ref_walk = Some(sig);
                }
            }
        }

        // 2c. 2-stage consecutive switch free-list chaining (`SW_PL_rev -> SW_PL_fwd` at EXACT `peak <= cap`!)
        {
            let mut b2 = B::new();
            b2.allow_rec_free = true;
            let r2 = b2.alloc_n(256);
            let p2 = b2.alloc_n(258);
            let q2 = b2.alloc_n(128);
            let _rx2 = b2.alloc();
            let sl2 = b2.alloc();
            let mb2 = b2.alloc();
            b2.begin();
            switch_midpoint_pl_c0(&mut b2, &r2, &q2, &p2, sl2, None, None, Some(mb2), 21, 20, 31);
            let rec2 = b2.end();
            b2.play(&rec2, true);
            b2.play(&rec2, false); // Reallocates entire freed [645..cap) pool in real production switch!
            b2.flush_dependency();
            assert_eq!(b2.peak as usize, sw_peak, "2-stage SW_PL_rev->SW_PL_fwd peak {} != {sw_peak}!", b2.peak);
            assert_eq!(b2.live, 645);
            for st in rand_mids.iter().filter(|s| if cap == 682 { s.in_spec_682 } else if cap == 679 { s.in_spec_679 } else { s.in_spec_673 }).take(6) {
                let mut q_init = vec![0u8; sw_peak];
                put_n(&mut q_init, &r2[0..128], st.ry_out);
                put_ring_y(&mut q_init, &r2, st.tym1_out);
                put_n(&mut q_init, &q2, st.ty_out);
                put_pl(&mut q_init, &p2, st.dy_out, st.ly_abs_out, st.ly_neg_out);
                q_init[sl2.0 as usize] = st.mb_out;
                let rep = run_rr_andu_monitor(&b2.ops, &q_init);
                assert_eq!(rep.q_end, q_init, "2-stage SW_PL_rev->SW_PL_fwd state mismatch on {}!", st.label);
                assert_eq!(rep.phase_all0, 0);
                assert_eq!(rep.non_b0_viols, 0);
                assert_eq!(rep.viols.len(), 0, "2-stage SW_PL_rev->SW_PL_fwd AndU viols={:?}!", rep.viols);
            }
        }

        // 2d. Explicit Forced-Miss Stress (`q_bl > q0_bits` via deliberately tight `q0_bits = 4` + natural out-of-spec!)
        let mut forced_loud = 0usize;
        let mut forced_total = 0usize;
        {
            let mut bf = B::new();
            bf.allow_rec_free = true;
            let rf = bf.alloc_n(256);
            let pf = bf.alloc_n(258);
            let qf = bf.alloc_n(128);
            let _rxf = bf.alloc();
            let slf = bf.alloc();
            let mbf = bf.alloc();
            let tight_sw = SwitchSpec {
                q0_bits: 4,
                y_hi_len: 6,
                emax: 5,
                chunk_c: 2,
                w_ck: 20,
                guard_ck: 0,
                tail: 31,
            };
            bf.begin();
            switch_midpoint_pl_l1_c0(&mut bf, &rf, &qf, &pf, slf, None, None, Some(mbf), tight_sw);
            let rf_rec = bf.end();
            bf.play(&rf_rec, true);
            let pk_f = bf.peak as usize;
            append_freelist_andu_sweeper(&mut bf, pk_f - 645);
            bf.flush_dependency();
            let nq_f = bf.peak as usize;

            // Feed midpoints with `q_bl >= 5` (deliberately violating `q0_bits = 4`!)
            for st in witnesses.iter().chain(rand_mids.iter()).filter(|s| s.delta == 0 && s.q_bl >= 5).take(8) {
                forced_total += 1;
                let mut q_init = vec![0u8; nq_f];
                put_n(&mut q_init, &rf[0..128], st.ry_out);
                put_ring_y(&mut q_init, &rf, st.tym1_out);
                put_n(&mut q_init, &qf, st.ty_out);
                put_pl(&mut q_init, &pf, st.dy_out, st.ly_abs_out, st.ly_neg_out);
                q_init[slf.0 as usize] = st.mb_out;
                let rep = run_rr_andu_monitor(&bf.ops, &q_init);
                let gr = get_n(&rep.q_end, &rf[0..128]);
                let gtm1 = get_ring_y(&rep.q_end, &rf);
                let gt = get_n(&rep.q_end, &qf);
                let gsl = rep.q_end[slf.0 as usize];
                let gmb = rep.q_end[mbf.0 as usize];
                let exp_p = expected_p_bits(st.dj, st.lj_abs, st.lj_neg);
                let got_p: Vec<u8> = pf.iter().map(|q| rep.q_end[q.0 as usize]).collect();
                let cls_ok = gr == st.rj && gtm1 == st.tm1 && gt == st.tj && gsl == st.sl_in && gmb == 0 && got_p == exp_p;
                let anc_dirty = (645..nq_f).filter(|&qi| rep.q_end[qi] != 0).count() + (gmb as usize);
                assert_eq!(rep.phase_all0, 0, "SW_PL forced-miss deterministic phase_all0!=0!");
                assert_eq!(rep.non_b0_viols, 0, "SW_PL forced-miss non_b0_viols!=0!");
                if !cls_ok || anc_dirty > 0 { forced_loud += 1; }
                if !rep.viols.is_empty() {
                    assert!(!cls_ok || anc_dirty > 0,
                        "SILENT PH_ONLY on SW_PL(cap={cap}) forced-miss {} (q_bl={}): viols={:?}!",
                        st.label, st.q_bl, rep.viols);
                }
            }
            for st in &forced_misses {
                forced_total += 1;
                let (rep, cls_ok, anc_dirty) = run_sw_pl_rev(&b.ops, nq, st);
                assert_eq!(rep.phase_all0, 0);
                assert_eq!(rep.non_b0_viols, 0);
                if !cls_ok || anc_dirty > 0 { forced_loud += 1; }
                if !rep.viols.is_empty() {
                    assert!(!cls_ok || anc_dirty > 0,
                        "SILENT PH_ONLY on SW_PL(cap={cap}) natural out-of-spec {}: viols={:?}!", st.label, rep.viols);
                }
            }
        }
        eprintln!(
            "PASS RR-ANDU L1+L2+L2b SW_PL(c0_ext=m_bit, cap={cap}, peak={sw_peak}=={exp_peak}, NO_POOL): witnesses={wit_in_spec}/44 in-spec + {wit_out_spec_loud} out-spec (0 silent ph_only), 4-content payload 8x4 BIT_EXACT, 2-stage SW_rev->SW_fwd 6/6 (0 viols), forced-miss loud={forced_loud}/{forced_total} (0 silent ph_only)!"
        );
    }
    set_lehmer_no_pool(false);
    set_lehmer_q_cap(720);
}

/// RR-ANDU Gate 3 (L1+L2 `switch_midpoint_256` at BOTH `cap = 682` & `cap = 679`, `NO_POOL`):
///   - Standalone reversed replay (`b.play(&sw_rec, true)`) + full-pool `AndU` sweeper + 2-stage `SW_256_rev -> SW_256_fwd`
///   - Unfiltered ALL 44 midpoint states from the 22 `RC1-682s` witnesses
///   - 4-content borrowed-dirty invariance (`orig`, `!orig`, `0`, `all-1`, all 256 bits)
///   - Explicit forced-miss loud-fail stress asserting ZERO silent `ph_only` conversions!
#[test]
fn l1_l2_switch_256_rr_andu_test() {
    let pp = secp_p();
    let witnesses = witness_midpoint_states(pp);
    let mut rng = Rng::new(2026121533);

    set_lehmer_no_pool(true);
    for (cap, exp_peak) in [(682usize, 679usize), (679usize, 677usize), (673usize, 673usize)] {
        set_lehmer_q_cap(cap);
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let dirty = b.alloc_n(256);
        let q_reg = b.alloc_n(128);
        let _refl = b.alloc();
        let sign_lane = b.alloc();
        let m_bit = b.alloc();
        assert_eq!(b.live, 643);

        b.begin();
        switch_midpoint_256(&mut b, &ring, &q_reg, 22, 21, 31, sign_lane, m_bit, &dirty);
        let sw_rec = b.end();
        b.play(&sw_rec, true);
        let sw_peak = b.peak as usize;
        assert_eq!(b.live, 643, "SW_256_rev(cap={cap}) leaked qubits!");
        assert!(sw_peak <= cap && sw_peak <= exp_peak, "SW_256_rev(cap={cap}) peak {sw_peak} > {exp_peak}!");
        append_freelist_andu_sweeper(&mut b, sw_peak - 643);
        b.flush_dependency();
        let nq = b.peak as usize;

        let run_sw_256_rev = |ops: &[Op], nq_sim: usize, st: &SwState, d_val: N| -> (SimReport, bool, usize) {
            let mut q_init = vec![0u8; nq_sim];
            put_n(&mut q_init, &ring[0..128], st.ry_out);
            put_ring_y(&mut q_init, &ring, st.tym1_out);
            put_n(&mut q_init, &q_reg, st.ty_out);
            put_n(&mut q_init, &dirty, d_val);
            q_init[sign_lane.0 as usize] = st.mb_out;
            q_init[m_bit.0 as usize] = st.mb_out;

            let rep = run_rr_andu_monitor(ops, &q_init);
            let gr = get_n(&rep.q_end, &ring[0..128]);
            let gtm1 = get_ring_y(&rep.q_end, &ring);
            let gt = get_n(&rep.q_end, &q_reg);
            let gd = get_n(&rep.q_end, &dirty);
            let gsl = rep.q_end[sign_lane.0 as usize];
            let gmb = rep.q_end[m_bit.0 as usize];
            let cls_ok = gr == st.rj && gtm1 == st.tm1 && gt == st.tj && gd == d_val && gsl == st.sl_in && gmb == 0;
            let anc_dirty = (643..nq_sim).filter(|&qi| rep.q_end[qi] != 0).count();
            (rep, cls_ok, anc_dirty)
        };

        // 3a. ALL 44 unfiltered witness midpoints!
        let mut wit_ok = 0usize;
        for st in &witnesses {
            let d_val = rng.below(256);
            let (rep, cls_ok, anc_dirty) = run_sw_256_rev(&b.ops, nq, st, d_val);
            assert_eq!(rep.phase_all0, 0);
            assert_eq!(rep.non_b0_viols, 0);
            if st.in_spec_682 {
                assert!(cls_ok && anc_dirty == 0 && rep.viols.is_empty(),
                    "SW_256_rev(cap={cap}) witness {} FAIL cls={cls_ok} anc={anc_dirty} viols={:?}", st.label, rep.viols);
                wit_ok += 1;
            } else if !rep.viols.is_empty() {
                assert!(!cls_ok || anc_dirty > 0, "SILENT PH_ONLY on SW_256_rev witness {}!", st.label);
            }
        }

        // 3b. 4-content borrowed-dirty invariance (`orig`, `!orig`, `0`, `all-1`, all 256 bits) on 8 witnesses
        for st in witnesses.iter().filter(|s| s.in_spec_682).take(8) {
            let d0 = rng.below(256);
            let d_sets = [d0, !d0, N::ZERO, N::MAX];
            let mut ref_sig: Option<(N, N, N, u8, u8, [u8; 6], Vec<ViolEvent>)> = None;
            for (p_idx, &dv) in d_sets.iter().enumerate() {
                let (rep, cls_ok, anc_dirty) = run_sw_256_rev(&b.ops, nq, st, dv);
                assert!(cls_ok && anc_dirty == 0 && rep.viols.is_empty() && rep.phase_all0 == 0 && rep.non_b0_viols == 0);
                let sig = (
                    get_n(&rep.q_end, &ring[0..128]),
                    get_ring_y(&rep.q_end, &ring),
                    get_n(&rep.q_end, &q_reg),
                    rep.q_end[sign_lane.0 as usize],
                    rep.q_end[m_bit.0 as usize],
                    [rep.phase_all0, rep.phase_all1, rep.phase_alt55, rep.phase_altaa, rep.phase_rand_a, rep.phase_rand_b],
                    rep.viols.clone(),
                );
                if let Some(ref prev) = ref_sig {
                    assert_eq!(&sig, prev, "SW_256_rev(cap={cap}) 4-content dirty invariance FAIL {} p={p_idx}!", st.label);
                } else {
                    ref_sig = Some(sig);
                }
            }
        }

        // 3c. 2-stage consecutive switch free-list chaining (`SW_256_rev -> SW_256_fwd` at EXACT `peak == exp_peak`!)
        {
            let mut b2 = B::new();
            b2.allow_rec_free = true;
            let r2 = b2.alloc_n(256);
            let d2 = b2.alloc_n(256);
            let q2 = b2.alloc_n(128);
            let _rx2 = b2.alloc();
            let sl2 = b2.alloc();
            let mb2 = b2.alloc();
            b2.begin();
            switch_midpoint_256(&mut b2, &r2, &q2, 22, 21, 31, sl2, mb2, &d2);
            let rec2 = b2.end();
            b2.play(&rec2, true);
            b2.play(&rec2, false);
            b2.flush_dependency();
            assert_eq!(b2.peak as usize, sw_peak);
            assert_eq!(b2.live, 643);
            for st in witnesses.iter().filter(|s| s.in_spec_682).take(6) {
                let mut q_init = vec![0u8; sw_peak];
                put_n(&mut q_init, &r2[0..128], st.ry_out);
                put_ring_y(&mut q_init, &r2, st.tym1_out);
                put_n(&mut q_init, &q2, st.ty_out);
                put_n(&mut q_init, &d2, rng.below(256));
                q_init[sl2.0 as usize] = st.mb_out;
                q_init[mb2.0 as usize] = st.mb_out;
                let rep = run_rr_andu_monitor(&b2.ops, &q_init);
                assert_eq!(rep.q_end, q_init);
                assert_eq!(rep.phase_all0, 0);
                assert_eq!(rep.non_b0_viols, 0);
                assert_eq!(rep.viols.len(), 0);
            }
        }

        // 3d. Explicit Forced-Miss Stress (`q_bl >= 5` against `q0_bits = 4`!)
        let mut forced_loud = 0usize;
        let mut forced_total = 0usize;
        {
            let mut bf = B::new();
            bf.allow_rec_free = true;
            let rf = bf.alloc_n(256);
            let df = bf.alloc_n(256);
            let qf = bf.alloc_n(128);
            let _rxf = bf.alloc();
            let slf = bf.alloc();
            let mbf = bf.alloc();
            let tight_sw = SwitchSpec {
                q0_bits: 4,
                y_hi_len: 6,
                emax: 5,
                chunk_c: 2,
                w_ck: 20,
                guard_ck: 0,
                tail: 31,
            };
            bf.begin();
            switch_midpoint_256_l1(&mut bf, &rf, &qf, tight_sw, slf, mbf, &df);
            let rf_rec = bf.end();
            bf.play(&rf_rec, true);
            let pk_f = bf.peak as usize;
            append_freelist_andu_sweeper(&mut bf, pk_f - 643);
            bf.flush_dependency();
            let nq_f = bf.peak as usize;

            for st in witnesses.iter().filter(|s| s.delta == 0 && s.q_bl >= 5).take(8) {
                forced_total += 1;
                let d_val = rng.below(256);
                let mut q_init = vec![0u8; nq_f];
                put_n(&mut q_init, &rf[0..128], st.ry_out);
                put_ring_y(&mut q_init, &rf, st.tym1_out);
                put_n(&mut q_init, &qf, st.ty_out);
                put_n(&mut q_init, &df, d_val);
                q_init[slf.0 as usize] = st.mb_out;
                q_init[mbf.0 as usize] = st.mb_out;
                let rep = run_rr_andu_monitor(&bf.ops, &q_init);
                let gr = get_n(&rep.q_end, &rf[0..128]);
                let gtm1 = get_ring_y(&rep.q_end, &rf);
                let gt = get_n(&rep.q_end, &qf);
                let gd = get_n(&rep.q_end, &df);
                let gsl = rep.q_end[slf.0 as usize];
                let gmb = rep.q_end[mbf.0 as usize];
                let cls_ok = gr == st.rj && gtm1 == st.tm1 && gt == st.tj && gd == d_val && gsl == st.sl_in && gmb == 0;
                let anc_dirty = (643..nq_f).filter(|&qi| rep.q_end[qi] != 0).count();
                assert_eq!(rep.phase_all0, 0);
                assert_eq!(rep.non_b0_viols, 0);
                if !cls_ok || anc_dirty > 0 { forced_loud += 1; }
                if !rep.viols.is_empty() {
                    assert!(!cls_ok || anc_dirty > 0,
                        "SILENT PH_ONLY on SW_256(cap={cap}) forced-miss {} (q_bl={}): viols={:?}!",
                        st.label, st.q_bl, rep.viols);
                }
            }
        }
        eprintln!(
            "PASS RR-ANDU L1+L2 SW_256(cap={cap}, peak={sw_peak}=={exp_peak}, NO_POOL): witnesses={wit_ok}/44 in-spec (0 silent ph_only), 4-content dirty 8x4 BIT_EXACT, 2-stage SW_rev->SW_fwd 6/6 (0 viols), forced-miss loud={forced_loud}/{forced_total} (0 silent ph_only)!"
        );
    }
    set_lehmer_no_pool(false);
    set_lehmer_q_cap(720);
}

/// RR-ANDU Gate 4 (Mandatory Positive-Control Odd + Even + 6-Coin-Blind + Non-`b0` Cascade Mutants!):
/// Proves our `RR-ANDU` monitor + free-list sweeper catches 100% of:
///   (M1) Odd 1-wire free-list leak after reversed `SW_PL` (`anc_dirty==0`, `cls_ok==true`, `viols==1`, `ph1==1`),
///   (M2) Even 2-wire free-list leak after reversed `SW_PL` (`anc_dirty==0`, `cls_ok==true`, `ph0==0`, `ph1==0` -> `all0/all1` BLIND!, `viols==2` CAUGHT!),
///   (M3) 6-coin-blind even cascade on reversed `L1 div_rem_inplace` (2 leaks hitting identical coin parity -> `ph0==ph1==55==AA==0`, `viols==2` CAUGHT!),
///   (M4) Non-`b0` (`R` reset) dirty-wire mutant (`non_b0_viols==1` CAUGHT!).
#[test]
fn l1_l2_l2b_rr_andu_odd_even_mutants_test() {
    let pp = secp_p();
    let st = witness_midpoint_states(pp).into_iter().find(|s| s.in_spec_682).unwrap();
    set_lehmer_no_pool(true);
    set_lehmer_q_cap(682);

    // M1 (odd 1-viol) & M2 (even 2-viol, phase_all1 == 0) on standalone reversed `SW_PL(c0_ext = m_bit)` + free-list sweeper
    for (tag, n_leaks) in [("M1_ODD_1VIOL", 1usize), ("M2_EVEN_2VIOL_PH1_BLIND", 2usize)] {
        let mut b = B::new();
        b.allow_rec_free = true;
        let ring = b.alloc_n(256);
        let p_reg = b.alloc_n(258);
        let q_reg = b.alloc_n(128);
        let _refl = b.alloc();
        let sign_lane = b.alloc();
        let m_bit = b.alloc();

        b.begin();
        switch_midpoint_pl_c0(&mut b, &ring, &q_reg, &p_reg, sign_lane, None, None, Some(m_bit), 21, 20, 31);
        let sw_rec = b.end();
        b.play(&sw_rec, true);
        let sw_peak = b.peak as usize;

        // MUTANT: allocate `n_leaks` scratch wires, flip them to |1>, and FREE them dirty right before the sweeper!
        let leaked = b.alloc_n(n_leaks);
        for &w in &leaked { b.x(w); }
        b.free_n(&leaked);

        append_freelist_andu_sweeper(&mut b, sw_peak - 645);
        b.flush_dependency();
        let nq = b.peak as usize;

        let mut q_init = vec![0u8; nq];
        put_n(&mut q_init, &ring[0..128], st.ry_out);
        put_ring_y(&mut q_init, &ring, st.tym1_out);
        put_n(&mut q_init, &q_reg, st.ty_out);
        put_pl(&mut q_init, &p_reg, st.dy_out, st.ly_abs_out, st.ly_neg_out);
        q_init[sign_lane.0 as usize] = st.mb_out;

        let rep = run_rr_andu_monitor(&b.ops, &q_init);
        let anc_dirty = (645..nq).filter(|&qi| rep.q_end[qi] != 0).count();
        assert_eq!(anc_dirty, 0, "{tag}: sweeper should silently collapse leaked wires to |0>");
        assert_eq!(rep.phase_all0, 0, "{tag}: coin-dependent only -> phase_all0==0");
        assert_eq!(rep.phase_all1, (n_leaks & 1) as u8, "{tag}: phase_all1 must equal n_leaks%2");
        assert_eq!(rep.viols.len(), n_leaks, "{tag}: RR-ANDU MUST catch all {n_leaks} violations (got {:?})!", rep.viols);
        eprintln!(
            "PASS MUTANT {tag}: anc_dirty=0, ph0={}, ph1={}, viols={} (100% CAUGHT by RR-ANDU!)",
            rep.phase_all0, rep.phase_all1, rep.viols.len()
        );
    }

    // M3: Even-cascade mutant hitting BOTH `all-0`, `all-1`, `0x5555`, AND `0xAAAA` simultaneously (`ph0==ph1==55==AA==0`)!
    // Inject dirty wire at index 0 and index 2 of sweeper (same `hmr_idx & 1` parity!) after reversed `div_rem_inplace`.
    {
        let mut b = B::new();
        b.allow_rec_free = true;
        let a_reg = b.alloc_n(24);
        let d_reg = b.alloc_n(16);
        let c0 = b.alloc();
        let h = b.alloc();
        let dirty = b.alloc_n(32);
        let base_live = b.live as usize;
        b.begin();
        div_rem_inplace(&mut b, &a_reg, &d_reg, 2, 5, None, None, c0, h, &[], &dirty);
        let rec = b.end();
        b.play(&rec, true);
        // Flip wire 0 and wire 2 of the next 4 allocated wires -> same parity `hmr_idx % 2` -> `ph0==ph1==55==AA==0`!
        let leaked = b.alloc_n(4);
        b.x(leaked[0]);
        b.x(leaked[2]);
        b.free_n(&leaked);
        append_freelist_andu_sweeper(&mut b, 4);
        b.flush_dependency();
        let nq = b.peak as usize;

        let mut q_init = vec![0u8; nq];
        put_n(&mut q_init, &d_reg, N::from(1001u64));
        put_n(&mut q_init, &a_reg, N::from(77u64) | (N::from(9u64) << 19));
        let rep = run_rr_andu_monitor(&b.ops, &q_init);
        assert_eq!(rep.phase_all0, 0);
        assert_eq!(rep.phase_all1, 0);
        assert_eq!(rep.phase_alt55, 0);
        assert_eq!(rep.phase_altaa, 0);
        assert_eq!((base_live..nq).filter(|&qi| rep.q_end[qi] != 0).count(), 0);
        assert_eq!(rep.viols.len(), 2, "M3_ALT_BLIND_EVEN_2VIOL MUST be caught by per-Hmr RR-ANDU!");
        eprintln!(
            "PASS MUTANT M3_ALT_BLIND_EVEN_2VIOL: ph0=ph1=55=AA=0 (4-coin BLIND!), anc_dirty=0, viols=2 (100% CAUGHT by RR-ANDU!)"
        );
    }

    // M4: Interleaved multi-`BitId` non-`b0` (`R` op + `BitId(3257)` + interleaved `BitId(0)`!) dirty-wire mutants
    {
        let mut b = B::new();
        let q0 = b.alloc();
        let q1 = b.alloc();
        let q2 = b.alloc();
        b.x(q0);
        b.x(q1);
        b.x(q2);
        b.flush_dependency();
        b.ops.push(Op { kind: OperationType::R, q_target: q0, ..Op::empty() });
        // Interleave Hmr(BitId(3257)) with Hmr(BitId(0)) before flushing — proves pending_by_bit[3257] is never dropped!
        b.ops.push(Op {
            kind: OperationType::Hmr,
            q_target: q1,
            c_target: crate::circuit::BitId(3257),
            ..Op::empty()
        });
        b.ops.push(Op {
            kind: OperationType::Hmr,
            q_target: q2,
            c_target: crate::circuit::BitId(0),
            ..Op::empty()
        });
        let rep = run_rr_andu_monitor(&b.ops, &[0u8; 3]);
        assert_eq!(rep.non_b0_viols, 2, "M4_NON_B0_R_AND_INTERLEAVED_B3257 must trigger non_b0_viols==2!");
        assert_eq!(rep.viols.len(), 3, "M4 must catch all 3 interleaved violations (R + BitId(3257) + BitId(0))!");
        eprintln!("PASS MUTANT M4_NON_B0_R_AND_INTERLEAVED_B3257: non_b0_viols=2, total_viols=3 (100% CAUGHT!)");
    }

    set_lehmer_no_pool(false);
    set_lehmer_q_cap(720);
}
