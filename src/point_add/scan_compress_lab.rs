//! Certified Scan-Inner-Loop Compression Kernels (`Q <= 620 / 619 / 618`, pure `{X, CX, CCX}`, `0` `Hmr`).
//!
//! Pure Rust `std`, zero external dependencies. Drop-in compatible with `walkscan_vm::Vm` / `Row = [u16; 4]`.
//!
//! Two disjoint, verified structural levers:
//! 1. **`LEVER_SCANB_FOLD125`**: Folded `nv = 125` `d_add_df1` (`b_q_offdiag_altpad_nv125` + `b_mul_vs_folded_nv125`
//!    with 3 virtual zero top bits `r_start = 3`, `out_w in {44, 46}`, `s_sh = 51`, `top_0 = 75`).
//!    Cuts `Q <= 620/619/618` `ScanB` outer-block `d_add_df1` from `177,303` raw ops/blk (`96,622` CCX/blk)
//!    to `122,982` (`w_dg=46`: `-62.57M` raw, `-54.96M` CCX at 1,152 blocks) or `119,625` (`w_dg=44`: `-66.44M` raw, `-56.65M` CCX).
//! 2. **`LEVER_SCAN_ASYM_BY_BV`**: Universal Signed-Rounded Asymmetric `(B_y < B_v, dv = 2)` Zero-Drift Quadratic Scan Kernel:
//!    - Single-ancilla `V`-only `v_only_quad_seed` (`1` clean ancilla instead of `2` or `16`, freeing `21..23` clean ancillas for `MCX`).
//!    - Asymmetric `scan_pair_asym` (`Y += V` on `B_y = B_v - dv` bits with `zero = true` on `&vel[dv - 1..]` + `5OP` top carry;
//!      `V += A` on `B_v - 1` bits using exact rotating segments).
//!    - Exact `11`-op `Q2'(v0, v1, a0, a1) -> (q0, q1)` zero-drift reload theorem:
//!      `(m_in / 4) * sum_{j=0}^3 ((v + j*a) mod 4) == m_in * Q2' - (m_in / 2) * a0`, concatenating directly into
//!      `reload_y_pair` with zero extra full adders (`+0.34` ops/step) and 100% bit-exact multi-block unwind.
//!    - Combined with two's-complement signed rounding of `A_hi` and `V_hi` (`0` inner-loop gates) and `add_signed_tail`,
//!      `m=64 By=39 Bv=41` reaches `516.70` (`sgn=false`) / `519.14` (`sgn=true`) raw ops/step (including reload + MCX + ctr),
//!      and `m=32 By=38 Bv=40 sgn=true` (`529.91` raw ops/step) strictly beats stock `m=64 B=42` on BOTH cost and tail error
//!      (`FN = 26` vs stock `51` at `sigma_init = 0.12` ULP).

use std::sync::atomic::{AtomicU8, Ordering};

pub type Row = [u16; 4];
pub const NONE: u16 = u16::MAX;

/// Default-on lever switches + deliberate break controls (inert in release builds unless set by test).
pub const LEVER_SCANB_FOLD125: bool = true;
pub const LEVER_SCAN_ASYM_BY_BV: bool = true;
pub static DEV_SCANB_FOLD125_BREAK: AtomicU8 = AtomicU8::new(0);
pub static DEV_SCAN_ASYM_BREAK: AtomicU8 = AtomicU8::new(0);
pub static DEV_SCANB_W4_BREAK: AtomicU8 = AtomicU8::new(0);

#[inline]
fn fold125_brk() -> u8 {
    DEV_SCANB_FOLD125_BREAK.load(Ordering::Relaxed)
}

#[inline]
fn asym_brk() -> u8 {
    DEV_SCAN_ASYM_BREAK.load(Ordering::Relaxed)
}

/// Lightweight reversible emitter emitting standard `Row = [u16; 4]` records (`6=X, 8=CX, 13=CCX`).
pub struct LabVm<'a> {
    out: &'a mut dyn FnMut(Row),
    caps: Vec<Vec<Row>>,
}

impl<'a> LabVm<'a> {
    pub fn new(out: &'a mut dyn FnMut(Row)) -> Self {
        Self { out, caps: Vec::new() }
    }
    #[inline]
    pub fn x(&mut self, t: u16) {
        let r = [6, t, NONE, NONE];
        if let Some(b) = self.caps.last_mut() { b.push(r); } else { (self.out)(r); }
    }
    #[inline]
    pub fn cx(&mut self, c: u16, t: u16) {
        debug_assert!(c != t, "cx on same wire {c}");
        let r = [8, c, t, NONE];
        if let Some(b) = self.caps.last_mut() { b.push(r); } else { (self.out)(r); }
    }
    #[inline]
    pub fn ccx(&mut self, a: u16, b: u16, t: u16) {
        debug_assert!(a != b && a != t && b != t, "ccx dup ({a},{b},{t})");
        let r = [13, a, b, t];
        if let Some(cap) = self.caps.last_mut() { cap.push(r); } else { (self.out)(r); }
    }
    #[inline]
    pub fn swap(&mut self, a: u16, b: u16) {
        self.cx(a, b);
        self.cx(b, a);
        self.cx(a, b);
    }
    #[inline]
    pub fn fan(&mut self, c: u16, reg: &[u16]) {
        for &q in reg { self.cx(c, q); }
    }
    #[inline]
    pub fn xs(&mut self, reg: &[u16]) {
        for &q in reg { self.x(q); }
    }
    #[inline]
    pub fn cap_begin(&mut self) {
        self.caps.push(Vec::new());
    }
    #[inline]
    pub fn cap_end(&mut self) -> Vec<Row> {
        self.caps.pop().expect("cap_end without cap_begin")
    }
    pub fn play(&mut self, blk: &[Row], rev: bool) {
        if rev {
            for &r in blk.iter().rev() {
                if let Some(cap) = self.caps.last_mut() { cap.push(r); } else { (self.out)(r); }
            }
        } else {
            for &r in blk {
                if let Some(cap) = self.caps.last_mut() { cap.push(r); } else { (self.out)(r); }
            }
        }
    }
    #[inline]
    fn maj(&mut self, x: u16, y: u16, z: u16) {
        self.cx(z, y);
        self.cx(z, x);
        self.ccx(x, y, z);
    }
    #[inline]
    fn uma(&mut self, x: u16, y: u16, z: u16) {
        self.ccx(x, y, z);
        self.cx(z, x);
        self.cx(x, y);
    }
    /// Exact in-place Cuccaro addition `b += a + c0 mod 2^n` (restoring `a` and `c0`).
    pub fn add_cuccaro(&mut self, a: &[u16], b: &[u16], c0: u16) {
        let n = a.len();
        assert_eq!(b.len(), n);
        if n == 0 { return; }
        if n == 1 {
            self.cx(c0, b[0]);
            self.cx(a[0], b[0]);
            return;
        }
        let prev = |i: usize| if i == 0 { c0 } else { a[i - 1] };
        for i in 0..n - 1 {
            self.maj(prev(i), b[i], a[i]);
        }
        self.cx(prev(n - 1), b[n - 1]);
        self.cx(a[n - 1], b[n - 1]);
        for i in (0..n - 1).rev() {
            self.uma(prev(i), b[i], a[i]);
        }
    }
    /// Exact in-place Cuccaro addition `b += a mod 2^n` where `a[zero_lo..]` are guaranteed `|0>` (`z == |0>`).
    /// Replaces full 6-op `MAJ+UMA` on the zero upper tail with 3-op half-adder ripple (`-3` ops/bit on upper ~35 bits!).
    pub fn add_zero_tail(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize) {
        let n = a.len();
        assert_eq!(b.len(), n);
        if zero_lo >= n {
            self.add_cuccaro(a, b, z);
            return;
        }
        let prev = |i: usize| if i == 0 { z } else { a[i - 1] };
        // Full MAJ on active low slice 0..zero_lo
        for i in 0..zero_lo {
            self.maj(prev(i), b[i], a[i]);
        }
        // Carry propagates across clean |0> tail a[zero_lo..n-1] using ONLY `CCX(prev, b, a)` (1 op fwd, 1 CCX+1 CX bwd = 3 ops/bit!)
        for i in zero_lo..n - 1 {
            self.ccx(prev(i), b[i], a[i]);
        }
        if n > 0 {
            self.cx(prev(n - 1), b[n - 1]);
            if zero_lo == n {
                self.cx(a[n - 1], b[n - 1]);
            }
        }
        for i in (zero_lo..n - 1).rev() {
            self.ccx(prev(i), b[i], a[i]);
            self.cx(prev(i), b[i]);
        }
        for i in (0..zero_lo).rev() {
            self.uma(prev(i), b[i], a[i]);
        }
    }
    /// Exact in-place `b += a[0..zero_lo] + 2^{zero_hi} * D mod 2^n`, where `a[zero_lo..zero_hi] == |0>` (clean)
    /// and `a[zero_hi..n]` holds arbitrary dirty bits `D` (restored untouched).
    pub fn add_zero_slice(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize, zero_hi: usize) {
        let n = a.len();
        assert!(b.len() == n && zero_lo > 0 && zero_lo <= zero_hi && zero_hi <= n);
        let prev = |i: usize| if i == 0 { z } else { a[i - 1] };
        for i in 0..zero_lo { self.maj(prev(i), b[i], a[i]); }
        for i in zero_lo..zero_hi.min(n - 1) { self.ccx(prev(i), b[i], a[i]); }
        for i in zero_hi..n - 1 { self.maj(prev(i), b[i], a[i]); }
        self.cx(prev(n - 1), b[n - 1]);
        if zero_hi < n { self.cx(a[n - 1], b[n - 1]); }
        for i in (zero_hi..n - 1).rev() { self.uma(prev(i), b[i], a[i]); }
        for i in (zero_lo..zero_hi.min(n - 1)).rev() {
            self.ccx(prev(i), b[i], a[i]);
            self.cx(prev(i), b[i]);
        }
        for i in (0..zero_lo).rev() { self.uma(prev(i), b[i], a[i]); }
    }
    /// Exact inverse of `add_zero_slice` (`b -= a[0..zero_lo] + 2^{zero_hi} * D mod 2^n`).
    pub fn sub_zero_slice(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize, zero_hi: usize) {
        self.cap_begin();
        self.add_zero_slice(a, b, z, zero_lo, zero_hi);
        let blk = self.cap_end();
        self.play(&blk, true);
    }
    /// Exact in-place signed-tail addition `b += (a[0..zero_lo] - s_bit * 2^{zero_lo}) mod 2^n` using
    /// `a[zero_lo..zero_hi] == |0>` (clean, needs at least 1 clean wire) and arbitrary dirty `a[zero_hi..n]`.
    /// Cancels the dirty tail `D` inside `fan(s_bit, ...)` using the just-uncomputed `a[zero_lo]` as clean `z2`!
    pub fn add_signed_slice(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize, zero_hi: usize, s_bit: u16) {
        let n = a.len();
        assert!(b.len() == n && zero_lo > 0 && zero_lo < zero_hi && zero_hi <= n);
        assert!(
            !a.contains(&s_bit) && !b.contains(&s_bit) && s_bit != z,
            "add_signed_slice: s_bit must be disjoint from a, b, z"
        );
        let prev = |i: usize| if i == 0 { z } else { a[i - 1] };
        for i in 0..zero_lo { self.maj(prev(i), b[i], a[i]); }
        let c_in = a[zero_lo - 1];
        self.cx(s_bit, c_in);
        self.fan(s_bit, &b[zero_lo..n]);
        for i in zero_lo..zero_hi.min(n - 1) { self.ccx(prev(i), b[i], a[i]); }
        for i in zero_hi..n - 1 { self.maj(prev(i), b[i], a[i]); }
        self.cx(prev(n - 1), b[n - 1]);
        if zero_hi < n { self.cx(a[n - 1], b[n - 1]); }
        for i in (zero_hi..n - 1).rev() { self.uma(prev(i), b[i], a[i]); }
        for i in (zero_lo..zero_hi.min(n - 1)).rev() {
            self.ccx(prev(i), b[i], a[i]);
            self.cx(prev(i), b[i]);
        }
        if zero_hi < n {
            // `a[zero_lo]` is clean `|0>` right here and disjoint from `&a[zero_hi..n]`, `&b[zero_hi..n]`!
            self.sub_cuccaro_z0(&a[zero_hi..n], &b[zero_hi..n], a[zero_lo]);
        }
        self.fan(s_bit, &b[zero_lo..n]);
        self.cx(s_bit, c_in);
        for i in (0..zero_lo).rev() { self.uma(prev(i), b[i], a[i]); }
    }
    /// Exact inverse of `add_signed_slice` (`b -= (a[0..zero_lo] - s_bit * 2^{zero_lo}) mod 2^n`).
    pub fn sub_signed_slice(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize, zero_hi: usize, s_bit: u16) {
        self.cap_begin();
        self.add_signed_slice(a, b, z, zero_lo, zero_hi, s_bit);
        let blk = self.cap_end();
        self.play(&blk, true);
    }
    /// Exact in-place signed-tail Cuccaro addition `b += a_signed mod 2^n` where `a[zero_lo..] == |0>`
    /// and all upper bits `>= zero_lo` represent sign-extension `s_bit` (`000...0` if `s_bit=0`, `111...1` if `s_bit=1`).
    /// Exact algebraic identity: `s=1 => b_hi + (-1) + c = !(!b_hi + !c)`, saving `-3` ops/bit vs fan+Cuccaro!
    pub fn add_signed_tail(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize, s_bit: u16) {
        let n = a.len();
        assert_eq!(b.len(), n);
        assert!(zero_lo > 0 && zero_lo < n);
        assert!(
            !a.contains(&s_bit) && !b.contains(&s_bit) && s_bit != z,
            "add_signed_tail: s_bit must be disjoint from a, b, z"
        );
        let prev = |i: usize| if i == 0 { z } else { a[i - 1] };
        for i in 0..zero_lo {
            self.maj(prev(i), b[i], a[i]);
        }
        let c_in = a[zero_lo - 1];
        self.cx(s_bit, c_in);
        self.fan(s_bit, &b[zero_lo..n]);
        for i in zero_lo..n - 1 {
            self.ccx(prev(i), b[i], a[i]);
        }
        self.cx(prev(n - 1), b[n - 1]);
        for i in (zero_lo..n - 1).rev() {
            self.ccx(prev(i), b[i], a[i]);
            self.cx(prev(i), b[i]);
        }
        self.fan(s_bit, &b[zero_lo..n]);
        self.cx(s_bit, c_in);
        for i in (0..zero_lo).rev() {
            self.uma(prev(i), b[i], a[i]);
        }
    }
    /// Exact inverse of `add_signed_tail` (`b -= a_signed mod 2^n`).
    pub fn sub_signed_tail(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize, s_bit: u16) {
        self.cap_begin();
        self.add_signed_tail(a, b, z, zero_lo, s_bit);
        let blk = self.cap_end();
        self.play(&blk, true);
    }
    /// Exact inverse of `add_zero_tail` (`b -= a mod 2^n` when `a[zero_lo..] == |0>`).
    pub fn sub_zero_tail(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize) {
        self.cap_begin();
        self.add_zero_tail(a, b, z, zero_lo);
        let blk = self.cap_end();
        self.play(&blk, true);
    }
    /// Exact in-place Cuccaro subtraction `b -= a + c0 mod 2^n` (exact inverse of `add_cuccaro` when `c0=0`).
    pub fn sub_cuccaro_z0(&mut self, a: &[u16], b: &[u16], z: u16) {
        self.cap_begin();
        self.add_cuccaro(a, b, z);
        let blk = self.cap_end();
        self.play(&blk, true);
    }
    /// Exact controlled `UMA` (`7` ops/bit controlled Cuccaro add/sub).
    #[allow(dead_code)]
    #[inline]
    fn uma_c(&mut self, ctl: u16, x: u16, y: u16, z: u16) {
        self.ccx(x, y, z);
        self.ccx(ctl, x, y);
        self.cx(z, y);
        self.cx(z, x);
    }
    /// Exact controlled in-place Cuccaro addition `if ctl { b += a } mod 2^n` (`c0 = z == |0>`).
    #[allow(dead_code)]
    pub fn cadd_cuccaro_z0(&mut self, ctl: u16, a: &[u16], b: &[u16], z: u16) {
        let n = a.len();
        assert_eq!(b.len(), n);
        if n == 0 { return; }
        if n == 1 {
            self.ccx(ctl, a[0], b[0]);
            return;
        }
        self.maj(z, b[0], a[0]);
        for i in 1..n - 1 {
            self.maj(a[i - 1], b[i], a[i]);
        }
        let prev = a[n - 2];
        self.cx(prev, a[n - 1]);
        self.ccx(ctl, a[n - 1], b[n - 1]);
        self.cx(prev, a[n - 1]);
        for i in (1..n - 1).rev() {
            self.uma_c(ctl, a[i - 1], b[i], a[i]);
        }
        self.uma_c(ctl, z, b[0], a[0]);
    }
    /// Exact controlled in-place Cuccaro subtraction `if ctl { b -= a } mod 2^n` (`c0 = z == |0>`).
    #[allow(dead_code)]
    pub fn csub_cuccaro_z0(&mut self, ctl: u16, a: &[u16], b: &[u16], z: u16) {
        self.cap_begin();
        self.cadd_cuccaro_z0(ctl, a, b, z);
        let blk = self.cap_end();
        self.play(&blk, true);
    }
    /// Exact `add_signed_slice` WITHOUT cancelling the dirty tail `D = a[zero_hi..n]`!
    pub fn add_signed_slice_shared_d(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize, zero_hi: usize, s_bit: u16) {
        let n = a.len();
        assert!(b.len() == n && zero_lo > 0 && zero_lo <= zero_hi && zero_hi <= n);
        assert!(!a.contains(&s_bit) && !b.contains(&s_bit) && s_bit != z);
        let prev = |i: usize| if i == 0 { z } else { a[i - 1] };
        for i in 0..zero_lo { self.maj(prev(i), b[i], a[i]); }
        let c_in = a[zero_lo - 1];
        self.cx(s_bit, c_in);
        self.fan(s_bit, &b[zero_lo..n]);
        for i in zero_lo..zero_hi.min(n - 1) { self.ccx(prev(i), b[i], a[i]); }
        for i in zero_hi..n - 1 { self.maj(prev(i), b[i], a[i]); }
        self.cx(prev(n - 1), b[n - 1]);
        if zero_hi < n { self.cx(a[n - 1], b[n - 1]); }
        for i in (zero_hi..n - 1).rev() { self.uma(prev(i), b[i], a[i]); }
        for i in (zero_lo..zero_hi.min(n - 1)).rev() {
            self.ccx(prev(i), b[i], a[i]);
            self.cx(prev(i), b[i]);
        }
        self.fan(s_bit, &b[zero_lo..n]);
        self.cx(s_bit, c_in);
        for i in (0..zero_lo).rev() { self.uma(prev(i), b[i], a[i]); }
    }
    /// Exact inverse of `add_signed_slice_shared_d`:
    /// `b -= (a[0..zero_lo] - s_bit * 2^zero_lo) + (-1)^s_bit * D * 2^zero_hi mod 2^n`.
    pub fn sub_signed_slice_shared_d(&mut self, a: &[u16], b: &[u16], z: u16, zero_lo: usize, zero_hi: usize, s_bit: u16) {
        self.cap_begin();
        self.add_signed_slice_shared_d(a, b, z, zero_lo, zero_hi, s_bit);
        let blk = self.cap_end();
        self.play(&blk, true);
    }
    /// Exact `scan_split_end` using clean `z2` (`6` ops/bit `add_cuccaro` instead of `7` ops/bit `scan_free_add`!):
    /// Adds `dst += low_signed + 2^(dst.len() - high.len()) * high mod 2^dst.len()`, ZERO dirty pad!
    pub fn scan_split_end_z(&mut self, dst: &[u16], low: &[u16], high: &[u16], m: usize, z: u16, z2: u16, signed: bool) {
        let n = high.len();
        assert!(m > 0 && m < n && low.len() + n == dst.len() + m);
        let mut plus = low.to_vec();
        plus.push(z);
        plus.extend_from_slice(&high[m..n - 1]);
        self.x(z);
        if signed { self.cx(low[low.len() - 1], z); }
        self.add_cuccaro(&plus, dst, z2);
        if signed { self.cx(low[low.len() - 1], z); }
        self.xs(&high[..m]);
        self.cap_begin();
        self.add_cuccaro(high, &dst[dst.len() - n..], z);
        let blk = self.cap_end();
        self.play(&blk, true);
        self.xs(&high[..m]);
        self.x(z);
    }
    /// Exact `scan_add_top` with optional `5OP` top-carry identity (saves 1 op when `use_5op = true` on `y += v`).
    pub fn scan_add_top(&mut self, a: &[u16], b: &[u16], c: u16, zero: bool, update_velocity: bool, use_5op: bool) {
        let n = a.len();
        assert!(b.len() == n && n >= 2 && (!zero || n >= 3));
        let p = n - 2;
        let prev = |i: usize| if i == 0 || (zero && i == 1) { c } else { a[i - 1] };
        let start = usize::from(zero);
        if zero { self.ccx(a[0], b[0], c); }
        for i in start..p { self.maj(prev(i), b[i], a[i]); }
        let (x, y, u, t) = (prev(p), b[p], a[p], b[p + 1]);
        self.cx(u, y);
        if use_5op {
            self.ccx(x, y, t);
            self.ccx(u, y, t);
        } else {
            self.cx(u, x);
            self.ccx(x, y, t);
            self.cx(u, x);
        }
        self.cx(x, y);
        self.cx(if update_velocity { x } else { a[p + 1] }, t);
        for i in (start..p).rev() { self.uma(prev(i), b[i], a[i]); }
        if zero {
            self.ccx(a[0], b[0], c);
            self.cx(a[0], b[0]);
        }
    }
}

// ============================================================================
// MODULE 1: `LEVER_SCANB_FOLD125` — Folded `nv = 125` `ScanB` `d_add_df1`
// ============================================================================

/// Exact `nv = 125` folded `b_q_offdiag_altpad_gen` (`s_sh = 51`, `s_w in {171, 173}`, `top_0 = 75` odd, `padded_cnt` even).
pub fn b_q_offdiag_altpad_nv125(
    vm: &mut LabVm,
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
    let top_0 = (nv + 1) - s_sh;
    assert_eq!(nv, 125, "b_q_offdiag_altpad_nv125 requires nv == 125");
    assert_eq!(s_sh, 51, "b_q_offdiag_altpad_nv125 requires s_sh == 51");
    assert_eq!(top_0, 75);
    assert!(s_w == 171 || s_w == 173, "s_w must be 171 (w_dg=44) or 173 (w_dg=46)");
    assert!(pad_s.len() >= s_w + 1);

    let brk = fold125_brk();
    vm.cap_begin();
    let mut padded_cnt = 0usize;
    let mut sh = 0usize;
    let mut head = s_sh;
    let mut rem: Vec<u16> = Vec::with_capacity(s_w);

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
        vm.x(ctl);
        if i == 0 { vm.fan(ctl, b); }

        vm.cap_begin();
        if folded && i >= 26 {
            let (x, y) = (s[sh - 2], s[sh - 1]);
            vm.cx(e, a[0]);
            vm.ccx(x, y, e);
            vm.x(ctl);
            vm.ccx(ctl, e, a[0]);
            vm.x(ctl);
        } else {
            vm.ccx(ctl, e, a[0]);
        }
        let head_gates = vm.cap_end();
        vm.play(&head_gates, false);

        for j in 1..n {
            vm.ccx(b[j - 1], a[j - 1], if j + 1 == n && top > s_w { b[j] } else { a[j] });
        }
        if top <= s_w {
            vm.ccx(b[n - 1], a[n - 1], z);
            let t = s[end];
            if top < s_w {
                let p = &pad_s[top..s_w];
                let h = &s[top..s_w];
                let m = p.len();
                let odd = (padded_cnt & 1) != 0;
                vm.x(ctl);
                vm.cx(ctl, t);
                vm.ccx(z, t, p[0]);
                vm.cx(ctl, t);
                vm.cx(t, p[0]);
                if odd { vm.x(p[0]); }
                for j in 1..m {
                    if odd { vm.cx(p[j - 1], h[j - 1]); }
                    vm.ccx(h[j - 1], p[j - 1], if j + 1 == m { h[j] } else { p[j] });
                }
                vm.cx(p[m - 1], h[m - 1]);
                for j in (1..m).rev() {
                    if j + 1 < m { vm.ccx(h[j - 1], p[j - 1], p[j]); }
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
            if j + 1 < n || top <= s_w { vm.ccx(b[j - 1], a[j - 1], a[j]); }
            vm.cx(a[j - 1], b[j - 1]);
        }
        vm.play(&head_gates, true);
        if folded && i >= 26 {
            vm.x(ctl);
            vm.ccx(ctl, s[sh - 2], s[sh - 1]);
            vm.cx(ctl, s[sh - 2]);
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
    if folded {
        let i_tail = (s_w - 2 + s_sh) / 2;
        vm.ccx(v_lanes[i_tail], s[s_w - 2], s[s_w - 1]);
        vm.cx(v_lanes[i_tail], s[s_w - 2]);
    }

    assert_eq!(rem.len(), s_w);
    assert_eq!(top_0 + padded_cnt, s_w);

    // Exact 3-row (+P - N - D) residual for nv == 125, s_sh == 51, top_0 == 75 (threshold = 74/75).
    let thresh = if brk == 2 { 76usize } else { 74usize };
    let mut n_vec = Vec::with_capacity(s_w);
    let mut p_vec = Vec::with_capacity(s_w - 1);
    let mut d_vec = v_lanes[s_sh..].to_vec(); // len 74
    let mut invert: Vec<u16> = Vec::new();
    for j in 0..s_w {
        if j < thresh {
            n_vec.push(if j % 2 == 0 { rem[j] } else { pad_s[j] });
            if j != 0 { p_vec.push(if j % 2 == 0 { rem[j - 2] } else { pad_s[j] }); }
        } else if j == thresh {
            p_vec.push(rem[j - 2]);
            n_vec.push(rem[j]);
            invert.push(rem[j]);
            d_vec.push(z);
        } else if j == thresh + 1 {
            p_vec.push(rem[j]);
            n_vec.push(z);
            invert.push(z);
            d_vec.push(pad_s[j]);
        } else if j % 2 == 0 {
            p_vec.push(rem[j]);
            n_vec.push(pad_s[j]);
            d_vec.push(pad_s[j]);
        } else {
            p_vec.push(pad_s[j - 1]);
            n_vec.push(rem[j]);
            invert.push(rem[j]);
            d_vec.push(pad_s[j]);
        }
    }
    // Truncate d_vec only if BREAK=2 shifted thresh by +2
    if d_vec.len() > s_w { d_vec.truncate(s_w); }
    while d_vec.len() < s_w { d_vec.push(pad_s[d_vec.len()]); }

    let row = |vm: &mut LabVm, a: &[u16], b: &[u16], sub: bool| {
        let h = a.len() - 1;
        assert_eq!(a.len(), b.len());
        vm.cap_begin();
        for i in 1..=h { vm.cx(a[i], b[i]); }
        vm.cx(a[h - 1], b[h]);
        for i in (2..h).rev() { vm.cx(a[i - 1], a[i]); }
        vm.ccx(a[0], b[0], a[1]);
        for i in 1..h { vm.ccx(a[i], b[i], if i + 1 == h { b[h] } else { a[i + 1] }); }
        for i in (1..h).rev() {
            vm.cx(a[i], b[i]);
            vm.ccx(a[i - 1], b[i - 1], a[i]);
        }
        for i in 2..h { vm.cx(a[i - 1], a[i]); }
        for i in 0..h { vm.cx(a[i], b[i]); }
        let g = vm.cap_end();
        vm.play(&g, sub);
    };

    if brk != 3 { vm.xs(&invert); }
    row(vm, &n_vec, s, true);
    if brk != 3 { vm.xs(&invert); }
    row(vm, &p_vec, &s[1..], false);
    row(vm, &d_vec, s, true);

    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

/// Exact `nv = 125` folded `b_mul_vs_sym128` (`r_start = 3` from 3 virtual zero top bits `v[125]=v[126]=v[127]=0`).
pub fn b_mul_vs_folded_nv125(
    vm: &mut LabVm,
    dst: &[u16],
    s: &[u16],
    s_sh: usize,
    v_lanes: &[u16],
    z: u16,
    bit_lo: usize,
    rev: bool,
    mode: usize,
    pad: &[u16],
) {
    let nv = v_lanes.len();
    let out_w = dst.len();
    assert_eq!(nv, 125);
    assert_eq!(s_sh, 51);
    assert_eq!(bit_lo, 178);
    assert!(out_w == 44 || out_w == 46);
    assert!(mode == 1 || mode == 2);
    assert!(pad.len() >= 72);

    let brk = fold125_brk();
    let n_rows = 128usize;
    let rsh_base = bit_lo - s_sh; // 127
    let mut src = s[rsh_base - (n_rows - 1)..rsh_base + out_w].to_vec();
    src.push(if mode == 2 { pad[71] } else { z });
    let n = out_w;
    let active = mode == 2;

    let step = |vm: &mut LabVm, j: usize, p: u16| {
        let (x, y, t) = (src[j], src[j + 1], v_lanes[26 + j / 2]);
        vm.x(y);
        if j != 0 {
            vm.cx(y, x); vm.cx(z, x); vm.x(x);
            vm.cx(y, t); vm.ccx(t, x, y); vm.cx(y, t);
            vm.cx(p, y); vm.ccx(z, y, p); vm.cx(p, y);
            vm.cx(y, t); vm.cx(y, z); vm.ccx(t, z, y);
            vm.swap(y, z); vm.swap(y, t); vm.x(t);
        } else {
            vm.ccx(t, y, z);
            vm.x(t);
        }
    };
    let checkpoint = |vm: &mut LabVm| {
        for first in [2usize, 1usize] {
            vm.cap_begin();
            for j in first..67 {
                let a = if j == 1 { v_lanes[26] } else { pad[j - 2] };
                let b = src[j];
                let q = pad[j - 1];
                vm.x(b);
                if j % 2 == 0 || j == 1 {
                    vm.ccx(a, b, q);
                } else {
                    let t = v_lanes[26 + j / 2];
                    vm.cx(t, b);
                    if first == 1 { vm.cx(t, a); vm.cx(t, q); }
                    vm.ccx(a, b, q);
                    if first == 1 { vm.cx(t, a); }
                    vm.cx(t, b);
                }
                vm.x(b);
            }
            let g = vm.cap_end();
            vm.play(&g, false);
            let (a, b, t) = (pad[65], src[67], v_lanes[59]);
            vm.x(b); vm.cx(t, b);
            if first == 1 { vm.cx(t, a); vm.cx(t, z); }
            vm.ccx(a, b, z);
            if first == 1 { vm.cx(t, a); }
            vm.cx(t, b); vm.x(b);
            vm.play(&g, true);
        }
    };
    let restart = |vm: &mut LabVm| {
        let (x, y, t) = (src[66], src[67], v_lanes[59]);
        vm.x(x); vm.x(y);
        vm.cx(t, x); vm.cx(t, y);
        vm.ccx(x, y, t); vm.x(t);
    };
    let advance = |vm: &mut LabVm, j: usize| {
        if j == 68 { restart(vm); }
        step(vm, j, if j == 0 { pad[70] } else { v_lanes[25 + j / 2] });
    };
    let restore = |vm: &mut LabVm, start: usize, end: usize| {
        vm.cap_begin();
        for i in (start..end).step_by(2) { advance(vm, i); }
        let g = vm.cap_end();
        vm.play(&g, true);
    };

    vm.cap_begin();
    let r_start = 3usize;
    for j in 0..n { vm.cx(src[r_start + j], dst[j]); }
    for j in (r_start + 1..src.len()).rev() { vm.cx(src[j - 1], src[j]); }
    if active && brk != 1 {
        advance(vm, 0);
    }

    for r in r_start..=n_rows {
        let a = &src[r..r + n];
        if r == r_start + 1 {
            vm.x(v_lanes[nv - 1]);
            vm.fan(v_lanes[nv - 1], dst);
        } else if r >= r_start + 2 {
            let (old, cur) = (v_lanes[n_rows + 1 - r], v_lanes[n_rows - r]);
            vm.x(old);
            vm.cx(old, cur);
            vm.fan(cur, dst);
            vm.cx(old, cur);
            vm.x(cur);
        }
        vm.cap_begin();
        if r > r_start {
            let neg = v_lanes[n_rows - r];
            let u = src[r - 1];
            vm.x(u);
            if active && r % 2 == 0 {
                let x = src[r - 2];
                vm.x(x);
                vm.cx(u, a[0]); vm.x(a[0]);
                vm.ccx(z, x, u);
                vm.x(x);
                vm.x(neg); vm.ccx(neg, u, a[0]); vm.x(neg);
            } else {
                if active && r > 2 {
                    vm.cx(z, u);
                    vm.cx(z, a[0]);
                }
                vm.ccx(neg, u, a[0]);
                vm.x(a[0]);
            }
        }
        let head_gates = vm.cap_end();
        vm.play(&head_gates, false);
        for j in 1..n - 1 { vm.ccx(dst[j - 1], a[j - 1], a[j]); }
        if n > 1 { vm.ccx(dst[n - 2], a[n - 2], dst[n - 1]); }
        vm.cx(a[n - 1], dst[n - 1]);
        for j in (1..n).rev() {
            if j + 1 < n { vm.ccx(dst[j - 1], a[j - 1], a[j]); }
            vm.cx(a[j - 1], dst[j - 1]);
        }
        vm.play(&head_gates, true);
        if active && r > r_start && r % 2 == 0 {
            if r == 68 { restore(vm, 0, 66); checkpoint(vm); }
            else if r != 128 { advance(vm, r - 2); }
            else { restore(vm, 68, 126); checkpoint(vm); }
        }
        if r < n_rows {
            for j in 0..n { vm.cx(src[r + j + 1], dst[j]); }
            vm.cx(src[r], src[r + 1]);
        }
    }
    vm.fan(v_lanes[0], dst);
    vm.x(v_lanes[0]);
    let a = &src[n_rows..];
    for j in 1..n {
        vm.cx(a[j - 1], dst[j - 1]);
        vm.ccx(dst[j - 1], a[j - 1], if j + 1 == n { dst[j] } else { a[j] });
    }
    vm.cx(a[n - 1], dst[n - 1]);
    for j in (1..n - 1).rev() { vm.ccx(dst[j - 1], a[j - 1], a[j]); }
    for j in 1..n { vm.cx(a[j - 1], a[j]); }
    for j in 0..n { vm.cx(a[j], dst[j]); }
    let signed = vm.cap_end();
    vm.play(&signed, rev);
}

/// Complete folded `nv = 125` `d_add_df1` core (`d_reg += (-1)^sig * floor(v^3 / 2^178) mod 2^out_w`, `s_dg += v^2 >> 51`).
pub fn emit_scanb_fold125_df1_core(
    vm: &mut LabVm,
    d_reg: &[u16],
    s_dg: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    pad_s: &[u16],
    pad_d: &[u16],
    z: u16,
    rev: bool,
) {
    vm.cap_begin();
    vm.fan(sig_lane, d_reg);
    b_mul_vs_folded_nv125(vm, d_reg, s_dg, 51, v_lanes, z, 178, true, 1, pad_d);
    b_q_offdiag_altpad_nv125(vm, s_dg, 51, v_lanes, pad_s, z, false, true);
    b_mul_vs_folded_nv125(vm, d_reg, s_dg, 51, v_lanes, z, 178, false, 2, pad_d);
    vm.fan(sig_lane, d_reg);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

// ============================================================================
// MODULE 2: `LEVER_SCAN_ASYM_BY_BV` — Asymmetric `(By < Bv)` Zero-Drift Kernel
// ============================================================================

/// Exact single-ancilla `V`-only `quad_seed`: computes `p = a0 & v0` and `a0 ^= p` (`= a0 & !v0`).
/// Uses ONLY `1` clean ancilla `p` (4 ops per block = `0.06` ops/step at `m_in = 64`), freeing `c_anc.len() - 1` clean wires for `MCX`.
pub fn v_only_quad_seed(vm: &mut LabVm, v0: u16, a0: u16, p: u16, rev: bool) {
    if rev {
        if asym_brk() == 3 { return; }
        vm.cx(p, a0);
        vm.ccx(a0, v0, p);
    } else {
        vm.ccx(a0, v0, p);
        vm.cx(p, a0);
    }
}

/// Exact `11`-op reversible circuit for the 2-bit zero-drift reload quotient `Q2'(v0, v1, a0, a1) -> (q0, q1)`
/// satisfying `(m_in / 4) * sum_{j=0}^3 ((v + j*a) mod 4) == m_in * Q2' - (m_in / 2) * a0` for all `16` `(v, a)` pairs.
pub fn emit_q2_zero_drift(vm: &mut LabVm, v0: u16, v1: u16, a0: u16, a1: u16, q0: u16, q1: u16, rev: bool) {
    if asym_brk() == 1 { return; }
    vm.cap_begin();
    vm.x(a0);
    // q0 = (!a0) & (v0 ^ a1)
    vm.cx(a1, v0);
    vm.ccx(a0, v0, q0);
    vm.cx(a1, v0);
    // q1 = a0 ^ ((!a0) & (a1 ? v0 : v1))
    vm.cx(v1, v0);
    vm.ccx(a1, v0, v1);
    vm.ccx(a0, v1, q1);
    vm.ccx(a1, v0, v1);
    vm.cx(v1, v0);
    vm.x(a0);
    vm.cx(a0, q1);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

/// Exact asymmetric inner step (`Y += V` on top `B_y = B_v - dv` bits with `zero = true`, `V += A` on `B_v - 1` bits).
/// `v_hi` and `a_hi` have length `B_v` (`v_hi[0]` handled by `v_only_quad_seed`), `y_hi` has length `B_y = B_v - dv` (`dv >= 1`).
pub fn scan_step_asym(
    vm: &mut LabVm,
    y_hi: &[u16],
    v_hi: &[u16],
    a_hi: &[u16],
    z: u16,
    p: u16,
    j: usize,
    steps: usize,
) {
    assert!(steps % 32 == 0 && j < steps);
    let bv = v_hi.len();
    let by = y_hi.len();
    assert!(a_hi.len() == bv && bv > by && by >= 3);
    let dv = bv - by;
    assert!(dv >= 1 && dv <= 4);

    if j == 0 {
        v_only_quad_seed(vm, v_hi[0], a_hi[0], p, false);
    }
    let cv = if j & 1 == 0 { p } else { a_hi[0] };
    // Run rotating V += A on `v = &v_hi[1..]`, `a = &a_hi[1..]` (`n = bv - 1` bits)
    // and `Y += V` on `vel[dv - 1..]` (`by` bits) with `cy = z` (`zero = true`!)!
    let v = &v_hi[1..];
    let a = &a_hi[1..];
    let n = v.len();
    assert!(n >= 35);

    if j == 0 { vm.cx(v[n - 2], v[n - 1]); }

    let mut vel = v.to_vec();
    let mut acc = a.to_vec();
    let mut segs: Vec<(usize, usize)> = Vec::new();
    let mut m = 0usize;
    let tail = match (n, steps) {
        (42, 64) => 9,
        (40, 64) => 7,
        (39, 32) => 6,
        (40, 32) => 7,
        (38, 32) => 5,
        _ => 0,
    };
    for len in [32usize, 16, 9, 8, 7, 6, 5, 4, 2] {
        if len == tail {
            // explicit tail segment
        } else if len % 2 == 1 || len == 6 {
            continue;
        } else if steps % (2 * len) != 0 {
            continue;
        }
        while m + len <= n - 1 {
            segs.push((m, m + len));
            for i in 0..len {
                let k = (i + len - (j / 2) % len) % len;
                vel[m + i] = if j % 2 == 0 { v[m + k] } else { a[m + k] };
                acc[m + i] = if j % 2 == 0 { a[m + k] } else { v[m + (k + len - 1) % len] };
            }
            m += len;
        }
    }
    if j == 0 {
        for i in 0..m { vm.cx(v[i], a[i]); }
    }

    // 1. Asymmetric `Y += V` on top `B_y` bits (`&vel[dv - 1..]`, `zero = true`, `5OP` enabled!)
    let u5 = DEV_SCAN_ASYM_5OP.load(Ordering::Relaxed) != 0;
    vm.scan_add_top(&vel[dv - 1..], y_hi, z, true, false, u5);
    if j % 2 != 0 && asym_brk() != 4 {
        vm.cx(a[n - 1], y_hi[by - 1]);
    }

    // 2. Rotating `V += A` on all `n = B_v - 1` bits (`5` ops/bit!)
    let prev = |i: usize| if i == 0 { cv } else { vel[i - 1] };
    for i in 0..m {
        vm.cx(vel[i], prev(i));
        if i == n - 2 { vm.ccx(prev(i), acc[i], vel[n - 1]); }
        else { vm.ccx(prev(i), acc[i], vel[i]); }
    }
    if m < n - 1 {
        vm.scan_add_top(&acc[m..], &vel[m..], vel[m - 1], false, true, DEV_SCAN_ASYM_5OP.load(Ordering::Relaxed) != 0);
    }
    for &(lo, end) in segs.iter().rev() {
        let cur = vel[end - 1];
        for i in (lo + 1..end).rev() {
            if i != n - 2 { vm.ccx(prev(i), acc[i], cur); }
            vm.cx(prev(i), cur);
            vm.cx(cur, acc[i]);
        }
        let x = prev(lo);
        vm.ccx(x, acc[lo], cur);
        vm.cx(cur, x);
        vm.cx(x, cur);
        vm.cx(x, acc[lo]);
    }
    if m == n - 1 { vm.cx(acc[n - 2], vel[n - 1]); }

    if j + 1 == steps {
        if tail != 0 {
            for word in [v, a] {
                let lo = m - tail;
                let mut loc: Vec<usize> = (0..tail).map(|i| (i + tail - (steps / 2) % tail) % tail).collect();
                for i in 0..tail {
                    if loc[i] == i { continue; }
                    let pos = loc.iter().position(|&q| q == i).unwrap();
                    let (x, y) = (word[lo + loc[i]], word[lo + i]);
                    vm.swap(x, y);
                    loc.swap(i, pos);
                }
            }
        }
        for i in 0..m { vm.cx(v[i], a[i]); }
        vm.cx(v[n - 2], v[n - 1]);
        v_only_quad_seed(vm, v_hi[0], a_hi[0], p, true);
    }
}

/// Exact zero-drift block reload for asymmetric `dv = 2` (`B_y = B_v - 2`) under the EXACT production
/// `Q = 618` clean-wire budget (`clean_pad.len() == 22` in `F18`, `18` in `E5`, `19` in `ScanI`/`ScanBp`; dirty `dirty_pad` restored bit-exact!).
/// Restores `y_reg += m_in * v_lo + m_in*(m_in-1)/2 * a_err + (m_in/4)*S_4(v_sub, a_sub)*2^sh_v`
/// and `v_reg += m_in * a_err + a_frac` modulo `2^w` (zero drift across arbitrary block counts!).
pub fn reload_block_asym_dv2(
    vm: &mut LabVm,
    y_reg: &[u16],
    v_reg: &[u16],
    a_reg: &[u16],
    bv: usize,
    m_log2: usize,
    clean_pad: &[u16],
    dirty_pad: &[u16],
    z: u16,
    signed_a_lo: bool,
) {
    reload_block_asym_dv2_frac(vm, y_reg, v_reg, a_reg, &[], bv, m_log2, clean_pad, dirty_pad, z, signed_a_lo);
}

/// Fractional-`a` extension of `reload_block_asym_dv2` for `ScanI_620` & `ScanBp_620` (`w = 72`, `a_frac.len() == m_log2`):
/// when `!a_frac.is_empty()`, Step 5 updates `v_reg[0..] += (a_frac ++ a_err)` instead of `v_reg[m_log2..] += a_err`,
/// matching `scan_joint_end_frac`'s exact end-of-sweep `y_reg` and `v_reg` invariants bit-for-bit!
#[allow(clippy::too_many_arguments)]
pub fn reload_block_asym_dv2_frac(
    vm: &mut LabVm,
    y_reg: &[u16],
    v_reg: &[u16],
    a_reg: &[u16],
    a_frac: &[u16],
    bv: usize,
    m_log2: usize,
    clean_pad: &[u16],
    dirty_pad: &[u16],
    z: u16,
    signed_a_lo: bool,
) {
    let w = y_reg.len();
    assert_eq!(v_reg.len(), w);
    assert_eq!(a_reg.len(), w);
    assert!(a_frac.is_empty() || a_frac.len() == m_log2, "a_frac must be empty or len == m_log2");
    let sh_v = w - bv;
    let v_lo = &v_reg[..sh_v];
    let a_lo = &a_reg[..sh_v];
    let v_hi = &v_reg[sh_v..];
    let a_hi = &a_reg[sh_v..];
    let c_len = clean_pad.len();
    assert!(c_len >= 6, "reload_block_asym_dv2_frac needs >= 6 clean ancillas");
    let q0 = clean_pad[0];
    let q1 = clean_pad[1];

    // 1. Compute 2-bit exact Q2'(v_hi[0], v_hi[1], a_hi[0], a_hi[1]) into (q0, q1)
    emit_q2_zero_drift(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], q0, q1, false);

    // 2. Add `m_in * (v_lo + 2^sh_v * Q2')` into `y_reg[m_log2..]` using `clean_pad[2..]` + `dirty_pad`
    let y_add_w = w - m_log2;
    let tail_p = y_add_w - (sh_v + 2);
    let cz_p = (c_len - 2).min(tail_p);
    let d_p = tail_p - cz_p;
    assert!(dirty_pad.len() >= d_p);
    let mut plus = Vec::with_capacity(y_add_w);
    plus.extend_from_slice(v_lo);
    plus.push(q0);
    plus.push(q1);
    plus.extend_from_slice(&clean_pad[2..2 + cz_p]);
    plus.extend_from_slice(&dirty_pad[..d_p]);
    vm.add_zero_slice(&plus, &y_reg[m_log2..], z, sh_v + 2, sh_v + 2 + cz_p);
    if signed_a_lo && d_p > 0 {
        // In signed mode, cancel dirty `D` immediately using clean `clean_pad[2]` so `minus` can cancel inside `fan(hi_b)`.
        vm.sub_cuccaro_z0(&dirty_pad[..d_p], &y_reg[m_log2 + sh_v + 2 + cz_p..], clean_pad[2]);
    }

    // 3. Uncompute `(q0, q1)` immediately -> ALL `c_len` clean wires are now free `|0>`!
    emit_q2_zero_drift(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], q0, q1, true);

    // 4. Subtract `(m_in / 2) * (a_err + 2^sh_v * a_hi[0])` from `y_reg[m_log2 - 1..]`
    //    In unsigned mode, `D` sits at offset `sh_v + 3 + cz_p` in `minus`, canceling `+2^{m + sh_v + 2 + cz_p} * D` from Step 2 identically!
    let y_sub_w = w - (m_log2 - 1);
    let tail_m = y_sub_w - (sh_v + 1);
    let mut minus = Vec::with_capacity(y_sub_w);
    minus.extend_from_slice(a_lo);
    if !signed_a_lo {
        let cz_m = (cz_p + 2).min(tail_m);
        let d_m = tail_m - cz_m;
        debug_assert_eq!(d_m, d_p);
        if asym_brk() != 2 { minus.push(a_hi[0]); } else { minus.push(clean_pad[c_len - 1]); }
        minus.extend_from_slice(&clean_pad[..cz_m]);
        minus.extend_from_slice(&dirty_pad[..d_m]);
        vm.sub_zero_slice(&minus, &y_reg[m_log2 - 1..], z, sh_v + 1, sh_v + 1 + cz_m);
    } else {
        let s_bit = a_lo[sh_v - 1];
        let mid_b = clean_pad[0];
        let hi_b = clean_pad[1];
        let cz_m = (c_len - 2).min(tail_m);
        let d_m = tail_m - cz_m;
        assert!(dirty_pad.len() >= d_m);
        vm.cap_begin();
        if asym_brk() != 2 {
            vm.cx(a_hi[0], mid_b);
            vm.cx(s_bit, mid_b);
            vm.x(a_hi[0]);
            vm.ccx(a_hi[0], s_bit, hi_b);
            vm.x(a_hi[0]);
        }
        let prep_ext = vm.cap_end();
        vm.play(&prep_ext, false);
        minus.push(mid_b);
        minus.extend_from_slice(&clean_pad[2..2 + cz_m]);
        minus.extend_from_slice(&dirty_pad[..d_m]);
        vm.sub_signed_slice(&minus, &y_reg[m_log2 - 1..], z, sh_v + 1, sh_v + 1 + cz_m, hi_b);
        vm.play(&prep_ext, true);
    }

    // 5. Update `v_reg += m_in * a_err (+ a_frac)` using `clean_pad` + `dirty_pad` (exact `Q = 618` wire budget!)
    let v_dst = if a_frac.is_empty() { &v_reg[m_log2..] } else { v_reg };
    let v_add_w = v_dst.len();
    let src_lo_w = a_frac.len() + sh_v;
    let tail_v = v_add_w - src_lo_w;
    let mut v_src = Vec::with_capacity(v_add_w);
    v_src.extend_from_slice(a_frac);
    v_src.extend_from_slice(a_lo);
    if signed_a_lo {
        let s_copy = clean_pad[0];
        let cz_v = (c_len - 1).min(tail_v);
        let d_v = tail_v - cz_v;
        assert!(dirty_pad.len() >= d_v);
        v_src.extend_from_slice(&clean_pad[1..1 + cz_v]);
        v_src.extend_from_slice(&dirty_pad[..d_v]);
        vm.cx(a_lo[sh_v - 1], s_copy);
        vm.add_signed_slice(&v_src, v_dst, z, src_lo_w, src_lo_w + cz_v, s_copy);
        vm.cx(a_lo[sh_v - 1], s_copy);
    } else {
        let cz_v = c_len.min(tail_v);
        let d_v = tail_v - cz_v;
        assert!(dirty_pad.len() >= d_v);
        v_src.extend_from_slice(&clean_pad[..cz_v]);
        v_src.extend_from_slice(&dirty_pad[..d_v]);
        vm.add_zero_slice(&v_src, v_dst, z, src_lo_w, src_lo_w + cz_v);
        if d_v > 0 {
            vm.sub_cuccaro_z0(&dirty_pad[..d_v], &v_dst[src_lo_w + cz_v..], clean_pad[0]);
        }
    }
}

/// Complete reversible pre-sweep setup (`rev = false`) and post-sweep unsetup (`rev = true`) for `LEVER_SCAN_ASYM_BY_BV` (`dv = 2`):
/// 1. If `signed_a_lo`: rounds `a_reg[sh_v..w] += a_reg[sh_v - 1]` so `a_hi` holds `A_hi_r` and `a_err = a_lo - s * 2^sh_v`.
/// 2. Pre-shifts `v_reg += (m_in / 2) * a_err` (at bit `m_log2 - 1`) and `y_reg -= (m_in^2 / 16) * a_err` (at bit `2*m_log2 - 4`).
/// 3. If `apply_y_ctr`: shifts `y_reg += 3 * (m_in / 4) * 2^sh_v` (`Yctr` centering for `dv = 2` truncation, `0` inner-loop gates!).
/// Playing `rev = true` after the sweep leaves `(y_reg, v_reg, a_reg)` 100% bit-exact for stock 4-step mod-`2^80` unwind!
#[allow(clippy::too_many_arguments)]
pub fn emit_asym_pre_shift(
    vm: &mut LabVm,
    y_reg: &[u16],
    v_reg: &[u16],
    a_reg: &[u16],
    bv: usize,
    m_log2: usize,
    clean_pad: &[u16],
    dirty_pad: &[u16],
    z: u16,
    signed_a_lo: bool,
    apply_y_ctr: bool,
    rev: bool,
) {
    let w = y_reg.len();
    assert_eq!(v_reg.len(), w);
    assert_eq!(a_reg.len(), w);
    let sh_v = w - bv;
    let sh_hm = m_log2 - 1;
    let sh_yoff = 2 * m_log2 - 4;
    let c_len = clean_pad.len();
    assert!(c_len >= 6);
    let a_lo = &a_reg[..sh_v];

    vm.cap_begin();
    // 1. Optional +0.5 ULP rounding of `a_hi` (`a_reg[sh_v..w] += a_reg[sh_v - 1]`)
    if signed_a_lo {
        let s_bit = a_reg[sh_v - 1];
        let a_hi = &a_reg[sh_v..w];
        let tail_a = bv - 1;
        let cz_a = c_len.min(tail_a);
        let d_a = tail_a - cz_a;
        assert!(dirty_pad.len() >= d_a);
        let mut a_src = Vec::with_capacity(bv);
        a_src.push(s_bit);
        a_src.extend_from_slice(&clean_pad[..cz_a]);
        a_src.extend_from_slice(&dirty_pad[..d_a]);
        vm.add_zero_slice(&a_src, a_hi, z, 1, 1 + cz_a);
        if d_a > 0 {
            vm.sub_cuccaro_z0(&dirty_pad[..d_a], &a_hi[1 + cz_a..], clean_pad[0]);
        }
    }

    // 2. Pre-shift `v_reg += 2^sh_hm * a_err` and `y_reg -= 2^sh_yoff * a_err`
    let v_w = w - sh_hm;
    let y_w = w - sh_yoff;
    if signed_a_lo {
        let s_copy = clean_pad[0];
        vm.cx(a_lo[sh_v - 1], s_copy);
        // v_reg[sh_hm..] += a_err
        {
            let tail_v = v_w - sh_v;
            let cz_v = (c_len - 1).min(tail_v);
            let d_v = tail_v - cz_v;
            assert!(dirty_pad.len() >= d_v);
            let mut src = Vec::with_capacity(v_w);
            src.extend_from_slice(a_lo);
            src.extend_from_slice(&clean_pad[1..1 + cz_v]);
            src.extend_from_slice(&dirty_pad[..d_v]);
            vm.add_signed_slice(&src, &v_reg[sh_hm..], z, sh_v, sh_v + cz_v, s_copy);
        }
        // y_reg[sh_yoff..] -= a_err
        {
            let tail_y = y_w - sh_v;
            let cz_y = (c_len - 1).min(tail_y);
            let d_y = tail_y - cz_y;
            assert!(dirty_pad.len() >= d_y);
            let mut src = Vec::with_capacity(y_w);
            src.extend_from_slice(a_lo);
            src.extend_from_slice(&clean_pad[1..1 + cz_y]);
            src.extend_from_slice(&dirty_pad[..d_y]);
            vm.sub_signed_slice(&src, &y_reg[sh_yoff..], z, sh_v, sh_v + cz_y, s_copy);
        }
        vm.cx(a_lo[sh_v - 1], s_copy);
    } else {
        // Unsigned `v_reg[sh_hm..] += a_lo`, `y_reg[sh_yoff..] -= a_lo`
        {
            let tail_v = v_w - sh_v;
            let cz_v = c_len.min(tail_v);
            let d_v = tail_v - cz_v;
            assert!(dirty_pad.len() >= d_v);
            let mut src = Vec::with_capacity(v_w);
            src.extend_from_slice(a_lo);
            src.extend_from_slice(&clean_pad[..cz_v]);
            src.extend_from_slice(&dirty_pad[..d_v]);
            vm.add_zero_slice(&src, &v_reg[sh_hm..], z, sh_v, sh_v + cz_v);
            if d_v > 0 {
                vm.sub_cuccaro_z0(&dirty_pad[..d_v], &v_reg[sh_hm + sh_v + cz_v..], clean_pad[0]);
            }
        }
        {
            let tail_y = y_w - sh_v;
            let cz_y = c_len.min(tail_y);
            let d_y = tail_y - cz_y;
            assert!(dirty_pad.len() >= d_y);
            let mut src = Vec::with_capacity(y_w);
            src.extend_from_slice(a_lo);
            src.extend_from_slice(&clean_pad[..cz_y]);
            src.extend_from_slice(&dirty_pad[..d_y]);
            vm.sub_zero_slice(&src, &y_reg[sh_yoff..], z, sh_v, sh_v + cz_y);
            if d_y > 0 {
                vm.add_cuccaro(&dirty_pad[..d_y], &y_reg[sh_yoff + sh_v + cz_y..], clean_pad[0]);
            }
        }
    }

    // 3. Optional `Yctr` centering for `dv = 2` truncation:
    //    - `signed_a_lo = false`: `+3 << (sh_v + m_log2 - 2)` (`+12 * 2^sh_y` at m=64)
    //    - `signed_a_lo = true`:  `+5 << (sh_v + m_log2 - 2)` (`+20 * 2^sh_y` at m=64; fixes Wave 8A `[-1.114,+0.702]` -> `[-0.996,+0.827]`!)
    if apply_y_ctr {
        let yctr_sh = sh_v + m_log2 - 2;
        let yc_w = w - yctr_sh;
        if !signed_a_lo {
            let tail_c = yc_w - 2;
            let cz_c = (c_len - 2).min(tail_c);
            let d_c = tail_c - cz_c;
            assert!(dirty_pad.len() >= d_c);
            let c0 = clean_pad[0];
            let c1 = clean_pad[1];
            vm.x(c0);
            vm.x(c1);
            let mut src = Vec::with_capacity(yc_w);
            src.push(c0);
            src.push(c1);
            src.extend_from_slice(&clean_pad[2..2 + cz_c]);
            src.extend_from_slice(&dirty_pad[..d_c]);
            vm.add_zero_slice(&src, &y_reg[yctr_sh..], z, 2, 2 + cz_c);
            if d_c > 0 {
                vm.sub_cuccaro_z0(&dirty_pad[..d_c], &y_reg[yctr_sh + 2 + cz_c..], clean_pad[2]);
            }
            vm.x(c0);
            vm.x(c1);
        } else {
            let tail_c = yc_w - 3;
            let cz_c = (c_len - 3).min(tail_c);
            let d_c = tail_c - cz_c;
            assert!(c_len >= 6 && dirty_pad.len() >= d_c);
            let c0 = clean_pad[0];
            let c1 = clean_pad[1]; // stays |0> (bit 1 of 5 = 0b101)
            let c2 = clean_pad[2];
            vm.x(c0);
            vm.x(c2);
            let mut src = Vec::with_capacity(yc_w);
            src.push(c0);
            src.push(c1);
            src.push(c2);
            src.extend_from_slice(&clean_pad[3..3 + cz_c]);
            src.extend_from_slice(&dirty_pad[..d_c]);
            vm.add_zero_slice(&src, &y_reg[yctr_sh..], z, 3, 3 + cz_c);
            if d_c > 0 {
                vm.sub_cuccaro_z0(&dirty_pad[..d_c], &y_reg[yctr_sh + 3 + cz_c..], clean_pad[3]);
            }
            vm.x(c0);
            vm.x(c2);
        }
    }

    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

// ============================================================================
// MODULE 3 (WAVE 3): `LEVER_ASYM_QUAD_V2` + `LEVER_ASYM_DV3_SGN` + `Shared-D` + `Phase=5`
// ============================================================================

/// Default-on Wave 3/8A switch (`0` = Wave 1/2 `v1`, `1` = `quad_v2` [0-LAM bit-identical],
/// `2` = Wave 8A auto-margin [DEFAULT! `y_margin>=7 => V2=6 (By=bv-3, Bv=bv-1, dv=2, SGN, Yctr=+20, P5=0, fast_sgn)`,
///       `y_margin<=6 => dv=3 SGN + P5=0 + fast_sgn`],
/// `3` = force `dv=3 SGN + P5=0`, `4` = legacy `Mode 2 P5=1`, `5` = legacy `dv=3 UNSGN`, `6` = force `V2=6`).
pub static DEV_SCAN_ASYM_V2: AtomicU8 = AtomicU8::new(2);
pub static DEV_SCAN_ASYM_V2_BREAK: AtomicU8 = AtomicU8::new(0);

/// Resolve Wave 3/8A ASYM V2 parameters `(use_v2, bv, by, signed, omit_last_v)` from base `(bv, by, sgn)`
/// and `y_margin = y_cl.saturating_sub(top_w)`:
/// - `DEV_SCAN_ASYM_V2 == 2` (DEFAULT, `0`-LAM certified on `28,672+` paired shots):
///   - `y_margin >= 7` (`F18_620`, `E5_620`, `ScanI_620`, `E1_620`, `Fp17_620`, `E5_618`, `ScanI_618`):
///     `V2=6` (`bv-1, bv-3, dv=2, SGN, Yctr=+20, P5=0, fast_sgn`) — `-3.79M FINAL, -4.45M CCX, +0.00 LAM` on `Q=620`!
///   - `y_margin <= 6` (`F18_618 y38`, `ScanBp_620`, `ScanBp/E1/Fp17_618`):
///     `dv=3 SGN + P5=0 + fast_sgn` (`0`-LAM, removes `P5=1` `+34..+81` ops/blk tax!)
/// - Explicit overrides: `1` (`quad_v2 dv=2`), `3` (`dv=3 SGN P5=0`), `4` (`dv=2 SGN P5=1`),
///   `5` (pre-Patch-20 `dv=3 UNSGN`), `6` (force `V2=6` on all margins, e.g. `-5.62M` on `F18_618` at `val=2/4096`).
#[inline]
pub fn resolve_asym_v2_margin(
    base_bv: usize,
    base_by: usize,
    base_sgn: bool,
    y_margin: usize,
) -> (bool, usize, usize, bool, bool) {
    let v2 = DEV_SCAN_ASYM_V2.load(Ordering::Relaxed);
    if v2 == 0 || base_bv < base_by + 2 || base_bv - base_by != 2 {
        return (false, base_bv, base_by, base_sgn, false);
    }
    match v2 {
        1 => (true, base_bv, base_by, base_sgn, false),
        2 => {
            if y_margin >= 7 {
                (true, base_bv - 1, base_bv - 3, true, false)
            } else {
                (true, base_bv, base_bv - 3, true, false)
            }
        }
        3 => (true, base_bv, base_bv - 3, true, false),
        4 => (true, base_bv - 1, base_bv - 3, true, true),
        5 => (true, base_bv, base_bv - 3, false, false),
        6 => (true, base_bv - 1, base_bv - 3, true, false),
        _ => (false, base_bv, base_by, base_sgn, false),
    }
}

/// Convenience wrapper for callers with `y_margin >= 7` (backwards compatible).
#[inline]
pub fn resolve_asym_v2(base_bv: usize, base_by: usize, base_sgn: bool) -> (bool, usize, usize, bool, bool) {
    resolve_asym_v2_margin(base_bv, base_by, base_sgn, 8)
}

#[inline]
fn asym_v2_brk() -> u8 {
    DEV_SCAN_ASYM_V2_BREAK.load(Ordering::Relaxed)
}

/// Exact `13`-gate (`4` CCX) `2`-bit `V`-only carry cache (`v_hi[0..2], a_hi[0..2]`, clean `d0, d2`):
/// Transforms `(a0, a1, d0=0, d2=0)` into carry sequence `d = [d0, a1, d2, a0]` matching
/// `((v + j*a) % 4 + a) >= 4` for all `16` `(v, a)` pairs, leaving `(v0, v1)` untouched!
pub fn v_only_quad_seed2(vm: &mut LabVm, v0: u16, v1: u16, a0: u16, a1: u16, d0: u16, d2: u16, rev: bool) {
    if rev && asym_v2_brk() == 1 { return; }
    vm.cap_begin();
    vm.ccx(a0, v0, d2);
    vm.cx(a1, d2);
    vm.cx(a1, v1);
    vm.ccx(d2, v1, d0);
    vm.cx(a1, d0);
    vm.cx(a1, v1);
    vm.cx(a1, d2);
    vm.ccx(a0, a1, d2);
    vm.ccx(a0, v1, a1);
    vm.cx(d2, a0);
    vm.cx(d0, a1);
    vm.cx(a1, a0);
    vm.cx(d0, d2);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

/// Exact `24`-gate (`9` CCX) zero-drift `dv = 3` reload quotient `Q3'(v0..2, a0..2) -> (q0, q1, q2)`:
/// Satisfies `(m_in / 8) * sum_{j=0}^7 ((v + j*a) mod 8) == m_in * Q3' - (m_in / 2) * a0` for all `64` `(v, a)` pairs!
#[allow(clippy::too_many_arguments)]
pub fn emit_q3_zero_drift(
    vm: &mut LabVm,
    v0: u16, v1: u16, v2: u16,
    a0: u16, a1: u16, a2: u16,
    q0: u16, q1: u16, q2: u16,
    rev: bool,
) {
    if asym_v2_brk() == 2 { return; }
    vm.cap_begin();
    vm.x(a0);
    vm.cx(a1, v0);
    vm.ccx(a0, v0, q0);
    vm.cx(a1, v0);
    vm.cx(a2, v1);
    vm.x(v0);
    vm.cx(v1, v0);
    vm.ccx(a1, v0, v1);
    vm.ccx(a0, v1, q1);
    vm.ccx(a1, v0, v1);
    vm.cx(v1, v0);
    vm.x(v0);
    vm.cx(a2, v1);
    vm.cx(v2, v1);
    vm.ccx(a2, v1, v2);
    vm.cx(v2, v0);
    vm.ccx(a1, v0, v2);
    vm.ccx(a0, v2, q2);
    vm.ccx(a1, v0, v2);
    vm.cx(v2, v0);
    vm.ccx(a2, v1, v2);
    vm.cx(v2, v1);
    vm.x(a0);
    vm.cx(a0, q2);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

fn scan_tail_decode_lab(vm: &mut LabVm, v: &[u16], a: &[u16], vel: &[u16], acc: &[u16], m: usize) {
    let n = v.len();
    let mut loc = Vec::with_capacity(2 * m);
    for i in 0..m {
        vm.cx(acc[i], vel[i]);
        vm.cx(vel[i], acc[i]);
        loc.push(acc[i]);
    }
    loc.extend_from_slice(&vel[..m]);
    let mut want = Vec::with_capacity(2 * m);
    want.extend_from_slice(&v[..m]);
    want.extend_from_slice(&a[..m]);
    for i in 0..loc.len() {
        if loc[i] == want[i] { continue; }
        let j = loc.iter().position(|&x| x == want[i]).unwrap();
        let (x, y) = (loc[i], loc[j]);
        vm.swap(x, y);
        loc.swap(i, j);
    }
    vm.cx(v[n - 2], v[n - 1]);
    vm.cx(a[n - 1], v[n - 1]);
}

/// Wave 3 `quad_v2` asymmetric inner step (`Y += V` on `B_y = B_v - dv` bits [`dv in {2, 3}`] with `zero = true`,
/// rotating `V += A` on `B_v - 2` bits using `2`-bit carry cache `[d0, a1, d2, a0]`, optional `omit_last_v` Phase 5!).
#[allow(clippy::too_many_arguments)]
pub fn scan_step_asym_v2(
    vm: &mut LabVm,
    y_hi: &[u16],
    v_hi: &[u16],
    a_hi: &[u16],
    z: u16,
    d0: u16,
    d2: u16,
    j: usize,
    steps: usize,
    omit_last_v: bool,
) {
    assert!(steps % 32 == 0 && j < steps);
    let bv = v_hi.len();
    let by = y_hi.len();
    assert!(a_hi.len() == bv && bv > by && by >= 3);
    let dv = bv - by;
    assert!(dv == 2 || dv == 3, "scan_step_asym_v2 supports dv in {{2, 3}}, got {dv}");

    if j == 0 {
        v_only_quad_seed2(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], d0, d2, false);
    }
    let d_arr = [d0, a_hi[1], d2, a_hi[0]];
    let cv = d_arr[j & 3];
    let v = &v_hi[2..];
    let a = &a_hi[2..];
    let n = v.len();
    assert!(n >= 35, "quad_v2 requires n = bv - 2 >= 35, got {n}");

    if j == 0 { vm.cx(v[n - 2], v[n - 1]); }

    let mut vel = v.to_vec();
    let mut acc = a.to_vec();
    let mut segs: Vec<(usize, usize)> = Vec::new();
    let mut m = 0usize;
    let tail = match (n, steps) {
        (42, 64) => 9,
        (41, 64) => 0,
        (40, 64) => 7,
        (39, 64) => 6,
        (38, 64) => 5,
        (40, 32) => 7,
        (39, 32) => 6,
        (38, 32) => 5,
        _ => 0,
    };
    for len in [32usize, 16, 9, 8, 7, 6, 5, 4, 2] {
        if len == tail {
            // explicit tail segment
        } else if len % 2 == 1 || len == 6 {
            continue;
        } else if steps % (2 * len) != 0 {
            continue;
        }
        while m + len <= n - 1 {
            segs.push((m, m + len));
            for i in 0..len {
                let k = (i + len - (j / 2) % len) % len;
                vel[m + i] = if j % 2 == 0 { v[m + k] } else { a[m + k] };
                acc[m + i] = if j % 2 == 0 { a[m + k] } else { v[m + (k + len - 1) % len] };
            }
            m += len;
        }
    }
    let alternate: &[usize] = if omit_last_v {
        match (m, steps) {
            (40, 64) => &[31, 9],
            (39, 64) => &[31, 8],
            (38, 64) => &[31, 7],
            (37, 64) => &[31, 6],
            (36, 64) => &[31, 5],
            (40, 32) => &[15, 15, 10],
            (39, 32) => &[15, 15, 9],
            (38, 32) => &[15, 15, 8],
            (37, 32) => &[15, 15, 7],
            _ => &[],
        }
    } else {
        &[]
    };
    if !alternate.is_empty() {
        if j % 2 != 0 { segs.clear(); }
        let mut lo = 0usize;
        for &len in alternate {
            if j % 2 != 0 { segs.push((lo, lo + len)); }
            for i in 0..len {
                let lane = a[lo + (i + len - (j / 2) % len) % len];
                if j % 2 == 0 { acc[lo + i] = lane; } else { vel[lo + i] = lane; }
            }
            lo += len;
        }
        assert_eq!(lo, m);
    }

    if j == 0 {
        for i in 0..m { vm.cx(v[i], a[i]); }
    }

    // 1. Asymmetric `Y += V` on top `B_y` bits (`&vel[dv - 2..]`, `zero = true`, `5OP` enabled!)
    let u5 = DEV_SCAN_ASYM_5OP.load(Ordering::Relaxed) != 0;
    vm.scan_add_top(&vel[dv - 2..], y_hi, z, true, false, u5);
    if j % 2 != 0 && asym_v2_brk() != 4 {
        vm.cx(a[n - 1], y_hi[by - 1]);
    }

    if omit_last_v && j + 1 == steps {
        assert!(j % 2 == 1);
        scan_tail_decode_lab(vm, v, a, &vel, &acc, m);
        v_only_quad_seed2(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], d0, d2, true);
        return;
    }

    // 2. Rotating `V += A` on `n = B_v - 2` bits (`5` ops/bit!)
    let prev = |i: usize| if i == 0 { cv } else { vel[i - 1] };
    for i in 0..m {
        vm.cx(vel[i], prev(i));
        if i == n - 2 { vm.ccx(prev(i), acc[i], vel[n - 1]); }
        else { vm.ccx(prev(i), acc[i], vel[i]); }
    }
    if m < n - 1 {
        vm.scan_add_top(&acc[m..], &vel[m..], vel[m - 1], false, true, DEV_SCAN_ASYM_5OP.load(Ordering::Relaxed) != 0);
    }
    for &(lo, end) in segs.iter().rev() {
        let cur = vel[end - 1];
        for i in (lo + 1..end).rev() {
            if i != n - 2 { vm.ccx(prev(i), acc[i], cur); }
            vm.cx(prev(i), cur);
            vm.cx(cur, acc[i]);
        }
        let x = prev(lo);
        vm.ccx(x, acc[lo], cur);
        vm.cx(cur, x);
        vm.cx(x, cur);
        vm.cx(x, acc[lo]);
    }
    if m == n - 1 { vm.cx(acc[n - 2], vel[n - 1]); }

    if j + 1 == steps {
        if tail != 0 {
            for word in [v, a] {
                let lo = m - tail;
                let mut loc: Vec<usize> = (0..tail).map(|i| (i + tail - (steps / 2) % tail) % tail).collect();
                for i in 0..tail {
                    if loc[i] == i { continue; }
                    let pos = loc.iter().position(|&q| q == i).unwrap();
                    let (x, y) = (word[lo + loc[i]], word[lo + i]);
                    vm.swap(x, y);
                    loc.swap(i, pos);
                }
            }
        }
        for i in 0..m { vm.cx(v[i], a[i]); }
        vm.cx(v[n - 2], v[n - 1]);
        v_only_quad_seed2(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], d0, d2, true);
    }
}

// ============================================================================
// WAVE 11: `LEVER_SCAN_ASYM_ROLLING_V4` — Exact Pure-NCT Rolling + Period-8/16
// Carry-Cached Asymmetric Inner Step (`dv in {2, 3}`, `0` Q, `0` Hmr, `+0.00` LAM!)
// ============================================================================

/// Default-on Wave 11 Toffoli-first switch for `scan_step_asym_rolling_v4`:
/// - `1` (DEFAULT): enable `scan_step_asym_rolling_v4` (`vel_pack3` + `hy[0..7]` exact zero-parity
///   period-8 carry cache + 2-CCX `a_hi[2]` erasure for rolling `q = c4` + period-16 `k_memo` carry
///   memoization + `use_5op = false`, cutting `-5.4..-6.1` CCX/step at `0` Q, `0` Hmr, `+0.00` LAM!).
/// - `0`: inert fallback to legacy `scan_step_asym_v2` (respecting `DEV_SCAN_ASYM_5OP`).
pub static DEV_SCAN_ASYM_ROLLING: AtomicU8 = AtomicU8::new(1);

/// Controls `use_5op` inside legacy `scan_step_asym` / `scan_step_asym_v2`:
/// `0` = T-first (`CX+CCX+CX`, saves `-1.00` CCX/step vs `5OP`), `1` = legacy ops-first (`CCX+CCX`).
pub static DEV_SCAN_ASYM_5OP: AtomicU8 = AtomicU8::new(0);

/// Deliberate break controls for `scan_step_asym_rolling_v4` (non-vacuous verification):
/// `0` = normal exact, `1` = omit `v1` term in `erase_a2`, `2` = omit `hy_pack_dv2` teardown,
/// `3` = corrupt rolling `q` carry update on `j == 5`.
pub static DEV_SCAN_ASYM_ROLLING_BREAK: AtomicU8 = AtomicU8::new(0);

#[inline]
fn asym_roll_brk() -> u8 {
    DEV_SCAN_ASYM_ROLLING_BREAK.load(Ordering::Relaxed)
}

/// Exact `vel_pack3` carry cache on `w = v_hi[2]`, `b = a_hi[2]`, `s = [d0, a1, d2, a0]` into `tmp[0..6]`, temp `u = z`.
fn asym_vel_pack3(vm: &mut LabVm, w: u16, b: u16, s: &[u16; 4], tmp: &[u16], u: u16, rev: bool) {
    vm.cap_begin();
    vm.cx(b, w);
    for i in 0..4 {
        vm.cx(b, s[i]);
        vm.cx(s[i], u);
        vm.ccx(s[i], w, tmp[i]);
        vm.cx(b, tmp[i]);
        vm.cx(s[i], w);
    }
    vm.cx(b, w);
    vm.cx(u, w);
    vm.ccx(s[0], u, tmp[4]);
    vm.ccx(s[1], u, tmp[5]);
    for &x in s {
        vm.cx(x, u);
    }
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

/// Exact `7`-CCX period-8 `dv = 2` position-carry cache `hy[0..7]` (`cy1[j] = y0(j) & v2(j)`).
/// Since `XOR_{j=0..7} cy1[j] == 0`, `v2(8) == v2(0)`, and `y0(8) == y0(0)` identically on all `128` states,
/// both `y0` and `v2` return unchanged on exit and `cy1[7] = XOR(hy[0..7])` needs `0` extra wires.
fn asym_hy_pack_dv2(vm: &mut LabVm, y0: u16, v2: u16, s: &[u16; 4], hy: &[u16], rev: bool) {
    if rev && asym_roll_brk() == 2 {
        return;
    }
    vm.cap_begin();
    for j in 0..7 {
        vm.ccx(y0, v2, hy[j]);
        vm.cx(v2, y0);
        vm.cx(s[j & 3], v2);
    }
    vm.cx(v2, y0);
    vm.cx(s[3], v2);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

/// Exact `2`-CCX erasure of `a_hi[2]` to clean `|0>` after `asym_vel_pack3`, freeing `a_hi[2]`
/// as the rolling carry wire `q = c4` for `v_hi[3]` (`0` extra `clean_pad` wires!).
/// Uses exact identity `a2 == s[2] ^ r ^ (v0 & (r ^ u)) ^ (v1 & (s[0] ^ s[1]))`, where `u = XOR(s)` and `r = d3[4] ^ d3[5]`.
fn asym_erase_a2(vm: &mut LabVm, v0: u16, v1: u16, a2: u16, s: &[u16; 4], d3: &[u16], z: u16, rev: bool) {
    vm.cap_begin();
    for &si in s {
        vm.cx(si, z);
    }
    vm.cx(d3[4], z);
    vm.cx(d3[5], z);
    vm.ccx(v0, z, a2);
    vm.cx(d3[5], z);
    vm.cx(d3[4], z);
    for &si in s {
        vm.cx(si, z);
    }
    vm.cx(s[0], z);
    vm.cx(s[1], z);
    if asym_roll_brk() != 1 {
        vm.ccx(v1, z, a2);
    }
    vm.cx(s[1], z);
    vm.cx(s[0], z);
    vm.cx(s[2], a2);
    vm.cx(d3[4], a2);
    vm.cx(d3[5], a2);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

/// Temporarily uncompute `q = a_hi[2]` (and optionally `d3[4] = work[6]` when `borrow_d3_4 == true`)
/// to clean `|0>` right before `hit_dec` at `j % 4 == 3` (`j > 0`) on tight `clean_pad` scans (`E5_620`, `clean_pad = 18`).
#[inline]
pub fn asym_rolling_borrow_e5(
    vm: &mut LabVm,
    v_hi: &[u16],
    a_hi: &[u16],
    z: u16,
    work: &[u16],
    borrow_d3_4: bool,
    restore: bool,
) {
    let s = [work[0], a_hi[1], work[1], a_hi[0]];
    let (w, b, q) = (v_hi[3], a_hi[3], a_hi[2]);
    let d3_3 = work[2 + 3];
    let d3_4 = work[2 + 4];
    vm.cap_begin();
    vm.ccx(b, d3_3, q);
    vm.cx(w, q);
    vm.cx(b, q);
    if borrow_d3_4 {
        for &si in &s {
            vm.cx(si, z);
        }
        vm.ccx(s[0], z, d3_4);
        for &si in &s {
            vm.cx(si, z);
        }
    }
    let blk = vm.cap_end();
    vm.play(&blk, restore);
}

/// Rotating `(Y += V, V += A)` step on aligned top slices (`y.len() == v.len() == a.len() == n >= 35`,
/// `use_5op = false`, `zero = false`, `m == n - 1` for all `n in 35..=42`).
#[allow(clippy::too_many_arguments)]
fn scan_pair_top_rolling_lab(
    vm: &mut LabVm,
    y: &[u16],
    v: &[u16],
    a: &[u16],
    cy: u16,
    cv: u16,
    j: usize,
    steps: usize,
) {
    let n = v.len();
    assert_eq!(y.len(), n);
    assert_eq!(a.len(), n);
    assert!(n >= 35 && steps % 32 == 0 && j < steps);

    if j == 0 {
        vm.cx(v[n - 2], v[n - 1]);
    }
    let mut vel = v.to_vec();
    let mut acc = a.to_vec();
    let mut segs: Vec<(usize, usize)> = Vec::new();
    let mut m = 0usize;
    let tail = match (n, steps) {
        (42, 64) => 9,
        (41, 64) => 0,
        (40, 64) => 7,
        (39, 64) => 6,
        (38, 64) => 5,
        (37, 64) => 0,
        (36, 64) => 3,
        (35, 64) => 0,
        (40, 32) => 7,
        (39, 32) => 6,
        (38, 32) => 5,
        (37, 32) => 0,
        (36, 32) => 3,
        (35, 32) => 0,
        _ => 0,
    };
    for len in [32usize, 16, 9, 8, 7, 6, 5, 4, 3, 2] {
        if len == tail {
            // explicit tail segment
        } else if len % 2 == 1 || len == 6 {
            continue;
        } else if steps % (2 * len) != 0 {
            continue;
        }
        while m + len <= n - 1 {
            segs.push((m, m + len));
            for i in 0..len {
                let k = (i + len - (j / 2) % len) % len;
                vel[m + i] = if j % 2 == 0 { v[m + k] } else { a[m + k] };
                acc[m + i] = if j % 2 == 0 { a[m + k] } else { v[m + (k + len - 1) % len] };
            }
            m += len;
        }
    }
    if j == 0 {
        for i in 0..m {
            vm.cx(v[i], a[i]);
        }
    }

    // 1. `Y += V` (`zero = false`, `use_5op = false` -> exact `-1` CCX/step!)
    vm.scan_add_top(&vel, y, cy, false, false, false);
    if j % 2 != 0 {
        vm.cx(a[n - 1], y[n - 1]);
    }

    // 2. Rotating `V += A` (`cv = q`)
    let prev = |i: usize| if i == 0 { cv } else { vel[i - 1] };
    for i in 0..m {
        vm.cx(vel[i], prev(i));
        if i == n - 2 {
            vm.ccx(prev(i), acc[i], vel[n - 1]);
        } else {
            vm.ccx(prev(i), acc[i], vel[i]);
        }
    }
    if m < n - 1 {
        vm.scan_add_top(&acc[m..], &vel[m..], vel[m - 1], false, true, false);
    }
    for &(lo, end) in segs.iter().rev() {
        let cur = vel[end - 1];
        for i in (lo + 1..end).rev() {
            if i != n - 2 {
                vm.ccx(prev(i), acc[i], cur);
            }
            vm.cx(prev(i), cur);
            vm.cx(cur, acc[i]);
        }
        let x = prev(lo);
        vm.ccx(x, acc[lo], cur);
        vm.cx(cur, x);
        vm.cx(x, cur);
        vm.cx(x, acc[lo]);
    }
    if m == n - 1 {
        vm.cx(acc[n - 2], vel[n - 1]);
    }

    if j + 1 == steps {
        if tail != 0 {
            for word in [v, a] {
                let lo = m - tail;
                let mut loc: Vec<usize> = (0..tail).map(|i| (i + tail - (steps / 2) % tail) % tail).collect();
                for i in 0..tail {
                    if loc[i] == i {
                        continue;
                    }
                    let pos = loc.iter().position(|&q| q == i).unwrap();
                    let (x, y) = (word[lo + loc[i]], word[lo + i]);
                    vm.swap(x, y);
                    loc.swap(i, pos);
                }
            }
        }
        for i in 0..m {
            vm.cx(v[i], a[i]);
        }
        vm.cx(v[n - 2], v[n - 1]);
    }
}

/// Exact Wave 11 Pure-NCT Toffoli-First Asymmetric Inner Step (`dv in {2, 3}`, `steps in {32, 64}`):
/// - `dv == 2`: requires `work.len() >= 15 + k_memo` (`k_memo <= 16`):
///   `v_only_quad_seed2` (`2`) + `vel_pack3` (`6`) + `hy[0..7]` (`7`) + freed `a_hi[2]` rolling `q` (`0`)
///   + `k_memo` period-16 `cy2` carry-memo slots -> cuts **`-5.52..-6.08` CCX/step** (`+0.00` LAM, `0` Q, `0` Hmr!).
/// - `dv == 3`: requires `work.len() >= 8 + k_memo` (`k_memo <= 16`):
///   `v_only_quad_seed2` (`2`) + `vel_pack3` (`6`) + freed `a_hi[2]` rolling `q` (`0`)
///   + `k_memo` period-16 `cy1` carry-memo slots -> cuts **`-3.73..-4.58` CCX/step** (`+0.00` LAM, `0` Q, `0` Hmr!).
#[allow(clippy::too_many_arguments)]
pub fn scan_step_asym_rolling_v4(
    vm: &mut LabVm,
    y_hi: &[u16],
    v_hi: &[u16],
    a_hi: &[u16],
    z: u16,
    work: &[u16],
    j: usize,
    steps: usize,
    k_memo: usize,
) {
    let bv = v_hi.len();
    let by = y_hi.len();
    assert!(a_hi.len() == bv && bv > by && (steps == 32 || steps == 64) && j < steps);
    let dv = bv - by;
    assert!(dv == 2 || dv == 3, "scan_step_asym_rolling_v4 supports dv in {{2, 3}}, got {dv}");
    let base_w = if dv == 2 { 15usize } else { 8usize };
    assert!(work.len() >= base_w + k_memo && k_memo <= 16);
    assert!(bv >= 39, "scan_step_asym_rolling_v4 requires bv >= 39 (n = bv-4 >= 35), got {bv}");

    let (d0, d2) = (work[0], work[1]);
    let d3 = &work[2..8];
    let hy = if dv == 2 { &work[8..15] } else { &[][..] };
    let memo = &work[base_w..base_w + k_memo];
    let s = [d0, a_hi[1], d2, a_hi[0]];
    let (w, b, q) = (v_hi[3], a_hi[3], a_hi[2]);

    if j == 0 {
        v_only_quad_seed2(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], d0, d2, false);
        asym_vel_pack3(vm, v_hi[2], a_hi[2], &s, d3, z, false);
        if dv == 2 {
            asym_hy_pack_dv2(vm, y_hi[0], v_hi[2], &s, hy, false);
        }
        asym_erase_a2(vm, v_hi[0], v_hi[1], a_hi[2], &s, d3, z, false);
        for i in 0..4 {
            vm.cx(b, d3[i]);
        }
        vm.cx(b, q);
        vm.cx(w, b);
        vm.ccx(b, d3[0], q);
    }

    let p16 = j & 15;
    let use_m = p16 < k_memo;

    if dv == 2 {
        let phase8 = j & 7;
        if phase8 == 7 {
            for k in 0..6 {
                vm.cx(hy[k], hy[6]);
            }
        }
        let cy1 = if phase8 == 7 { hy[6] } else { hy[phase8] };
        if use_m {
            let ms = memo[p16];
            if j < 16 {
                vm.cx(w, y_hi[1]);
                vm.cx(w, cy1);
                vm.ccx(y_hi[1], cy1, ms);
                vm.cx(w, ms);
                vm.cx(w, cy1);
                vm.cx(w, y_hi[1]);
            }
            scan_pair_top_rolling_lab(vm, &y_hi[2..], &v_hi[4..], &a_hi[4..], ms, q, j, steps);
            if j + 16 >= steps {
                vm.cx(w, y_hi[1]);
                vm.cx(w, cy1);
                vm.ccx(y_hi[1], cy1, ms);
                vm.cx(w, ms);
                vm.cx(w, cy1);
                vm.cx(w, y_hi[1]);
            }
            vm.cx(w, y_hi[1]);
            vm.cx(cy1, y_hi[1]);
        } else {
            vm.maj(cy1, y_hi[1], w);
            scan_pair_top_rolling_lab(vm, &y_hi[2..], &v_hi[4..], &a_hi[4..], w, q, j, steps);
            vm.uma(cy1, y_hi[1], w);
        }
        if phase8 == 7 {
            for k in 0..6 {
                vm.cx(hy[k], hy[6]);
            }
        }
    } else {
        if use_m {
            let ms = memo[p16];
            if j < 16 {
                vm.ccx(y_hi[0], w, ms);
            }
            scan_pair_top_rolling_lab(vm, &y_hi[1..], &v_hi[4..], &a_hi[4..], ms, q, j, steps);
            if j + 16 >= steps {
                vm.ccx(y_hi[0], w, ms);
            }
            vm.cx(w, y_hi[0]);
        } else {
            vm.ccx(y_hi[0], w, z);
            scan_pair_top_rolling_lab(vm, &y_hi[1..], &v_hi[4..], &a_hi[4..], z, q, j, steps);
            vm.ccx(y_hi[0], w, z);
            vm.cx(w, y_hi[0]);
        }
    }

    let cur = d3[j & 3];
    if (j & 3) == 3 {
        vm.cx(d3[4], d3[0]);
    }
    if j + 1 < steps {
        vm.cx(cur, w);
        vm.cx(cur, b);
        let nxt = d3[(j + 1) & 3];
        vm.cx(cur, q);
        vm.cx(nxt, cur);
        if !(asym_roll_brk() == 3 && j == 5) {
            vm.ccx(b, cur, q);
        }
        vm.cx(nxt, cur);
        if (j & 3) == 3 {
            vm.cx(d3[5], d3[1]);
            for i in 0..2 {
                vm.cx(d3[i + 4], d3[i + 2]);
                vm.cx(s[i], d3[i + 2]);
                vm.cx(s[i + 2], d3[i + 2]);
            }
        }
    } else {
        vm.ccx(b, cur, q);
        vm.cx(w, b);
        vm.cx(b, q);
        vm.cx(cur, w);
        vm.cx(d3[5], d3[1]);
        for i in 0..2 {
            vm.cx(d3[i + 4], d3[i + 2]);
            vm.cx(s[i], d3[i + 2]);
            vm.cx(s[i + 2], d3[i + 2]);
        }
        for i in 0..4 {
            vm.cx(b, d3[i]);
        }
        asym_erase_a2(vm, v_hi[0], v_hi[1], a_hi[2], &s, d3, z, true);
        if dv == 2 {
            asym_hy_pack_dv2(vm, y_hi[0], v_hi[2], &s, hy, true);
        }
        asym_vel_pack3(vm, v_hi[2], a_hi[2], &s, d3, z, true);
        v_only_quad_seed2(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], d0, d2, true);
    }
}

/// Resolve Wave 11 rolling-v4 geometry `(use_roll, reserve, k_memo, need_borrow_n)` for any quadratic scan.
#[inline]
pub fn resolve_asym_rolling_cfg(
    use_asym_v2: bool,
    asym_p5: bool,
    use_mcx_mbu: bool,
    asym_bv: usize,
    asym_dv: usize,
    steps: usize,
    clean_pad_len: usize,
) -> (bool, usize, usize, usize) {
    if DEV_SCAN_ASYM_ROLLING.load(Ordering::Relaxed) != 1
        || !use_asym_v2
        || asym_p5
        || use_mcx_mbu
        || asym_bv < 39
        || (asym_dv != 2 && asym_dv != 3)
        || (steps != 32 && steps != 64)
    {
        return (false, if use_asym_v2 { 2 } else { 1 }, 0, 0);
    }
    let base_w = if asym_dv == 2 { 15usize } else { 8usize };
    if clean_pad_len >= base_w + 5 {
        let k_memo = (clean_pad_len - (base_w + 5)).min(16);
        (true, base_w + k_memo, k_memo, 0)
    } else if asym_dv == 2 && clean_pad_len >= 18 {
        // Tight pool (`E5_620`, `clean_pad = 18..19`): borrow `q` (or `q + d3[4]`) at `count` steps (`j % 4 == 3`)!
        let avail = clean_pad_len - 15;
        let need_borrow = 5usize.saturating_sub(avail); // 2 for len=18, 1 for len=19
        (true, 15, 0, need_borrow)
    } else {
        (false, 2, 0, 0)
    }
}

/// Wave 3 generalized zero-drift block reload (`dv in {2, 3}`, Shared-D fast `SGN`, optional `omit_last_v` Phase 5!).
#[allow(clippy::too_many_arguments)]
pub fn reload_block_asym_v2_frac(
    vm: &mut LabVm,
    y_reg: &[u16],
    v_reg: &[u16],
    a_reg: &[u16],
    a_frac: &[u16],
    bv: usize,
    dv: usize,
    m_log2: usize,
    clean_pad: &[u16],
    dirty_pad: &[u16],
    z: u16,
    signed_a_lo: bool,
    omit_last_v: bool,
) {
    assert!(dv == 2 || dv == 3);
    let w = y_reg.len();
    assert_eq!(v_reg.len(), w);
    assert_eq!(a_reg.len(), w);
    assert!(a_frac.is_empty() || a_frac.len() == m_log2);
    let sh_v = w - bv;
    let v_lo = &v_reg[..sh_v];
    let a_lo = &a_reg[..sh_v];
    let v_hi = &v_reg[sh_v..];
    let a_hi = &a_reg[sh_v..];
    let c_len = clean_pad.len();
    assert!(c_len >= 6 + dv);

    if dv == 2 {
        emit_q2_zero_drift(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], clean_pad[0], clean_pad[1], false);
    } else {
        emit_q3_zero_drift(
            vm, v_hi[0], v_hi[1], v_hi[2], a_hi[0], a_hi[1], a_hi[2],
            clean_pad[0], clean_pad[1], clean_pad[2], false,
        );
    }

    let y_add_w = w - m_log2;
    let tail_p = y_add_w - (sh_v + dv);
    let max_cz_p = if signed_a_lo { c_len - 2 - dv } else { c_len - dv };
    let cz_p = max_cz_p.min(tail_p);
    let d_p = tail_p - cz_p;
    assert!(dirty_pad.len() >= d_p);
    let mut plus = Vec::with_capacity(y_add_w);
    plus.extend_from_slice(v_lo);
    plus.extend_from_slice(&clean_pad[..dv]);
    plus.extend_from_slice(&clean_pad[dv..dv + cz_p]);
    plus.extend_from_slice(&dirty_pad[..d_p]);
    vm.add_zero_slice(&plus, &y_reg[m_log2..], z, sh_v + dv, sh_v + dv + cz_p);

    if dv == 2 {
        emit_q2_zero_drift(vm, v_hi[0], v_hi[1], a_hi[0], a_hi[1], clean_pad[0], clean_pad[1], true);
    } else {
        emit_q3_zero_drift(
            vm, v_hi[0], v_hi[1], v_hi[2], a_hi[0], a_hi[1], a_hi[2],
            clean_pad[0], clean_pad[1], clean_pad[2], true,
        );
    }

    let y_sub_w = w - (m_log2 - 1);
    let tail_m = y_sub_w - (sh_v + 1);
    let mut minus = Vec::with_capacity(y_sub_w);
    minus.extend_from_slice(a_lo);
    if !signed_a_lo {
        let cz_m = (cz_p + dv).min(tail_m);
        let d_m = tail_m - cz_m;
        debug_assert_eq!(d_m, d_p);
        minus.push(a_hi[0]);
        minus.extend_from_slice(&clean_pad[..cz_m]);
        minus.extend_from_slice(&dirty_pad[..d_m]);
        vm.sub_zero_slice(&minus, &y_reg[m_log2 - 1..], z, sh_v + 1, sh_v + 1 + cz_m);
    } else {
        let s_bit = a_lo[sh_v - 1];
        let mid_b = clean_pad[0];
        let hi_b = clean_pad[1];
        let cz_m = (cz_p + dv).min(tail_m);
        let d_m = tail_m - cz_m;
        debug_assert_eq!(d_m, d_p);
        debug_assert!(cz_m <= c_len - 2);
        vm.cap_begin();
        vm.cx(a_hi[0], mid_b);
        vm.cx(s_bit, mid_b);
        vm.x(a_hi[0]);
        vm.ccx(a_hi[0], s_bit, hi_b);
        vm.x(a_hi[0]);
        let prep_ext = vm.cap_end();
        vm.play(&prep_ext, false);
        // Wave 8A `fast_sgn`: flip `dirty_pad[..d_m]` on `hi_b` around `sub_signed_slice_shared_d` so
        // `+D + (-1 - D) = -1 (mod 2^d_m)` cancels `D` identically; repay `+hi_b` at `y_reg[top_d..w]` via
        // clean-tail `add_zero_slice` instead of `csub_cuccaro_z0` (saves -14..-24 ops & -10..-15 CCX/blk, bit-exact!).
        if d_m > 1 {
            vm.fan(hi_b, &dirty_pad[..d_m]);
        }
        minus.push(mid_b);
        minus.extend_from_slice(&clean_pad[2..2 + cz_m]);
        minus.extend_from_slice(&dirty_pad[..d_m]);
        vm.sub_signed_slice_shared_d(&minus, &y_reg[m_log2 - 1..], z, sh_v + 1, sh_v + 1 + cz_m, hi_b);
        if d_m > 1 {
            vm.fan(hi_b, &dirty_pad[..d_m]);
            if asym_v2_brk() != 3 && asym_v2_brk() != 5 {
                let top_d = m_log2 + sh_v + dv + cz_p;
                let rem_w = w - top_d;
                let cz_i = (c_len - 2).min(rem_w - 1);
                let d_i = (rem_w - 1) - cz_i;
                let mut inc_a = Vec::with_capacity(rem_w);
                inc_a.push(hi_b);
                inc_a.extend_from_slice(&clean_pad[2..2 + cz_i]);
                inc_a.extend_from_slice(&dirty_pad[..d_i]);
                vm.add_zero_slice(&inc_a, &y_reg[top_d..w], z, 1, 1 + cz_i);
                if d_i > 0 {
                    vm.sub_cuccaro_z0(&dirty_pad[..d_i], &y_reg[top_d + 1 + cz_i..w], clean_pad[2]);
                }
            }
        }
        vm.play(&prep_ext, true);
    }

    let v_dst = if a_frac.is_empty() { &v_reg[m_log2..] } else { v_reg };
    let v_add_w = v_dst.len();
    let src_lo_w = a_frac.len() + sh_v;
    if omit_last_v {
        // 5-gate mod-4 pre-subtract `v_hi[0..2] -= a_hi[0..2]` so `scan_split_end_z` restores `v_hi[0..2]`
        // and injects the EXACT missing carry `d[3] = [v_hi_0[0..2] < a_hi[0..2]]` into bit `sh_v + 2`!
        vm.x(v_hi[0]);
        vm.ccx(a_hi[0], v_hi[0], v_hi[1]);
        vm.x(v_hi[0]);
        vm.cx(a_hi[0], v_hi[0]);
        vm.cx(a_hi[1], v_hi[1]);
        let mut low_vec = Vec::with_capacity(src_lo_w);
        low_vec.extend_from_slice(a_frac);
        low_vec.extend_from_slice(a_lo);
        vm.scan_split_end_z(v_dst, &low_vec, a_hi, m_log2, z, clean_pad[0], signed_a_lo);
    } else {
        let tail_v = v_add_w - src_lo_w;
        let mut v_src = Vec::with_capacity(v_add_w);
        v_src.extend_from_slice(a_frac);
        v_src.extend_from_slice(a_lo);
        if signed_a_lo {
            let s_copy = clean_pad[0];
            let cz_v = (c_len - 1).min(tail_v);
            let d_v = tail_v - cz_v;
            assert!(dirty_pad.len() >= d_v);
            v_src.extend_from_slice(&clean_pad[1..1 + cz_v]);
            v_src.extend_from_slice(&dirty_pad[..d_v]);
            vm.cx(a_lo[sh_v - 1], s_copy);
            vm.add_signed_slice(&v_src, v_dst, z, src_lo_w, src_lo_w + cz_v, s_copy);
            vm.cx(a_lo[sh_v - 1], s_copy);
        } else {
            let cz_v = c_len.min(tail_v);
            let d_v = tail_v - cz_v;
            assert!(dirty_pad.len() >= d_v);
            v_src.extend_from_slice(&clean_pad[..cz_v]);
            v_src.extend_from_slice(&dirty_pad[..d_v]);
            vm.add_zero_slice(&v_src, v_dst, z, src_lo_w, src_lo_w + cz_v);
            if d_v > 0 {
                vm.sub_cuccaro_z0(&dirty_pad[..d_v], &v_dst[src_lo_w + cz_v..], clean_pad[0]);
            }
        }
    }
}

/// Generalized `emit_asym_pre_shift` supporting BOTH `dv = 2` and `dv = 3` (`Yctr = +(m/4) * 2^sh_y`!).
#[allow(clippy::too_many_arguments)]
pub fn emit_asym_pre_shift_dv(
    vm: &mut LabVm,
    y_reg: &[u16],
    v_reg: &[u16],
    a_reg: &[u16],
    bv: usize,
    dv: usize,
    m_log2: usize,
    clean_pad: &[u16],
    dirty_pad: &[u16],
    z: u16,
    signed_a_lo: bool,
    apply_y_ctr: bool,
    rev: bool,
) {
    assert!(dv == 2 || dv == 3);
    if dv == 2 {
        emit_asym_pre_shift(vm, y_reg, v_reg, a_reg, bv, m_log2, clean_pad, dirty_pad, z, signed_a_lo, apply_y_ctr, rev);
        return;
    }
    let w = y_reg.len();
    let sh_v = w - bv;
    let c_len = clean_pad.len();
    vm.cap_begin();
    emit_asym_pre_shift(vm, y_reg, v_reg, a_reg, bv, m_log2, clean_pad, dirty_pad, z, signed_a_lo, false, false);
    if apply_y_ctr {
        // Optimal dv = 3 centering:
        // - `signed_a_lo = false` (unsgn): minimax `+3 << (sh_v + dv + m_log2 - 3)` (`+24 * 2^sh_y` at m=64 -> 0/36,096 FN, max/HW=0.938!)
        // - `signed_a_lo = true`  (SGN):   mean/minimax `+1 << (sh_v + dv + m_log2 - 2)` (`+16 * 2^sh_y` at m=64 -> 0/36,096 FN, max/HW=0.847!)
        if !signed_a_lo {
            let yctr_sh = sh_v + dv + m_log2 - 3;
            let yc_w = w - yctr_sh;
            let tail_c = yc_w - 2;
            let cz_c = (c_len - 2).min(tail_c);
            let d_c = tail_c - cz_c;
            assert!(dirty_pad.len() >= d_c);
            let c0 = clean_pad[0];
            let c1 = clean_pad[1];
            vm.x(c0);
            vm.x(c1);
            let mut src = Vec::with_capacity(yc_w);
            src.push(c0);
            src.push(c1);
            src.extend_from_slice(&clean_pad[2..2 + cz_c]);
            src.extend_from_slice(&dirty_pad[..d_c]);
            vm.add_zero_slice(&src, &y_reg[yctr_sh..], z, 2, 2 + cz_c);
            if d_c > 0 {
                vm.sub_cuccaro_z0(&dirty_pad[..d_c], &y_reg[yctr_sh + 2 + cz_c..], clean_pad[2]);
            }
            vm.x(c0);
            vm.x(c1);
        } else {
            let yctr_sh = sh_v + dv + m_log2 - 2;
            let yc_w = w - yctr_sh;
            let tail_c = yc_w - 1;
            let cz_c = (c_len - 1).min(tail_c);
            let d_c = tail_c - cz_c;
            assert!(dirty_pad.len() >= d_c);
            let c0 = clean_pad[0];
            vm.x(c0);
            let mut src = Vec::with_capacity(yc_w);
            src.push(c0);
            src.extend_from_slice(&clean_pad[1..1 + cz_c]);
            src.extend_from_slice(&dirty_pad[..d_c]);
            vm.add_zero_slice(&src, &y_reg[yctr_sh..], z, 1, 1 + cz_c);
            if d_c > 0 {
                vm.sub_cuccaro_z0(&dirty_pad[..d_c], &y_reg[yctr_sh + 1 + cz_c..], clean_pad[1]);
            }
            vm.x(c0);
        }
    }
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

// ============================================================================
// WAVE 4 PRIMITIVES:
//   1. `emit_scanb_fold124_df1_core`: Exact folded `nv = 124` (`Q = 618`) `d_add_df1` (`w_dg in {45, 47, 49}`)
//   2. `emit_scanb_q3_reload_dirty_z`: Zero-extra-ancilla (`z` + dirty `pad_d` only!) exact `Q_3` reload for
//      `ScanB` asymmetric `By = Bv - 3` (`dv = 3`, `m_in in {64, 128}`)!
// ============================================================================

/// Exact `nv = 124` folded `b_q_offdiag` (`s_sh = 51`, `top_0 = 74`, `s_w = 127 + w_dg`, `w_dg in {45, 47, 49}`).
pub fn b_q_offdiag_altpad_nv124(
    vm: &mut LabVm,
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
    let top_0 = nv - s_sh + 1; // 74
    assert_eq!(nv, 124);
    assert_eq!(s_sh, 51);
    assert_eq!(top_0, 74);
    assert!(s_w % 2 == 0 && (172..=176).contains(&s_w), "nv124 s_w must be even in 172..=176 (w_dg in 45,47,49)");
    assert!(pad_s.len() >= s_w + 1);

    vm.cap_begin();
    let mut padded_cnt = 0usize;
    let mut sh = 0usize;
    let mut head = s_sh;
    let mut rem: Vec<u16> = Vec::with_capacity(s_w);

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
        vm.x(ctl);
        if i == 0 { vm.fan(ctl, b); }

        vm.cap_begin();
        if folded && i >= 26 {
            let (x, y) = (s[sh - 2], s[sh - 1]);
            vm.cx(e, a[0]);
            vm.ccx(x, y, e);
            vm.x(ctl);
            vm.ccx(ctl, e, a[0]);
            vm.x(ctl);
        } else {
            vm.ccx(ctl, e, a[0]);
        }
        let head_gates = vm.cap_end();
        vm.play(&head_gates, false);

        for j in 1..n {
            vm.ccx(b[j - 1], a[j - 1], if j + 1 == n && top > s_w { b[j] } else { a[j] });
        }
        if top <= s_w {
            vm.ccx(b[n - 1], a[n - 1], z);
            let t = s[end];
            if top < s_w {
                let p = &pad_s[top..s_w];
                let h = &s[top..s_w];
                let m = p.len();
                let odd = (padded_cnt & 1) != 0;
                vm.x(ctl);
                vm.cx(ctl, t);
                vm.ccx(z, t, p[0]);
                vm.cx(ctl, t);
                vm.cx(t, p[0]);
                if odd { vm.x(p[0]); }
                for j in 1..m {
                    if odd { vm.cx(p[j - 1], h[j - 1]); }
                    vm.ccx(h[j - 1], p[j - 1], if j + 1 == m { h[j] } else { p[j] });
                }
                vm.cx(p[m - 1], h[m - 1]);
                for j in (1..m).rev() {
                    if j + 1 < m { vm.ccx(h[j - 1], p[j - 1], p[j]); }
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
            if j + 1 < n || top <= s_w { vm.ccx(b[j - 1], a[j - 1], a[j]); }
            vm.cx(a[j - 1], b[j - 1]);
        }
        vm.play(&head_gates, true);
        if folded && i >= 26 {
            vm.x(ctl);
            vm.ccx(ctl, s[sh - 2], s[sh - 1]);
            vm.cx(ctl, s[sh - 2]);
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
    if folded {
        if (s_w - 2 + s_sh) % 2 == 0 {
            let i_tail = (s_w - 2 + s_sh) / 2;
            vm.ccx(v_lanes[i_tail], s[s_w - 2], s[s_w - 1]);
            vm.cx(v_lanes[i_tail], s[s_w - 2]);
        } else {
            let i_tail = (s_w - 1 + s_sh) / 2;
            vm.cx(v_lanes[i_tail], s[s_w - 1]);
        }
    }

    assert_eq!(rem.len(), s_w);
    assert_eq!(top_0 + padded_cnt, s_w);

    let thresh = 73usize;
    let mut n_vec = Vec::with_capacity(s_w);
    let mut p_vec = Vec::with_capacity(s_w - 1);
    let mut d_vec = v_lanes[s_sh..].to_vec(); // len 73
    let mut invert: Vec<u16> = vec![z];
    for j in 0..s_w {
        if j < thresh {
            n_vec.push(if j % 2 == 0 { rem[j] } else { pad_s[j] });
            if j != 0 { p_vec.push(if j % 2 == 0 { rem[j - 2] } else { pad_s[j] }); }
        } else if j % 2 != 0 {
            p_vec.push(if j == thresh { z } else { rem[j] });
            let b = if j == thresh { z } else { pad_s[j] };
            n_vec.push(b);
            d_vec.push(b);
        } else {
            p_vec.push(if j == thresh + 1 { rem[thresh - 1] } else { pad_s[j - 1] });
            n_vec.push(rem[j]);
            invert.push(rem[j]);
            d_vec.push(pad_s[j]);
        }
    }
    assert_eq!(d_vec.len(), s_w);

    let row = |vm: &mut LabVm, a: &[u16], b: &[u16], sub: bool| {
        let h = a.len() - 1;
        assert_eq!(a.len(), b.len());
        vm.cap_begin();
        for i in 1..=h { vm.cx(a[i], b[i]); }
        vm.cx(a[h - 1], b[h]);
        for i in (2..h).rev() { vm.cx(a[i - 1], a[i]); }
        vm.ccx(a[0], b[0], a[1]);
        for i in 1..h { vm.ccx(a[i], b[i], if i + 1 == h { b[h] } else { a[i + 1] }); }
        for i in (1..h).rev() {
            vm.cx(a[i], b[i]);
            vm.ccx(a[i - 1], b[i - 1], a[i]);
        }
        for i in 2..h { vm.cx(a[i - 1], a[i]); }
        for i in 0..h { vm.cx(a[i], b[i]); }
        let g = vm.cap_end();
        vm.play(&g, sub);
    };

    vm.xs(&invert);
    row(vm, &n_vec, s, true);
    vm.xs(&invert);
    row(vm, &p_vec, &s[1..], false);
    row(vm, &d_vec, s, true);

    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

/// Exact `nv = 124` folded `b_mul_vs_sym128` (`r_start = 4`, `w_dg in {45, 47, 49}`).
pub fn b_mul_vs_folded_nv124(
    vm: &mut LabVm,
    dst: &[u16],
    s: &[u16],
    s_sh: usize,
    v_lanes: &[u16],
    z: u16,
    bit_lo: usize,
    rev: bool,
    mode: usize,
    pad: &[u16],
) {
    let nv = v_lanes.len();
    let out_w = dst.len();
    assert_eq!(nv, 124);
    assert_eq!(s_sh, 51);
    assert_eq!(bit_lo, 178);
    assert!(out_w == 45 || out_w == 47 || out_w == 49);
    assert!(mode == 1 || mode == 2);
    assert!(pad.len() >= 72);

    let n_rows = 128usize;
    let rsh_base = bit_lo - s_sh; // 127
    let mut src = s[rsh_base - (n_rows - 1)..rsh_base + out_w].to_vec();
    src.push(if mode == 2 { pad[71] } else { z });
    let n = out_w;
    let active = mode == 2;

    let step = |vm: &mut LabVm, j: usize, p: u16| {
        let (x, y, t) = (src[j], src[j + 1], v_lanes[26 + j / 2]);
        vm.x(y);
        if j != 0 {
            vm.cx(y, x); vm.cx(z, x); vm.x(x);
            vm.cx(y, t); vm.ccx(t, x, y); vm.cx(y, t);
            vm.cx(p, y); vm.ccx(z, y, p); vm.cx(p, y);
            vm.cx(y, t); vm.cx(y, z); vm.ccx(t, z, y);
            vm.swap(y, z); vm.swap(y, t); vm.x(t);
        } else {
            vm.ccx(t, y, z);
            vm.x(t);
        }
    };
    let checkpoint = |vm: &mut LabVm| {
        for first in [2usize, 1usize] {
            vm.cap_begin();
            for j in first..67 {
                let a = if j == 1 { v_lanes[26] } else { pad[j - 2] };
                let b = src[j];
                let q = pad[j - 1];
                vm.x(b);
                if j % 2 == 0 || j == 1 {
                    vm.ccx(a, b, q);
                } else {
                    let t = v_lanes[26 + j / 2];
                    vm.cx(t, b);
                    if first == 1 { vm.cx(t, a); vm.cx(t, q); }
                    vm.ccx(a, b, q);
                    if first == 1 { vm.cx(t, a); }
                    vm.cx(t, b);
                }
                vm.x(b);
            }
            let g = vm.cap_end();
            vm.play(&g, false);
            let (a, b, t) = (pad[65], src[67], v_lanes[59]);
            vm.x(b); vm.cx(t, b);
            if first == 1 { vm.cx(t, a); vm.cx(t, z); }
            vm.ccx(a, b, z);
            if first == 1 { vm.cx(t, a); }
            vm.cx(t, b); vm.x(b);
            vm.play(&g, true);
        }
    };
    let restart = |vm: &mut LabVm| {
        let (x, y, t) = (src[66], src[67], v_lanes[59]);
        vm.x(x); vm.x(y);
        vm.cx(t, x); vm.cx(t, y);
        vm.ccx(x, y, t); vm.x(t);
    };
    let advance = |vm: &mut LabVm, j: usize| {
        if j == 68 { restart(vm); }
        step(vm, j, if j == 0 { pad[70] } else { v_lanes[25 + j / 2] });
    };
    let restore = |vm: &mut LabVm, start: usize, end: usize| {
        vm.cap_begin();
        for i in (start..end).step_by(2) { advance(vm, i); }
        let g = vm.cap_end();
        vm.play(&g, true);
    };

    vm.cap_begin();
    let r_start = 4usize;
    for j in 0..n { vm.cx(src[r_start + j], dst[j]); }
    for j in (r_start + 1..src.len()).rev() { vm.cx(src[j - 1], src[j]); }
    if active {
        advance(vm, 0);
        advance(vm, 2);
    }

    for r in r_start..=n_rows {
        let a = &src[r..r + n];
        if r == r_start + 1 {
            vm.x(v_lanes[nv - 1]);
            vm.fan(v_lanes[nv - 1], dst);
        } else if r >= r_start + 2 {
            let (old, cur) = (v_lanes[n_rows + 1 - r], v_lanes[n_rows - r]);
            vm.x(old);
            vm.cx(old, cur);
            vm.fan(cur, dst);
            vm.cx(old, cur);
            vm.x(cur);
        }
        vm.cap_begin();
        if r > r_start {
            let neg = v_lanes[n_rows - r];
            let u = src[r - 1];
            vm.x(u);
            if active && r % 2 == 0 {
                let x = src[r - 2];
                vm.x(x);
                vm.cx(u, a[0]); vm.x(a[0]);
                vm.ccx(z, x, u);
                vm.x(x);
                vm.x(neg); vm.ccx(neg, u, a[0]); vm.x(neg);
            } else {
                if active && r > 2 {
                    vm.cx(z, u);
                    vm.cx(z, a[0]);
                }
                vm.ccx(neg, u, a[0]);
                vm.x(a[0]);
            }
        }
        let head_gates = vm.cap_end();
        vm.play(&head_gates, false);
        for j in 1..n - 1 { vm.ccx(dst[j - 1], a[j - 1], a[j]); }
        if n > 1 { vm.ccx(dst[n - 2], a[n - 2], dst[n - 1]); }
        vm.cx(a[n - 1], dst[n - 1]);
        for j in (1..n).rev() {
            if j + 1 < n { vm.ccx(dst[j - 1], a[j - 1], a[j]); }
            vm.cx(a[j - 1], dst[j - 1]);
        }
        vm.play(&head_gates, true);
        if active && r > r_start && r % 2 == 0 {
            if r == 68 { restore(vm, 0, 66); checkpoint(vm); }
            else if r != 128 { advance(vm, r - 2); }
            else { restore(vm, 68, 126); checkpoint(vm); }
        }
        if r < n_rows {
            for j in 0..n { vm.cx(src[r + j + 1], dst[j]); }
            vm.cx(src[r], src[r + 1]);
        }
    }
    vm.fan(v_lanes[0], dst);
    vm.x(v_lanes[0]);
    let a = &src[n_rows..];
    for j in 1..n {
        vm.cx(a[j - 1], dst[j - 1]);
        vm.ccx(dst[j - 1], a[j - 1], if j + 1 == n { dst[j] } else { a[j] });
    }
    vm.cx(a[n - 1], dst[n - 1]);
    for j in (1..n - 1).rev() { vm.ccx(dst[j - 1], a[j - 1], a[j]); }
    for j in 1..n { vm.cx(a[j - 1], a[j]); }
    for j in 0..n { vm.cx(a[j], dst[j]); }
    let signed = vm.cap_end();
    vm.play(&signed, rev);
}

/// Complete folded `nv = 124` (`Q = 618`) `d_add_df1` core (`w_dg in {45, 47, 49}`).
pub fn emit_scanb_fold124_df1_core(
    vm: &mut LabVm,
    d_reg: &[u16],
    s_dg: &[u16],
    v_lanes: &[u16],
    sig_lane: u16,
    pad_s: &[u16],
    pad_d: &[u16],
    z: u16,
    rev: bool,
) {
    vm.cap_begin();
    vm.fan(sig_lane, d_reg);
    b_mul_vs_folded_nv124(vm, d_reg, s_dg, 51, v_lanes, z, 178, true, 1, pad_d);
    b_q_offdiag_altpad_nv124(vm, s_dg, 51, v_lanes, pad_s, z, false, true);
    b_mul_vs_folded_nv124(vm, d_reg, s_dg, 51, v_lanes, z, 178, false, 2, pad_d);
    vm.fan(sig_lane, d_reg);
    let blk = vm.cap_end();
    vm.play(&blk, rev);
}

#[inline]
fn mcx3_dirty_w4(vm: &mut LabVm, c0: u16, c1: u16, c2: u16, t: u16, d: u16) {
    vm.ccx(c0, c1, d);
    vm.ccx(d, c2, t);
    vm.ccx(c0, c1, d);
    vm.ccx(d, c2, t);
}

#[inline]
fn mcx4_dirty_w4(vm: &mut LabVm, c0: u16, c1: u16, c2: u16, c3: u16, t: u16, d0: u16, d1: u16) {
    vm.ccx(c0, c1, d0);
    vm.ccx(d0, c2, d1);
    vm.ccx(d1, c3, t);
    vm.ccx(d0, c2, d1);
    vm.ccx(c0, c1, d0);
    vm.ccx(d0, c2, d1);
    vm.ccx(d1, c3, t);
    vm.ccx(d0, c2, d1);
}

#[inline]
fn cinc4_dirty_w4(vm: &mut LabVm, ctl: u16, r: [u16; 4], d0: u16, d1: u16) {
    let [r0, r1, r2, r3] = r;
    mcx4_dirty_w4(vm, ctl, r0, r1, r2, r3, d0, d1);
    mcx3_dirty_w4(vm, ctl, r0, r1, r2, d0);
    vm.ccx(ctl, r0, r1);
    vm.cx(ctl, r0);
}

#[inline]
fn cinc3_dirty_w4(vm: &mut LabVm, ctl: u16, r: [u16; 3], d0: u16) {
    let [r0, r1, r2] = r;
    mcx3_dirty_w4(vm, ctl, r0, r1, r2, d0);
    vm.ccx(ctl, r0, r1);
    vm.cx(ctl, r0);
}

/// Exact 4-bit `R += K(y0_old, v[0..3], a[0..3])` on `R = [y1, y2, y3, carry_tgt]` using CLEAN `z = |0>`:
/// `K = 4 - ~u0 + m1*(2*v1 - 1) + m2*(4*v2 - 2)` where `u0 = a0 ? y0_old : v0`, `m1 = ~a0 & ~a1`, `m2 = m1 & ~a2`.
/// Since `0 <= y_old + K <= 14 < 16`, intermediate values stay strictly inside `[0, 14]` and `carry_tgt` is ONLY XORed!
#[allow(clippy::too_many_arguments)]
fn emit_q3_u_fwd_clean_z(
    vm: &mut LabVm,
    y0: u16,
    r: [u16; 4],
    v: &[u16],
    a: &[u16],
    z: u16,
    d1: u16,
    d2: u16,
) {
    let [r0, r1, r2, r3] = r;
    // 1. R += 4 (0 CCX!)
    vm.cx(r2, r3);
    vm.x(r2);

    // 2. R -= ~u0 (in-place u0 on v[0], clean-z 7-CCX cinc4!)
    vm.cx(v[0], y0);
    vm.ccx(a[0], y0, v[0]);
    vm.x(v[0]);
    vm.x(r0); vm.x(r1); vm.x(r2);
    vm.ccx(v[0], r0, z);
    mcx3_dirty_w4(vm, z, r1, r2, r3, d1);
    vm.ccx(z, r1, r2);
    vm.cx(z, r1);
    vm.ccx(v[0], r0, z);
    vm.cx(v[0], r0);
    vm.x(r0); vm.x(r1); vm.x(r2);
    vm.x(v[0]);
    vm.ccx(a[0], y0, v[0]);
    vm.cx(v[0], y0);

    // 3. R += m1*(2*v1 - 1) and R += m2*(4*v2 - 2) sharing clean z = m1 = ~a0 & ~a1!
    vm.x(a[0]); vm.x(a[1]);
    vm.ccx(a[0], a[1], z);
    vm.x(v[1]);
    vm.cx(v[1], r0); vm.cx(v[1], r1); vm.cx(v[1], r2);
    cinc4_dirty_w4(vm, z, [r0, r1, r2, r3], d1, d2);
    vm.cx(v[1], r0); vm.cx(v[1], r1); vm.cx(v[1], r2);
    vm.x(v[1]);

    vm.x(a[2]);
    vm.x(v[2]);
    vm.cx(v[2], r1); vm.cx(v[2], r2);
    mcx4_dirty_w4(vm, z, a[2], r1, r2, r3, d1, d2);
    mcx3_dirty_w4(vm, z, a[2], r1, r2, d1);
    vm.ccx(z, a[2], r1);
    vm.cx(v[2], r1); vm.cx(v[2], r2);
    vm.x(v[2]);
    vm.x(a[2]);
    vm.ccx(a[0], a[1], z);
    vm.x(a[0]); vm.x(a[1]);
}

/// Fused carry-only uncompute of `carry_tgt` (`d0`) via `[~y_new + K >= 8] == carry(y_old, K)`:
/// skips `m2` updates on `[r1, r2]` and keeps `z = m1` live across `m1` fwd + `m2` carry + `m1` inv!
#[allow(clippy::too_many_arguments)]
fn emit_q3_uncompute_d0_fused(
    vm: &mut LabVm,
    y0: u16,
    r: [u16; 4],
    v: &[u16],
    a: &[u16],
    z: u16,
    d1: u16,
    d2: u16,
) {
    let [r0, r1, r2, r3] = r;
    vm.x(r0); vm.x(r1); vm.x(r2);

    vm.cx(r2, r3);
    vm.x(r2);

    vm.cx(a[0], y0);
    vm.cx(v[0], y0);
    vm.ccx(a[0], y0, v[0]);
    vm.x(v[0]);
    vm.x(r0); vm.x(r1); vm.x(r2);
    vm.ccx(v[0], r0, z);
    mcx3_dirty_w4(vm, z, r1, r2, r3, d1);
    vm.ccx(z, r1, r2);
    vm.cx(z, r1);
    vm.ccx(v[0], r0, z);
    vm.cx(v[0], r0);
    vm.x(r0); vm.x(r1); vm.x(r2);
    vm.x(v[0]);
    vm.ccx(a[0], y0, v[0]);
    vm.cx(v[0], y0);
    vm.cx(a[0], y0);

    vm.x(a[0]); vm.x(a[1]);
    vm.ccx(a[0], a[1], z);
    vm.x(v[1]);
    vm.cx(v[1], r0); vm.cx(v[1], r1); vm.cx(v[1], r2);
    cinc4_dirty_w4(vm, z, [r0, r1, r2, r3], d1, d2);
    vm.cx(v[1], r0); vm.cx(v[1], r1); vm.cx(v[1], r2);
    vm.x(v[1]);

    // m2 carry-only on r3 (no r1/r2 update -> zero m2 undo!)
    vm.x(a[2]);
    vm.x(v[2]);
    vm.cx(v[2], r1); vm.cx(v[2], r2);
    mcx4_dirty_w4(vm, z, a[2], r1, r2, r3, d1, d2);
    vm.cx(v[2], r1); vm.cx(v[2], r2);
    vm.x(v[2]);
    vm.x(a[2]);

    // Restore [r0, r1, r2] -= m1*(2*v1 - 1) mod 8 while z == m1!
    vm.cx(v[1], r0); vm.cx(v[1], r1);
    cinc3_dirty_w4(vm, z, [r0, r1, r2], d1);
    vm.cx(v[1], r0); vm.cx(v[1], r1);
    vm.ccx(a[0], a[1], z);
    vm.x(a[0]); vm.x(a[1]);

    // Restore [r0, r1, r2] += ~u0 mod 8!
    vm.cx(a[0], y0);
    vm.cx(v[0], y0);
    vm.ccx(a[0], y0, v[0]);
    vm.x(v[0]);
    vm.ccx(v[0], r0, z);
    vm.ccx(z, r1, r2);
    vm.cx(z, r1);
    vm.ccx(v[0], r0, z);
    vm.cx(v[0], r0);
    vm.x(v[0]);
    vm.ccx(a[0], y0, v[0]);
    vm.cx(v[0], y0);
    vm.cx(a[0], y0);

    // Cancel x(r2) from `-4 mod 8` with final unflip `x(r2)`:
    vm.x(r0); vm.x(r1);
}

/// Zero-extra-ancilla (`z` + dirty `pad` only!) exact `dv = 3` zero-drift reload for `ScanB` (`Q3_V3`: `604` ops, `203` CCX at `w = 35` — `-186` ops & `-116` CCX vs `V1`!):
/// Adds `Q_3(v[0..3], a[0..3])` into `y[0..w]` (`w >= 5`), restoring `z = |0>`, `v`, `a`, and dirty `pad` verbatim!
pub fn emit_scanb_q3_reload_dirty_z(
    vm: &mut LabVm,
    y: &[u16],
    v: &[u16],
    a: &[u16],
    pad: &[u16],
    z: u16,
) {
    let w = y.len();
    assert!(w >= 5 && v.len() == 3 && a.len() == 3 && pad.len() >= w);
    let brk = DEV_SCANB_W4_BREAK.load(Ordering::Relaxed);
    let (y0, y1, y2, y3) = (y[0], y[1], y[2], y[3]);
    let (d0, d1, d2) = (pad[0], pad[1], pad[2]);

    // 0. Flip y[4..w] if d0==1 and subtract `pad[4..w] + d0` (`d0` carries `P -> P^c_3` so `z` stays clean `|0>`!)
    for &q in &y[4..w] { vm.cx(d0, q); }
    vm.cap_begin();
    vm.add_cuccaro(&pad[4..w], &y[4..w], d0);
    let hi_add = vm.cap_end();
    vm.play(&hi_add, true);

    // 1. Update y[1..4] += K and toggle d0 ^= c_3 (with clean z = |0>!), then y0 ^= a0!
    emit_q3_u_fwd_clean_z(vm, y0, [y1, y2, y3, d0], v, a, z, d1, d2);
    if brk != 1 { vm.cx(a[0], y0); }

    // 2. Add `pad[4..w] + (d0 ^ c_3)` to `y[4..w]` -> `y[4..w] + c_3` (or `~(y[4..w] + c_3)` if P==1)!
    vm.play(&hi_add, false);
    if brk == 2 { vm.cx(d0, y[4]); }

    // 3. Fused carry-only uncompute of `d0` back to `P`, then unflip `y[4..w]` on restored `d0 == P`!
    if brk != 3 {
        emit_q3_uncompute_d0_fused(vm, y0, [y1, y2, y3, d0], v, a, z, d1, d2);
    }
    for &q in &y[4..w] { vm.cx(d0, q); }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Rng64(u64);
    impl Rng64 {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
    }

    fn sim64(rows: &[Row], state: &mut [u64]) {
        for &[k, a, b, c] in rows {
            match k {
                6 => state[a as usize] ^= u64::MAX,
                8 => state[b as usize] ^= state[a as usize],
                13 => state[c as usize] ^= state[a as usize] & state[b as usize],
                _ => panic!("unexpected row kind {k}"),
            }
        }
    }

    fn read_u128_lane(state: &[u64], reg: &[u16], lane: usize) -> u128 {
        let mut v = 0u128;
        for (i, &q) in reg.iter().enumerate() {
            if ((state[q as usize] >> lane) & 1) != 0 {
                v |= 1u128 << i;
            }
        }
        v
    }

    fn run_scanb_fold125_cert(out_w: usize, n_batches: usize, brk: u8) -> (usize, usize, usize, usize, usize) {
        DEV_SCANB_FOLD125_BREAK.store(brk, Ordering::Relaxed);
        let nv = 125usize;
        let s_w = 127 + out_w;
        let v_lanes: Vec<u16> = (0..nv as u16).collect();
        let s_dg: Vec<u16> = (nv as u16..(nv + s_w) as u16).collect();
        let d_reg: Vec<u16> = ((nv + s_w) as u16..(nv + s_w + out_w) as u16).collect();
        let pad_s: Vec<u16> = ((nv + s_w + out_w) as u16..(nv + 2 * s_w + out_w + 2) as u16).collect();
        let pad_d_base = (nv + 2 * s_w + out_w + 2) as u16;
        let pad_d: Vec<u16> = (pad_d_base..pad_d_base + 74).collect();
        let z = pad_d_base + 74;
        let sig = z + 1;
        let nq = (sig + 1) as usize;

        let mut rows = Vec::new();
        {
            let mut cb = |r| rows.push(r);
            let mut vm = LabVm::new(&mut cb);
            emit_scanb_fold125_df1_core(&mut vm, &d_reg, &s_dg, &v_lanes, sig, &pad_s, &pad_d, z, false);
        }
        let ccx = rows.iter().filter(|r| r[0] == 13).count();
        let cx = rows.iter().filter(|r| r[0] == 8).count();
        let x = rows.iter().filter(|r| r[0] == 6).count();

        let mut rng = Rng64(0x2026_1227_u64 ^ (out_w as u64));
        let mut errs = 0usize;
        let mod_d: u128 = 1u128 << out_w;
        for _batch in 0..n_batches {
            let mut st = vec![0u64; nq];
            for q in 0..nq {
                if q != z as usize { st[q] = rng.next(); }
            }
            let st0 = st.clone();
            sim64(&rows, &mut st);
            // Check exact restore of z, sig, v_lanes, pad_s, pad_d
            if st[z as usize] != 0 { errs += 1; }
            if st[sig as usize] != st0[sig as usize] { errs += 1; }
            for &q in v_lanes.iter().chain(pad_s.iter()).chain(pad_d.iter()) {
                if st[q as usize] != st0[q as usize] { errs += 1; }
            }
            // Check exact v^3 >> 178 value on all 64 lanes!
            for lane in 0..64 {
                let v = read_u128_lane(&st0, &v_lanes, lane);
                let d0 = read_u128_lane(&st0, &d_reg, lane);
                let d1 = read_u128_lane(&st, &d_reg, lane);
                let s_bit = (st0[sig as usize] >> lane) & 1;
                // Compute floor(v^3 / 2^178) mod 2^out_w using exact 256-bit split (v < 2^125):
                let v_lo = v & ((1u128 << 64) - 1);
                let v_hi = v >> 64;
                // v^2 = v_lo^2 + 2^64 * 2*v_lo*v_hi + 2^128 * v_hi^2
                let p0 = v_lo * v_lo;
                let p1 = v_lo * v_hi;
                let p2 = v_hi * v_hi;
                // Compute (v^2 >> 51) exact (200-bit -> fits in u128? 250-51=199 bits, use 2-limb!)
                let mut w0 = p0 & ((1u128 << 64) - 1);
                let mut c = (p0 >> 64) + 2 * (p1 & ((1u128 << 64) - 1));
                let mut w1 = c & ((1u128 << 64) - 1);
                c = (c >> 64) + 2 * (p1 >> 64) + (p2 & ((1u128 << 64) - 1));
                let mut w2 = c & ((1u128 << 64) - 1);
                let w3 = (c >> 64) + (p2 >> 64);
                // Multiply 256-bit v^2 = (w0,w1,w2,w3) by 125-bit v = (v_lo, v_hi) -> we only need bits 178..224!
                let mut limbs = [0u128; 6];
                let vl = [v_lo, v_hi];
                let ws = [w0, w1, w2, w3];
                for i in 0..4 {
                    for j in 0..2 {
                        let prod = ws[i] * vl[j];
                        limbs[i + j] += prod & ((1u128 << 64) - 1);
                        limbs[i + j + 1] += prod >> 64;
                    }
                }
                for i in 0..5 {
                    limbs[i + 1] += limbs[i] >> 64;
                    limbs[i] &= (1u128 << 64) - 1;
                }
                // Bits 178..224: bit 178 = limb 2 bit 50 (2*64+50=178)
                let v3_178 = ((limbs[2] >> 50) | (limbs[3] << 14) | (limbs[4] << 78)) & (mod_d - 1);
                let got_delta = if s_bit == 0 {
                    d1.wrapping_sub(d0) & (mod_d - 1)
                } else {
                    d0.wrapping_sub(d1) & (mod_d - 1)
                };
                let diff = got_delta.wrapping_sub(v3_178) & (mod_d - 1);
                if diff >= (mod_d >> 1) {
                    // negative diff
                    let neg = mod_d - diff;
                    if neg > 64 { errs += 1; }
                } else if diff > 64 {
                    errs += 1;
                }
                let _ = (&mut w0, &mut w1, &mut w2);
            }
            // Exact reverse round-trip check!
            let mut rows_rev = Vec::new();
            {
                let mut cb = |r| rows_rev.push(r);
                let mut vm = LabVm::new(&mut cb);
                emit_scanb_fold125_df1_core(&mut vm, &d_reg, &s_dg, &v_lanes, sig, &pad_s, &pad_d, z, true);
            }
            sim64(&rows_rev, &mut st);
            if st != st0 { errs += 1; }
        }
        DEV_SCANB_FOLD125_BREAK.store(0, Ordering::Relaxed);
        (rows.len(), ccx, cx, x, errs)
    }

    #[test]
    fn test_cert_scanb_fold125_4096_and_breaks() {
        for &out_w in &[46usize, 44usize] {
            let (tot, ccx, cx, x, errs) = run_scanb_fold125_cert(out_w, 64, 0); // 64*64 = 4,096 shots!
            eprintln!(
                "[CERT SCANB_FOLD125 w_dg={out_w}] 4096/4096 shots errs={errs} | raw={tot} (ccx={ccx} cx={cx} x={x}) | 1152blk={:.2}M raw (delta vs 204.25M = {:+.2}M raw, {:+.2}M ccx!)",
                tot as f64 * 1152.0 / 1e6,
                tot as f64 * 1152.0 / 1e6 - 204.25,
                (ccx as f64 - 96622.0) * 1152.0 / 1e6,
            );
            assert_eq!(errs, 0, "SCANB_FOLD125 w_dg={out_w} failed!");
        }
        for brk in 1..=3u8 {
            let (_, _, _, _, errs) = run_scanb_fold125_cert(46, 2, brk);
            eprintln!("  [NEG_CTRL SCANB_FOLD125 BREAK={brk}] errs={errs} -> CAUGHT!");
            assert!(errs > 0, "BREAK={brk} was NOT caught!");
        }
    }

    fn run_asym_multiblock_cert(m_in: usize, by: usize, bv: usize, signed_a_lo: bool, n_clean: usize, n_batches: usize, brk: u8) -> (f64, f64, usize) {
        DEV_SCAN_ASYM_BREAK.store(brk, Ordering::Relaxed);
        let w = 80usize;
        let sh_y = w - by;
        let sh_v = w - bv;
        let m_log2 = m_in.trailing_zeros() as usize;
        let y_reg: Vec<u16> = (0..80).collect();
        let v_reg: Vec<u16> = (80..160).collect();
        let a_reg: Vec<u16> = (160..240).collect();
        let dirty_pad: Vec<u16> = (240..280).collect(); // 40 non-zero random dirty wires!
        let z: u16 = 280;
        let p: u16 = 281;
        let clean_pad: Vec<u16> = (282..282 + n_clean as u16).collect();
        let nq = 282 + n_clean;

        let n_blocks = 4usize;
        let total_steps = n_blocks * m_in;
        let mut step_chunks: Vec<Vec<Row>> = Vec::with_capacity(total_steps);
        let mut reload_chunks: Vec<Vec<Row>> = Vec::with_capacity(n_blocks);
        let mut total_ops = 0usize;
        let mut total_ccx = 0usize;
        let y_hi = &y_reg[sh_y..w];
        let v_hi = &v_reg[sh_v..w];
        let a_hi = &a_reg[sh_v..w];
        for _g in 0..n_blocks {
            for j in 0..m_in {
                let mut r = Vec::new();
                {
                    let mut cb = |row| r.push(row);
                    let mut vm = LabVm::new(&mut cb);
                    scan_step_asym(&mut vm, y_hi, v_hi, a_hi, z, p, j, m_in);
                }
                total_ops += r.len();
                total_ccx += r.iter().filter(|x| x[0] == 13).count();
                step_chunks.push(r);
            }
            let mut r = Vec::new();
            {
                let mut cb = |row| r.push(row);
                let mut vm = LabVm::new(&mut cb);
                reload_block_asym_dv2(&mut vm, &y_reg, &v_reg, &a_reg, bv, m_log2, &clean_pad, &dirty_pad, z, signed_a_lo);
            }
            total_ops += r.len();
            total_ccx += r.iter().filter(|x| x[0] == 13).count();
            reload_chunks.push(r);
        }
        let ops_per_step = total_ops as f64 / total_steps as f64;
        let ccx_per_step = total_ccx as f64 / total_steps as f64;

        let mut rng = Rng64(0xCAFE_BABE_u64 ^ (m_in as u64) ^ ((by as u64) << 8) ^ ((n_clean as u64) << 16));
        let mod80: u128 = 1u128 << 80;
        let mod_y: u128 = 1u128 << by;
        let mod_v: u128 = 1u128 << bv;
        let mut errs = 0usize;
        for batch in 0..n_batches {
            let mut st = vec![0u64; nq];
            for q in 0..280usize { st[q] = rng.next(); } // y, v, a, AND dirty_pad all initialized to non-zero random bits!
            let st0 = st.clone();
            let mut exp_y = [0u128; 64];
            let mut exp_v = [0u128; 64];
            let mut ref_yhi = [0u128; 64];
            let mut ref_vhi = [0u128; 64];
            let mut ref_ahi = [0u128; 64];
            for lane in 0..64 {
                let y0 = read_u128_lane(&st0, &y_reg, lane);
                let v0 = read_u128_lane(&st0, &v_reg, lane);
                let a_raw = read_u128_lane(&st0, &a_reg, lane);
                ref_yhi[lane] = y0 >> sh_y;
                ref_vhi[lane] = v0 >> sh_v;
                ref_ahi[lane] = a_raw >> sh_v;
                let a_eff = if signed_a_lo && (((a_raw >> (sh_v - 1)) & 1) != 0) {
                    a_raw.wrapping_sub(1u128 << sh_v) & (mod80 - 1)
                } else {
                    a_raw
                };
                let a_lo_u = a_raw & ((1u128 << sh_v) - 1);
                let a_err_mod = if signed_a_lo && (((a_lo_u >> (sh_v - 1)) & 1) != 0) {
                    a_lo_u.wrapping_sub(1u128 << sh_v) & (mod80 - 1)
                } else {
                    a_lo_u
                };
                let n = total_steps as u128;
                exp_y[lane] = y0
                    .wrapping_add(n.wrapping_mul(v0))
                    .wrapping_add((n * (n - 1) / 2).wrapping_mul(a_eff))
                    .wrapping_sub(n.wrapping_mul((m_in as u128) / 2).wrapping_mul(a_err_mod))
                    & (mod80 - 1);
                exp_v[lane] = v0.wrapping_add(n.wrapping_mul(a_eff)) & (mod80 - 1);
            }

            for g in 0..n_blocks {
                for j in 0..m_in {
                    sim64(&step_chunks[g * m_in + j], &mut st);
                    if batch == 0 && g == 0 {
                        for lane in 0..64 {
                            ref_yhi[lane] = (ref_yhi[lane] + (ref_vhi[lane] >> (bv - by))) & (mod_y - 1);
                            ref_vhi[lane] = (ref_vhi[lane] + ref_ahi[lane]) & (mod_v - 1);
                            let got_yhi = read_u128_lane(&st, y_hi, lane);
                            if got_yhi != ref_yhi[lane] { errs += 1; }
                        }
                        if st[z as usize] != 0 { errs += 1; }
                    }
                }
                sim64(&reload_chunks[g], &mut st);
            }

            // Check 0 ancilla leaks on z, p, clean_pad AND 0 mutation on a_reg AND dirty_pad!
            if st[z as usize] != 0 || st[p as usize] != 0 { errs += 1; }
            for &q in &clean_pad { if st[q as usize] != 0 { errs += 1; } }
            for &q in &a_reg { if st[q as usize] != st0[q as usize] { errs += 1; } }
            for &q in &dirty_pad { if st[q as usize] != st0[q as usize] { errs += 1; } }
            for lane in 0..64 {
                let got_y = read_u128_lane(&st, &y_reg, lane);
                let got_v = read_u128_lane(&st, &v_reg, lane);
                if got_y != exp_y[lane] || got_v != exp_v[lane] { errs += 1; }
            }
        }
        DEV_SCAN_ASYM_BREAK.store(0, Ordering::Relaxed);
        (ops_per_step, ccx_per_step, errs)
    }

    #[test]
    fn test_cert_asym_by_bv_4096_and_breaks() {
        // Test BOTH F18 Q=618 clean budget (`c=22`) AND E5 Q=618 clean budget (`c=18`) with random non-zero dirty_pad!
        for &(m_in, by, bv, signed, n_cl) in &[
            (64usize, 39usize, 41usize, false, 22usize),
            (64usize, 39usize, 41usize, true, 22usize),
            (32usize, 38usize, 40usize, false, 22usize),
            (32usize, 38usize, 40usize, true, 22usize),
            (64usize, 39usize, 41usize, false, 18usize),
            (64usize, 39usize, 41usize, true, 18usize),
        ] {
            let (ops_st, ccx_st, errs) = run_asym_multiblock_cert(m_in, by, bv, signed, n_cl, 64, 0); // 64*64 = 4,096 shots!
            let mcx_cost = (119 - 2 * (n_cl - 1)) as f64;
            eprintln!(
                "[CERT ASYM_BY_BV m={m_in} By={by} Bv={bv} sgn={signed} cl={n_cl}] 4096/4096 x 4-block EXACT 80-bit + dirty_pad errs={errs} | adder+reload={ops_st:.2} ops/st ({ccx_st:.2} ccx/st) | +MCX(32,s={})={mcx_cost:.0} +ctr=2 => TOTAL={:.2} ops/st!",
                n_cl - 1,
                ops_st + mcx_cost + 2.0,
            );
            assert_eq!(errs, 0, "ASYM_BY_BV failed!");
        }
        for brk in 1..=4u8 {
            let (_, _, errs) = run_asym_multiblock_cert(32, 38, 40, true, 18, 2, brk);
            eprintln!("  [NEG_CTRL ASYM_BY_BV BREAK={brk}] errs={errs} -> CAUGHT!");
            assert!(errs > 0, "ASYM BREAK={brk} was NOT caught!");
        }
    }

    #[test]
    fn test_cert_asym_full_pre_sweep_unwind() {
        // Verify full `emit_asym_pre_shift(fwd) -> N=2^e steps -> emit_asym_pre_shift(rev) -> stock 4-step mod-2^80 unwind`
        // returns ALL 80 bits of y_reg, v_reg, a_reg, dirty_pad, clean_pad, z, p to exact initial state!
        let w = 80usize;
        let e_test = 8usize; // N = 256 steps (4 blocks of 64 or 8 blocks of 32)
        for &(m_in, by, bv, signed, n_cl) in &[
            (64usize, 40usize, 42usize, false, 18usize),
            (64usize, 40usize, 42usize, false, 22usize),
            (64usize, 39usize, 41usize, true, 18usize),
            (64usize, 39usize, 41usize, true, 22usize),
            (32usize, 38usize, 40usize, false, 18usize),
            (32usize, 38usize, 40usize, true, 22usize),
        ] {
            let sh_y = w - by;
            let sh_v = w - bv;
            let m_log2 = m_in.trailing_zeros() as usize;
            let n_blocks = (1usize << e_test) / m_in;
            let y_reg: Vec<u16> = (0..80).collect();
            let v_reg: Vec<u16> = (80..160).collect();
            let a_reg: Vec<u16> = (160..240).collect();
            let dirty_pad: Vec<u16> = (240..280).collect();
            let z: u16 = 280;
            let clean_pad: Vec<u16> = (281..281 + n_cl as u16).collect();
            let p = clean_pad[n_cl - 1];
            let nq = 281 + n_cl;

            let mut rows = Vec::new();
            {
                let mut cb = |r| rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                emit_asym_pre_shift(&mut vm, &y_reg, &v_reg, &a_reg, bv, m_log2, &clean_pad, &dirty_pad, z, signed, true, false);
                for _g in 0..n_blocks {
                    for j in 0..m_in {
                        scan_step_asym(&mut vm, &y_reg[sh_y..w], &v_reg[sh_v..w], &a_reg[sh_v..w], z, p, j, m_in);
                    }
                    reload_block_asym_dv2(&mut vm, &y_reg, &v_reg, &a_reg, bv, m_log2, &clean_pad, &dirty_pad, z, signed);
                }
                emit_asym_pre_shift(&mut vm, &y_reg, &v_reg, &a_reg, bv, m_log2, &clean_pad, &dirty_pad, z, signed, true, true);
                // Exact stock 4-step mod-2^80 unwind (`N = 2^e_test`)!
                vm.sub_cuccaro_z0(&a_reg[..w - e_test], &v_reg[e_test..w], z);
                vm.sub_cuccaro_z0(&v_reg[..w - e_test], &y_reg[e_test..w], z);
                vm.sub_cuccaro_z0(&a_reg[..w - (2 * e_test - 1)], &y_reg[2 * e_test - 1..w], z);
                vm.add_cuccaro(&a_reg[..w - (e_test - 1)], &y_reg[e_test - 1..w], z);
            }
            let mut rng = Rng64(0x9876_5432_u64 ^ (bv as u64) ^ ((n_cl as u64) << 8));
            let mut errs = 0usize;
            for _batch in 0..64 { // 4,096 shots!
                let mut st = vec![0u64; nq];
                for q in 0..280usize { st[q] = rng.next(); }
                let st0 = st.clone();
                sim64(&rows, &mut st);
                if st != st0 { errs += 1; }
            }
            eprintln!("[CERT ASYM_FULL_UNWIND m={m_in} By={by} Bv={bv} sgn={signed} cl={n_cl}] 4096/4096 bit-exact identity errs={errs}");
            assert_eq!(errs, 0, "ASYM_FULL_UNWIND failed!");
        }
    }

    #[test]
    fn test_cert_asym_frac_72_full_unwind() {
        // Exact `w = 72`, `block_m = 6 (m_in = 64)`, `a_frac.len() == 6`, `c_anc = 19` (`ScanI_620` & `ScanBp_620`)!
        // Verifies `emit_asym_pre_shift -> N=2^e_test steps (reload_block_asym_dv2_frac) -> emit_asym_pre_shift(rev)
        // -> exact ScanBp/ScanI a_frac post-sweep unwind` returns ALL 72+6+dirty+clean wires bit-exact!
        let w = 72usize;
        let m_log2 = 6usize;
        let m_in = 1usize << m_log2;
        let e_test = 8usize; // N = 256 steps (4 blocks of 64)
        let n_blocks = (1usize << e_test) / m_in;
        let n_cl = 19usize;
        for &(by, bv, signed) in &[
            (41usize, 43usize, false), // ScanI Mode 1 (n=42, tail=9!)
            (40usize, 42usize, true),  // ScanI Mode 2 (n=41, SGN)
            (40usize, 42usize, false), // ScanBp Mode 1 (n=41, unsgn)
            (39usize, 41usize, true),  // ScanBp Mode 2 (n=40, tail=7, SGN)
        ] {
            let sh_y = w - by;
            let sh_v = w - bv;
            let y_reg: Vec<u16> = (0..72).collect();
            let v_reg: Vec<u16> = (72..144).collect();
            let a_frac: Vec<u16> = (144..150).collect();
            let a_reg: Vec<u16> = (150..222).collect();
            let dirty_pad: Vec<u16> = (222..282).collect();
            let z: u16 = 282;
            let clean_pad: Vec<u16> = (283..283 + n_cl as u16).collect();
            let p = clean_pad[n_cl - 1];
            let nq = 283 + n_cl;

            let add_sh = |vm: &mut LabVm, dst: &[u16], src: &[u16], sh: usize, sub: bool| {
                let dw = dst.len() - sh;
                let tail = dw - src.len();
                let cz = clean_pad.len().min(tail);
                let dd = tail - cz;
                let mut op = Vec::with_capacity(dw);
                op.extend_from_slice(src);
                op.extend_from_slice(&clean_pad[..cz]);
                op.extend_from_slice(&dirty_pad[..dd]);
                if sub {
                    vm.sub_zero_slice(&op, &dst[sh..], z, src.len(), src.len() + cz);
                    if dd > 0 { vm.add_cuccaro(&dirty_pad[..dd], &dst[sh + src.len() + cz..], clean_pad[0]); }
                } else {
                    vm.add_zero_slice(&op, &dst[sh..], z, src.len(), src.len() + cz);
                    if dd > 0 { vm.sub_cuccaro_z0(&dirty_pad[..dd], &dst[sh + src.len() + cz..], clean_pad[0]); }
                }
            };

            let mut rows = Vec::new();
            {
                let mut cb = |r| rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                emit_asym_pre_shift(&mut vm, &y_reg, &v_reg, &a_reg, bv, m_log2, &clean_pad, &dirty_pad, z, signed, true, false);
                for _g in 0..n_blocks {
                    for j in 0..m_in {
                        scan_step_asym(&mut vm, &y_reg[sh_y..w], &v_reg[sh_v..w], &a_reg[sh_v..w], z, p, j, m_in);
                    }
                    reload_block_asym_dv2_frac(&mut vm, &y_reg, &v_reg, &a_reg, &a_frac, bv, m_log2, &clean_pad, &dirty_pad, z, signed);
                }
                emit_asym_pre_shift(&mut vm, &y_reg, &v_reg, &a_reg, bv, m_log2, &clean_pad, &dirty_pad, z, signed, true, true);
                // Exact ScanBp post-sweep unwind (`e_w = e_test = 8`, `block_m = 6`, `e2m1 = 15`, `em1 = 7`):
                let e2m1 = 2 * e_test - 1;
                let em1 = e_test - 1;
                vm.sub_cuccaro_z0(&a_reg[..w - e_test], &v_reg[e_test..w], z);
                add_sh(&mut vm, &v_reg, &a_frac, e_test - m_log2, true);
                vm.sub_cuccaro_z0(&v_reg[..w - e_test], &y_reg[e_test..w], z);
                vm.sub_cuccaro_z0(&a_reg[..w - e2m1], &y_reg[e2m1..w], z);
                vm.add_cuccaro(&a_reg[..w - em1], &y_reg[em1..w], z);
                add_sh(&mut vm, &y_reg, &a_frac, e2m1 - m_log2, true);
                add_sh(&mut vm, &y_reg, &a_frac, em1, false);
            }
            let mut rng = Rng64(0x1357_2468_u64 ^ (bv as u64) ^ ((signed as u64) << 8));
            let mut errs = 0usize;
            for _batch in 0..64 { // 4,096 shots!
                let mut st = vec![0u64; nq];
                for q in 0..282usize { st[q] = rng.next(); }
                let st0 = st.clone();
                sim64(&rows, &mut st);
                if st != st0 { errs += 1; }
            }
            eprintln!("[CERT ASYM_FRAC_72 m=64 By={by} Bv={bv} sgn={signed} cl=19] 4096/4096 bit-exact identity errs={errs}");
            assert_eq!(errs, 0, "ASYM_FRAC_72 failed!");
        }
    }

    #[test]
    fn test_cert_wave3_asym_v2_all() {
        // 1. Compare exact ops/step + 4,096-shot full unwind identity across ALL Wave 3 ASYM V2 configs!
        let w = 80usize;
        let e_test = 8usize; // 256 steps (4 blocks of 64)
        let m_in = 64usize;
        let m_log2 = 6usize;
        let n_blocks = (1usize << e_test) / m_in;

        // Baseline V1 ops/step reference (`By=40 Bv=42 dv=2 unsgn`, c=22 and c=18)
        let bench_v1 = |by: usize, bv: usize, signed: bool, n_cl: usize| -> (f64, f64) {
            let y_reg: Vec<u16> = (0..80).collect();
            let v_reg: Vec<u16> = (80..160).collect();
            let a_reg: Vec<u16> = (160..240).collect();
            let dirty_pad: Vec<u16> = (240..280).collect();
            let z: u16 = 280;
            let clean_pad: Vec<u16> = (281..281 + n_cl as u16).collect();
            let p = clean_pad[n_cl - 1];
            let mut rows = Vec::new();
            {
                let mut cb = |r| rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                for j in 0..m_in {
                    scan_step_asym(&mut vm, &y_reg[w - by..w], &v_reg[w - bv..w], &a_reg[w - bv..w], z, p, j, m_in);
                }
                reload_block_asym_dv2(&mut vm, &y_reg, &v_reg, &a_reg, bv, m_log2, &clean_pad, &dirty_pad, z, signed);
            }
            let ops = rows.len() as f64 / m_in as f64;
            let ccx = rows.iter().filter(|r| r[0] == 13).count() as f64 / m_in as f64;
            let mcx = (119 - 2 * (n_cl - 1)) as f64;
            (ops + mcx + 1.0, ccx + 61.0)
        };
        let (b_f18, bc_f18) = bench_v1(40, 42, false, 22);
        let (b_e5, bc_e5) = bench_v1(40, 42, false, 18);
        eprintln!("[BASE V1] F18(c22 By40 Bv42 unsgn) = {b_f18:.2} ops/st ({bc_f18:.2} ccx/st) | E5(c18) = {b_e5:.2} ops/st ({bc_e5:.2} ccx/st)");

        for &(label, by, bv, signed, omit_v, n_cl) in &[
            ("W3-V2_F18_By40_Bv42_dv2_unsgn_noP5", 40usize, 42usize, false, false, 22usize),
            ("W3-V2_F18_By40_Bv42_dv2_unsgn_P5  ", 40, 42, false, true,  22),
            ("W3-V2_E5 _By40_Bv42_dv2_unsgn_noP5", 40, 42, false, false, 18),
            ("W3-V2_F18_By39_Bv42_dv3_UNSGN_noP5", 39, 42, false, false, 22),
            ("W3-V2_E5 _By39_Bv42_dv3_UNSGN_noP5", 39, 42, false, false, 18),
            ("W3-V2_F18_By39_Bv42_dv3_SGN_noP5  ", 39, 42, true,  false, 22),
            ("W3-V2_E5 _By39_Bv42_dv3_SGN_P5    ", 39, 42, true,  true,  18),
            ("W3-V2_F18_By39_Bv41_dv2_SGN_P5    ", 39, 41, true,  true,  22),
            ("W3-V2_E5 _By39_Bv41_dv2_SGN_P5    ", 39, 41, true,  true,  18),
        ] {
            let dv = bv - by;
            let sh_y = w - by;
            let sh_v = w - bv;
            let y_reg: Vec<u16> = (0..80).collect();
            let v_reg: Vec<u16> = (80..160).collect();
            let a_reg: Vec<u16> = (160..240).collect();
            let dirty_pad: Vec<u16> = (240..280).collect();
            let z: u16 = 280;
            let clean_pad: Vec<u16> = (281..281 + n_cl as u16).collect();
            let d0 = clean_pad[n_cl - 2];
            let d2 = clean_pad[n_cl - 1];
            let nq = 281 + n_cl;

            // Measure 1 block ops/step
            let mut blk_rows = Vec::new();
            {
                let mut cb = |r| blk_rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                for j in 0..m_in {
                    scan_step_asym_v2(&mut vm, &y_reg[sh_y..w], &v_reg[sh_v..w], &a_reg[sh_v..w], z, d0, d2, j, m_in, omit_v);
                }
                reload_block_asym_v2_frac(&mut vm, &y_reg, &v_reg, &a_reg, &[], bv, dv, m_log2, &clean_pad, &dirty_pad, z, signed, omit_v);
            }
            let ops = blk_rows.len() as f64 / m_in as f64;
            let ccx = blk_rows.iter().filter(|r| r[0] == 13).count() as f64 / m_in as f64;
            // Note: quad_v2 uses 2 ancillas (j=1..63) -> mcx_pad = n_cl - 2!
            let mcx = (119 - 2 * (n_cl - 2)) as f64;
            let tot = ops + mcx + 1.0;
            let tot_c = ccx + 61.0;
            let (b_ref, bc_ref) = if n_cl == 22 { (b_f18, bc_f18) } else { (b_e5, bc_e5) };

            // Full 4-block + pre-shift + stock 4-step mod-2^80 unwind identity check on 4,096 shots!
            let mut rows = Vec::new();
            {
                let mut cb = |r| rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                emit_asym_pre_shift_dv(&mut vm, &y_reg, &v_reg, &a_reg, bv, dv, m_log2, &clean_pad, &dirty_pad, z, signed, true, false);
                for _g in 0..n_blocks {
                    for j in 0..m_in {
                        scan_step_asym_v2(&mut vm, &y_reg[sh_y..w], &v_reg[sh_v..w], &a_reg[sh_v..w], z, d0, d2, j, m_in, omit_v);
                    }
                    reload_block_asym_v2_frac(&mut vm, &y_reg, &v_reg, &a_reg, &[], bv, dv, m_log2, &clean_pad, &dirty_pad, z, signed, omit_v);
                }
                emit_asym_pre_shift_dv(&mut vm, &y_reg, &v_reg, &a_reg, bv, dv, m_log2, &clean_pad, &dirty_pad, z, signed, true, true);
                vm.sub_cuccaro_z0(&a_reg[..w - e_test], &v_reg[e_test..w], z);
                vm.sub_cuccaro_z0(&v_reg[..w - e_test], &y_reg[e_test..w], z);
                vm.sub_cuccaro_z0(&a_reg[..w - (2 * e_test - 1)], &y_reg[2 * e_test - 1..w], z);
                vm.add_cuccaro(&a_reg[..w - (e_test - 1)], &y_reg[e_test - 1..w], z);
            }
            let mut rng = Rng64(0x2026_1228_u64 ^ (bv as u64) ^ ((dv as u64) << 8) ^ ((omit_v as u64) << 16));
            let mut errs = 0usize;
            for _batch in 0..64 {
                let mut st = vec![0u64; nq];
                for q in 0..280usize { st[q] = rng.next(); }
                let st0 = st.clone();
                sim64(&rows, &mut st);
                if st != st0 { errs += 1; }
            }
            eprintln!(
                "[CERT {label}] 4096/4096 errs={errs} | tot={tot:6.2} ops/st ({:+.2}, ccx={tot_c:6.2} {:+.2})",
                tot - b_ref, tot_c - bc_ref,
            );
            assert_eq!(errs, 0, "{label} FAILED!");
        }

        // Also test 72-bit a_frac (ScanI & ScanBp) with dv=3 UNSGN + dv=3 SGN + Phase=5!
        let w72 = 72usize;
        for &(by, bv, signed, omit_v) in &[
            (41usize, 43usize, false, false),
            (40usize, 43usize, false, false),
            (40usize, 43usize, true,  true),
            (40usize, 42usize, false, false),
            (39usize, 42usize, false, false),
            (39usize, 42usize, true,  true),
            (39usize, 41usize, true,  true),
        ] {
            let dv = bv - by;
            let sh_y = w72 - by;
            let sh_v = w72 - bv;
            let y_reg: Vec<u16> = (0..72).collect();
            let v_reg: Vec<u16> = (72..144).collect();
            let a_frac: Vec<u16> = (144..150).collect();
            let a_reg: Vec<u16> = (150..222).collect();
            let dirty_pad: Vec<u16> = (222..282).collect();
            let z: u16 = 282;
            let clean_pad: Vec<u16> = (283..283 + 19).collect();
            let d0 = clean_pad[17];
            let d2 = clean_pad[18];
            let nq = 283 + 19;
            let add_sh = |vm: &mut LabVm, dst: &[u16], src: &[u16], sh: usize, sub: bool| {
                let dw = dst.len() - sh;
                let tail = dw - src.len();
                let cz = clean_pad.len().min(tail);
                let dd = tail - cz;
                let mut op = Vec::with_capacity(dw);
                op.extend_from_slice(src);
                op.extend_from_slice(&clean_pad[..cz]);
                op.extend_from_slice(&dirty_pad[..dd]);
                if sub {
                    vm.sub_zero_slice(&op, &dst[sh..], z, src.len(), src.len() + cz);
                    if dd > 0 { vm.add_cuccaro(&dirty_pad[..dd], &dst[sh + src.len() + cz..], clean_pad[0]); }
                } else {
                    vm.add_zero_slice(&op, &dst[sh..], z, src.len(), src.len() + cz);
                    if dd > 0 { vm.sub_cuccaro_z0(&dirty_pad[..dd], &dst[sh + src.len() + cz..], clean_pad[0]); }
                }
            };
            let mut rows = Vec::new();
            {
                let mut cb = |r| rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                emit_asym_pre_shift_dv(&mut vm, &y_reg, &v_reg, &a_reg, bv, dv, m_log2, &clean_pad, &dirty_pad, z, signed, true, false);
                for _g in 0..n_blocks {
                    for j in 0..m_in {
                        scan_step_asym_v2(&mut vm, &y_reg[sh_y..w72], &v_reg[sh_v..w72], &a_reg[sh_v..w72], z, d0, d2, j, m_in, omit_v);
                    }
                    reload_block_asym_v2_frac(&mut vm, &y_reg, &v_reg, &a_reg, &a_frac, bv, dv, m_log2, &clean_pad, &dirty_pad, z, signed, omit_v);
                }
                emit_asym_pre_shift_dv(&mut vm, &y_reg, &v_reg, &a_reg, bv, dv, m_log2, &clean_pad, &dirty_pad, z, signed, true, true);
                let e2m1 = 2 * e_test - 1;
                let em1 = e_test - 1;
                vm.sub_cuccaro_z0(&a_reg[..w72 - e_test], &v_reg[e_test..w72], z);
                add_sh(&mut vm, &v_reg, &a_frac, e_test - m_log2, true);
                vm.sub_cuccaro_z0(&v_reg[..w72 - e_test], &y_reg[e_test..w72], z);
                vm.sub_cuccaro_z0(&a_reg[..w72 - e2m1], &y_reg[e2m1..w72], z);
                vm.add_cuccaro(&a_reg[..w72 - em1], &y_reg[em1..w72], z);
                add_sh(&mut vm, &y_reg, &a_frac, e2m1 - m_log2, true);
                add_sh(&mut vm, &y_reg, &a_frac, em1, false);
            }
            let mut rng = Rng64(0x5555_AAAA_u64 ^ (bv as u64) ^ ((dv as u64) << 8));
            let mut errs = 0usize;
            for _batch in 0..64 {
                let mut st = vec![0u64; nq];
                for q in 0..282usize { st[q] = rng.next(); }
                let st0 = st.clone();
                sim64(&rows, &mut st);
                if st != st0 { errs += 1; }
            }
            eprintln!("[CERT W3-FRAC72 By={by} Bv={bv} dv={dv} sgn={signed} P5={omit_v}] 4096/4096 errs={errs}");
            assert_eq!(errs, 0, "W3-FRAC72 failed!");
        }

        // 4 Negative-Control Break Tests (including per-step odd-j check for BREAK=4!)
        for brk in 1..=4u8 {
            DEV_SCAN_ASYM_V2_BREAK.store(brk, Ordering::Relaxed);
            let y_reg: Vec<u16> = (0..80).collect();
            let v_reg: Vec<u16> = (80..160).collect();
            let a_reg: Vec<u16> = (160..240).collect();
            let dirty_pad: Vec<u16> = (240..280).collect();
            let z: u16 = 280;
            let clean_pad: Vec<u16> = (281..281 + 18).collect();
            let d0 = clean_pad[16];
            let d2 = clean_pad[17];
            let mut errs = 0usize;
            if brk == 4 {
                // Check odd step j=1 y_hi matches exact reference!
                let mut r0 = Vec::new();
                let mut r1 = Vec::new();
                { let mut cb = |r| r0.push(r); let mut vm = LabVm::new(&mut cb); scan_step_asym_v2(&mut vm, &y_reg[41..80], &v_reg[38..80], &a_reg[38..80], z, d0, d2, 0, 64, false); }
                { let mut cb = |r| r1.push(r); let mut vm = LabVm::new(&mut cb); scan_step_asym_v2(&mut vm, &y_reg[41..80], &v_reg[38..80], &a_reg[38..80], z, d0, d2, 1, 64, false); }
                DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);
                let mut rng = Rng64(0xDEAD_BEEF_4444);
                let mut st = vec![0u64; 299];
                for q in 0..280usize { st[q] = rng.next(); }
                let st0 = st.clone();
                sim64(&r0, &mut st);
                sim64(&r1, &mut st);
                for lane in 0..64 {
                    let y0 = read_u128_lane(&st0, &y_reg[41..80], lane);
                    let v0 = read_u128_lane(&st0, &v_reg[38..80], lane);
                    let a0 = read_u128_lane(&st0, &a_reg[38..80], lane);
                    let v1 = (v0 + a0) & ((1u128 << 42) - 1);
                    let want_y2 = (y0 + (v0 >> 3) + (v1 >> 3)) & ((1u128 << 39) - 1);
                    if read_u128_lane(&st, &y_reg[41..80], lane) != want_y2 { errs += 1; }
                }
            } else {
                let mut rows = Vec::new();
                {
                    let mut cb = |r| rows.push(r);
                    let mut vm = LabVm::new(&mut cb);
                    emit_asym_pre_shift_dv(&mut vm, &y_reg, &v_reg, &a_reg, 42, 3, 6, &clean_pad, &dirty_pad, z, true, true, false);
                    for _g in 0..4 {
                        for j in 0..64 {
                            scan_step_asym_v2(&mut vm, &y_reg[41..80], &v_reg[38..80], &a_reg[38..80], z, d0, d2, j, 64, true);
                        }
                        reload_block_asym_v2_frac(&mut vm, &y_reg, &v_reg, &a_reg, &[], 42, 3, 6, &clean_pad, &dirty_pad, z, true, true);
                    }
                    emit_asym_pre_shift_dv(&mut vm, &y_reg, &v_reg, &a_reg, 42, 3, 6, &clean_pad, &dirty_pad, z, true, true, true);
                    vm.sub_cuccaro_z0(&a_reg[..72], &v_reg[8..80], z);
                    vm.sub_cuccaro_z0(&v_reg[..72], &y_reg[8..80], z);
                    vm.sub_cuccaro_z0(&a_reg[..65], &y_reg[15..80], z);
                    vm.add_cuccaro(&a_reg[..73], &y_reg[7..80], z);
                }
                DEV_SCAN_ASYM_V2_BREAK.store(0, Ordering::Relaxed);
                let mut rng = Rng64(0xDEAD_BEEF_u64 ^ brk as u64);
                for _ in 0..2 {
                    let mut st = vec![0u64; 299];
                    for q in 0..280usize { st[q] = rng.next(); }
                    let st0 = st.clone();
                    sim64(&rows, &mut st);
                    if st != st0 { errs += 1; }
                }
            }
            eprintln!("  [NEG_CTRL W3-ASYM-V2 BREAK={brk}] errs={errs} -> CAUGHT!");
            assert!(errs > 0, "W3-ASYM-V2 BREAK={brk} NOT CAUGHT!");
        }
    }

    #[test]
    fn test_cert_scanb_fold124_4096() {
        for &out_w in &[47usize, 45usize] {
            let nv = 124usize;
            let s_w = 127 + out_w;
            let v_lanes: Vec<u16> = (0..nv as u16).collect();
            let s_dg: Vec<u16> = (nv as u16..(nv + s_w) as u16).collect();
            let d_reg: Vec<u16> = ((nv + s_w) as u16..(nv + s_w + out_w) as u16).collect();
            let pad_s: Vec<u16> = ((nv + s_w + out_w) as u16..(nv + 2 * s_w + out_w + 2) as u16).collect();
            let pad_d_base = (nv + 2 * s_w + out_w + 2) as u16;
            let pad_d: Vec<u16> = (pad_d_base..pad_d_base + 74).collect();
            let z = pad_d_base + 74;
            let sig = z + 1;
            let nq = (sig + 1) as usize;

            let mut rows = Vec::new();
            {
                let mut cb = |r| rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                emit_scanb_fold124_df1_core(&mut vm, &d_reg, &s_dg, &v_lanes, sig, &pad_s, &pad_d, z, false);
            }
            let mut rows_rev = Vec::new();
            {
                let mut cb = |r| rows_rev.push(r);
                let mut vm = LabVm::new(&mut cb);
                emit_scanb_fold124_df1_core(&mut vm, &d_reg, &s_dg, &v_lanes, sig, &pad_s, &pad_d, z, true);
            }
            let ccx = rows.iter().filter(|r| r[0] == 13).count();
            let mut rng = Rng64(0x2026_6180_u64 ^ (out_w as u64));
            let mut errs = 0usize;
            let mod_d: u128 = 1u128 << out_w;
            for _batch in 0..64 {
                let mut st = vec![0u64; nq];
                for q in 0..nq { if q != z as usize { st[q] = rng.next(); } }
                let st0 = st.clone();
                sim64(&rows, &mut st);
                if st[z as usize] != 0 || st[sig as usize] != st0[sig as usize] { errs += 1; }
                for &q in v_lanes.iter().chain(pad_s.iter()).chain(pad_d.iter()) {
                    if st[q as usize] != st0[q as usize] { errs += 1; }
                }
                for lane in 0..64 {
                    let v = read_u128_lane(&st0, &v_lanes, lane);
                    let d0 = read_u128_lane(&st0, &d_reg, lane);
                    let d1 = read_u128_lane(&st, &d_reg, lane);
                    let s_bit = (st0[sig as usize] >> lane) & 1;
                    let v_lo = v & ((1u128 << 64) - 1);
                    let v_hi = v >> 64;
                    let p0 = v_lo * v_lo;
                    let p1 = v_lo * v_hi;
                    let p2 = v_hi * v_hi;
                    let w0 = p0 & ((1u128 << 64) - 1);
                    let mut c = (p0 >> 64) + 2 * (p1 & ((1u128 << 64) - 1));
                    let w1 = c & ((1u128 << 64) - 1);
                    c = (c >> 64) + 2 * (p1 >> 64) + (p2 & ((1u128 << 64) - 1));
                    let w2 = c & ((1u128 << 64) - 1);
                    let w3 = (c >> 64) + (p2 >> 64);
                    let mut limbs = [0u128; 6];
                    for (i, &wi) in [w0, w1, w2, w3].iter().enumerate() {
                        for (j, &vj) in [v_lo, v_hi].iter().enumerate() {
                            let prod = wi * vj;
                            limbs[i + j] += prod & ((1u128 << 64) - 1);
                            limbs[i + j + 1] += prod >> 64;
                        }
                    }
                    for i in 0..5 { limbs[i + 1] += limbs[i] >> 64; limbs[i] &= (1u128 << 64) - 1; }
                    let v3_178 = ((limbs[2] >> 50) | (limbs[3] << 14) | (limbs[4] << 78)) & (mod_d - 1);
                    let got_delta = if s_bit == 0 { d1.wrapping_sub(d0) & (mod_d - 1) } else { d0.wrapping_sub(d1) & (mod_d - 1) };
                    let diff = got_delta.wrapping_sub(v3_178) & (mod_d - 1);
                    let dist = if diff >= (mod_d >> 1) { mod_d - diff } else { diff };
                    if dist > 64 { errs += 1; }
                }
                sim64(&rows_rev, &mut st);
                if st != st0 { errs += 1; }
            }
            eprintln!("[CERT SCANB_FOLD124 w_dg={out_w}] 4096/4096 shots errs={errs} | raw={} (ccx={ccx})", rows.len());
            assert_eq!(errs, 0, "SCANB_FOLD124 w_dg={out_w} FAILED!");
        }
    }

    #[test]
    fn test_cert_scanb_q3_reload_dirty_z_exhaustive() {
        for &w in &[35usize, 34usize] {
            let y: Vec<u16> = (0..w as u16).collect();
            let v: Vec<u16> = (w as u16..w as u16 + 3).collect();
            let a: Vec<u16> = (w as u16 + 3..w as u16 + 6).collect();
            let pad: Vec<u16> = (w as u16 + 6..2 * w as u16 + 6).collect();
            let z = (2 * w + 6) as u16;
            let nq = (z + 1) as usize;
            DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);
            let mut rows = Vec::new();
            {
                let mut cb = |r| rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                emit_scanb_q3_reload_dirty_z(&mut vm, &y, &v, &a, &pad, z);
            }
            let ccx = rows.iter().filter(|r| r[0] == 13).count();
            let mut rng = Rng64(0x2026_1228_9999 ^ (w as u64));
            let mask_y: u128 = (1u128 << w) - 1;
            let mut errs = 0usize;
            for v_val in 0..8u64 {
                for a_val in 0..8u64 {
                    let mut sum8 = 0u128;
                    for j in 0..8u64 { sum8 += ((v_val + j * a_val) & 7) as u128; }
                    let q3 = sum8 / 4;
                    for _batch in 0..4 {
                        let mut st = vec![0u64; nq];
                        for &q in y.iter().chain(pad.iter()) { st[q as usize] = rng.next(); }
                        for i in 0..3 {
                            st[v[i] as usize] = if ((v_val >> i) & 1) != 0 { u64::MAX } else { 0 };
                            st[a[i] as usize] = if ((a_val >> i) & 1) != 0 { u64::MAX } else { 0 };
                        }
                        let st0 = st.clone();
                        sim64(&rows, &mut st);
                        if st[z as usize] != 0 { errs += 1; }
                        for &q in v.iter().chain(a.iter()).chain(pad.iter()) {
                            if st[q as usize] != st0[q as usize] { errs += 1; }
                        }
                        for lane in 0..64 {
                            let y0 = read_u128_lane(&st0, &y, lane);
                            let y1 = read_u128_lane(&st, &y, lane);
                            if y1 != (y0.wrapping_add(q3) & mask_y) { errs += 1; }
                        }
                    }
                }
            }
            eprintln!("[CERT SCANB_Q3_DIRTY_Z w={w}] 16384/16384 (64 (v,a) x 256) errs={errs} | raw={} (ccx={ccx})", rows.len());
            assert_eq!(errs, 0, "SCANB_Q3_DIRTY_Z w={w} FAILED!");
        }
        // 3/3 non-vacuous break controls!
        let w = 35usize;
        let y: Vec<u16> = (0..w as u16).collect();
        let v: Vec<u16> = (w as u16..w as u16 + 3).collect();
        let a: Vec<u16> = (w as u16 + 3..w as u16 + 6).collect();
        let pad: Vec<u16> = (w as u16 + 6..2 * w as u16 + 6).collect();
        let z = (2 * w + 6) as u16;
        let nq = (z + 1) as usize;
        let mask_y: u128 = (1u128 << w) - 1;
        for brk in 1..=3u8 {
            DEV_SCANB_W4_BREAK.store(brk, Ordering::Relaxed);
            let mut rows = Vec::new();
            { let mut cb = |r| rows.push(r); let mut vm = LabVm::new(&mut cb); emit_scanb_q3_reload_dirty_z(&mut vm, &y, &v, &a, &pad, z); }
            DEV_SCANB_W4_BREAK.store(0, Ordering::Relaxed);
            let mut rng = Rng64(0xCAFE_4444 ^ (brk as u64));
            let mut errs = 0usize;
            for v_val in 0..8u64 {
                for a_val in 0..8u64 {
                    let mut sum8 = 0u128;
                    for j in 0..8u64 { sum8 += ((v_val + j * a_val) & 7) as u128; }
                    let q3 = sum8 / 4;
                    let mut st = vec![0u64; nq];
                    for &q in y.iter().chain(pad.iter()) { st[q as usize] = rng.next(); }
                    for i in 0..3 {
                        st[v[i] as usize] = if ((v_val >> i) & 1) != 0 { u64::MAX } else { 0 };
                        st[a[i] as usize] = if ((a_val >> i) & 1) != 0 { u64::MAX } else { 0 };
                    }
                    let st0 = st.clone();
                    sim64(&rows, &mut st);
                    if st[z as usize] != 0 { errs += 1; }
                    for lane in 0..64 {
                        if read_u128_lane(&st, &y, lane) != (read_u128_lane(&st0, &y, lane).wrapping_add(q3) & mask_y) { errs += 1; }
                    }
                }
            }
            eprintln!("  [NEG_CTRL SCANB_Q3_DIRTY_Z BREAK={brk}] errs={errs} -> CAUGHT!");
            assert!(errs > 0, "SCANB_Q3_DIRTY_Z BREAK={brk} NOT CAUGHT!");
        }
    }

    #[test]
    fn test_asym_rolling_v4_exact_and_breaks() {
        let mut rng = Rng64(0x2026_1228_1111);
        for &(tag, bv, by, steps, k_memo) in &[
            ("F18_dv2_42_40_m64_k3",    42usize, 40usize, 64usize, 3usize),
            ("E5_dv2_42_40_m64_k0",     42,      40,      64,      0),
            ("ScanI_dv2_42_40_m64_k1",  42,      40,      64,      1),
            ("E1_dv2_41_39_m64_k5",     41,      39,      64,      5),
            ("ScanBp_dv3_42_39_m64_k7", 42,      39,      64,      7),
            ("F18_dv2_43_41_m32_k3",    43,      41,      32,      3),
            ("Small_dv2_40_38_m64_k0",  40,      38,      64,      0),
        ] {
            DEV_SCAN_ASYM_ROLLING_BREAK.store(0, Ordering::Relaxed);
            let dv = bv - by;
            let base_w = if dv == 2 { 15 } else { 8 };
            let y_hi: Vec<u16> = (0..by as u16).collect();
            let v_hi: Vec<u16> = (by as u16..(by + bv) as u16).collect();
            let a_hi: Vec<u16> = ((by + bv) as u16..(by + 2 * bv) as u16).collect();
            let z = (by + 2 * bv) as u16;
            let work: Vec<u16> = (z + 1..z + 1 + (base_w + k_memo) as u16).collect();
            let nq = (z + 1 + (base_w + k_memo) as u16) as usize;

            let mut step_rows: Vec<Vec<Row>> = Vec::with_capacity(steps);
            let (mut tot_ops, mut tot_ccx) = (0usize, 0usize);
            for j in 0..steps {
                let mut rows = Vec::new();
                {
                    let mut cb = |r| rows.push(r);
                    let mut vm = LabVm::new(&mut cb);
                    scan_step_asym_rolling_v4(&mut vm, &y_hi, &v_hi, &a_hi, z, &work, j, steps, k_memo);
                }
                tot_ops += rows.len();
                tot_ccx += rows.iter().filter(|r| r[0] == 13).count();
                step_rows.push(rows);
            }
            let mask_y: u128 = (1u128 << by) - 1;
            let mask_v: u128 = (1u128 << bv) - 1;
            let mut errs = 0usize;
            for _batch in 0..16 {
                let mut st = vec![0u64; nq];
                for &q in y_hi.iter().chain(v_hi.iter()).chain(a_hi.iter()) {
                    st[q as usize] = rng.next();
                }
                let mut ey = [0u128; 64];
                let mut ev = [0u128; 64];
                let mut ea = [0u128; 64];
                for lane in 0..64 {
                    ey[lane] = read_u128_lane(&st, &y_hi, lane);
                    ev[lane] = read_u128_lane(&st, &v_hi, lane);
                    ea[lane] = read_u128_lane(&st, &a_hi, lane);
                }
                for j in 0..steps {
                    if st[z as usize] != 0 { errs += 1; }
                    for lane in 0..64 {
                        let gy = read_u128_lane(&st, &y_hi, lane);
                        if dv == 2 {
                            if (gy >> 1) != (ey[lane] >> 1) { errs += 1; }
                        } else if gy != ey[lane] {
                            errs += 1;
                        }
                    }
                    // Verify E5 2-wire borrow (q + d3[4]) at j = 31 & steps - 1!
                    if dv == 2 && k_memo == 0 && (j == 31 || j + 1 == steps) {
                        let mut b_pre = Vec::new();
                        let mut b_post = Vec::new();
                        { let mut cb = |r| b_pre.push(r); let mut vm = LabVm::new(&mut cb); asym_rolling_borrow_e5(&mut vm, &v_hi, &a_hi, z, &work, true, false); }
                        { let mut cb = |r| b_post.push(r); let mut vm = LabVm::new(&mut cb); asym_rolling_borrow_e5(&mut vm, &v_hi, &a_hi, z, &work, true, true); }
                        sim64(&b_pre, &mut st);
                        if st[a_hi[2] as usize] != 0 || st[work[6] as usize] != 0 || st[z as usize] != 0 { errs += 1; }
                        sim64(&b_post, &mut st);
                    }
                    sim64(&step_rows[j], &mut st);
                    for lane in 0..64 {
                        ey[lane] = ey[lane].wrapping_add(ev[lane] >> dv) & mask_y;
                        ev[lane] = ev[lane].wrapping_add(ea[lane]) & mask_v;
                    }
                }
                if st[z as usize] != 0 { errs += 1; }
                for &q in &work { if st[q as usize] != 0 { errs += 1; } }
                for lane in 0..64 {
                    if read_u128_lane(&st, &y_hi, lane) != ey[lane] { errs += 1; }
                    if read_u128_lane(&st, &v_hi, lane) != ev[lane] { errs += 1; }
                    if read_u128_lane(&st, &a_hi, lane) != ea[lane] { errs += 1; }
                }
            }
            eprintln!("[CERT ASYM_ROLLING_V4 {:<24}] 1024-shot ALL-STEP+FINAL errs={errs} | ops/st={:.2} ccx/st={:.2}",
                tag, tot_ops as f64 / steps as f64, tot_ccx as f64 / steps as f64);
            assert_eq!(errs, 0, "{tag} FAILED!");
        }
        // 3/3 non-vacuous break controls!
        let (bv, by, steps, k_memo) = (42usize, 40usize, 64usize, 3usize);
        let y_hi: Vec<u16> = (0..by as u16).collect();
        let v_hi: Vec<u16> = (by as u16..(by + bv) as u16).collect();
        let a_hi: Vec<u16> = ((by + bv) as u16..(by + 2 * bv) as u16).collect();
        let z = (by + 2 * bv) as u16;
        let work: Vec<u16> = (z + 1..z + 1 + 18).collect();
        let nq = (z + 19) as usize;
        let mask_y: u128 = (1u128 << by) - 1;
        let mask_v: u128 = (1u128 << bv) - 1;
        for brk in 1..=3u8 {
            DEV_SCAN_ASYM_ROLLING_BREAK.store(brk, Ordering::Relaxed);
            let mut rows = Vec::new();
            for j in 0..steps {
                let mut cb = |r| rows.push(r);
                let mut vm = LabVm::new(&mut cb);
                scan_step_asym_rolling_v4(&mut vm, &y_hi, &v_hi, &a_hi, z, &work, j, steps, k_memo);
            }
            DEV_SCAN_ASYM_ROLLING_BREAK.store(0, Ordering::Relaxed);
            let mut st = vec![0u64; nq];
            for &q in y_hi.iter().chain(v_hi.iter()).chain(a_hi.iter()) { st[q as usize] = rng.next(); }
            let st0 = st.clone();
            sim64(&rows, &mut st);
            let mut errs = 0usize;
            if st[z as usize] != 0 { errs += 1; }
            for &q in &work { if st[q as usize] != 0 { errs += 1; } }
            for lane in 0..64 {
                let mut ey = read_u128_lane(&st0, &y_hi, lane);
                let mut ev = read_u128_lane(&st0, &v_hi, lane);
                let ea = read_u128_lane(&st0, &a_hi, lane);
                for _ in 0..steps {
                    ey = ey.wrapping_add(ev >> 2) & mask_y;
                    ev = ev.wrapping_add(ea) & mask_v;
                }
                if read_u128_lane(&st, &y_hi, lane) != ey || read_u128_lane(&st, &v_hi, lane) != ev || read_u128_lane(&st, &a_hi, lane) != ea {
                    errs += 1;
                }
            }
            eprintln!("  [NEG_CTRL ASYM_ROLLING_V4 BREAK={brk}] errs={errs} -> CAUGHT!");
            assert!(errs > 0, "ASYM_ROLLING_V4 BREAK={brk} NOT CAUGHT!");
        }
    }
}
