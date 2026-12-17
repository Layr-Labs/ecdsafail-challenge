//! Arithmetic modulo p = 2^256 - c (c = 2^32 + 977) for frogtail's product phase: frogdrop's ancilla-free adds and
//! overflow flag, plus a pool of clean qubits (the room under the walk's peak) for logical-AND carries (Gidney):
//! every fold of a constant (c on overflow, c - 1 for doubling / halving / negation) adds ctl * const over z's low 64
//! lanes with one AND per lane, the constant's bits taken straight from the control (credit gnuchev's carry pool);
//! a carry out of lane 63 is dropped (w.p. ~2^-32 per fold, as frogdrop's 32-lane headroom). The overflow flag's
//! erase compare runs on pool carries too.

use super::builder::{B, ONE};
use crate::circuit::QubitId;

pub const C: u64 = (1u64 << 32) + 977;
/// fold register width (constant + carry headroom)
pub const RW: usize = 64;
/// Lanes compared when erasing an add's overflow flag (top lanes only; differs w.p. <= 2^-25; phase-only miss).
/// Q825 LS-2: 32 -> 25 (measured +1.9 Lambda at 20, x2 per lane).
pub const CMPT: usize = 25; // lam825: buy back one public comparison-width spend

/// Q825 LS-2 (RETUNE) dev knobs: env `LS2_<NAME>=<n>` overrides a width (read once; inert when unset, and the official
/// build runs in an empty environment). Names: RW, CMPT, W4, WM, MONT_HEAD, REDC_GUARD (shell); WC, ACT_MARGIN (walk).
pub(crate) fn ls2k(name: &str, dflt: usize) -> usize {
    static M: std::sync::OnceLock<std::collections::HashMap<String, usize>> = std::sync::OnceLock::new();
    let m = M.get_or_init(|| {
        std::env::vars()
            .filter_map(|(k, v)| k.strip_prefix("LS2_").and_then(|n| v.trim().parse().ok().map(|x| (n.to_string(), x))))
            .collect()
    });
    *m.get(name).unwrap_or(&dflt)
}
fn rw() -> usize { ls2k("RW", RW) }
fn cmpt() -> usize { ls2k("CMPT", CMPT) }
/// Q825 LS-1 (SHELL-CHUNK-ERASE-TRUNC): lanes compared when erasing a chunked add's held chunk-boundary carry
/// (add_flag_u). 0 = the exact compare over the whole chunk. T > 0: chunks longer than T compare only their top T
/// lanes, [z'_top < y_top] without the carry-in. It differs from the exact carry only on a top-T tie, i.e. when the
/// pre-add z (complemented domain) holds all ones on those T lanes and the carry into them is 1; the miss is a phase
/// error under measured outcome 1 only: ~2^-(T+2) per erase on generic operands. Same class as CMPT.
pub const CHUNK_ERASE_TOP: usize = 26; // lam825: buy back one public chunk-erase spend

#[cfg(test)]
thread_local! {
    static TEST_CHUNK_ERASE_TOP: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// test-only counter of truncated chunk-carry erases emitted
    pub(crate) static TEST_CET_COUNT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn test_chunk_erase_top(value: Option<usize>) {
    TEST_CHUNK_ERASE_TOP.with(|v| v.set(value));
}

fn chunk_erase_top() -> usize {
    #[cfg(test)]
    {
        if let Some(v) = TEST_CHUNK_ERASE_TOP.with(|v| v.get()) {
            return v;
        }
    }
    // dev only: LS1_CET=<T> overrides the width (inert when unset; the official build runs in an empty environment)
    static V: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *V.get_or_init(|| std::env::var("LS1_CET").ok().and_then(|v| v.parse().ok()).unwrap_or(CHUNK_ERASE_TOP))
}

thread_local! {
    /// Force the hybrid (Gidney low lanes + Cuccaro) ladder: for recordings that are later played inverted, where a
    /// chunked ladder's measured carry erases would become coherent compares.
    pub static NOCHUNK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Paired fix-product mode: 0 = ordinary, 1 = save measured carry debts,
    /// 2 = regenerate and repay the saved debts during the matching uncompute.
    static FIX_PAIR_MODE: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
    static FIX_PAIR_SKIP: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static FIX_PAIR_STACK: std::cell::RefCell<Vec<FixPairDebts>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static FIX_PAIR_KEYS: std::cell::RefCell<Vec<FixPairKey>> =
        const { std::cell::RefCell::new(Vec::new()) };
    #[cfg(test)]
    static FIX_PAIR_TEST_NO_REPAY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// B-DFOLD: pool size recorded in a paired add's shape key (0 = the add's own pool)
    static DFOLD_KEY_POOL: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static DFOLD_PHASE_WM_OVERRIDE: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

type FixPairDebts = (Vec<(usize, crate::circuit::BitId)>, Option<crate::circuit::BitId>);
type FixPairKey = (usize, usize, Vec<usize>);

pub(crate) fn fix_pair_begin_save(skip: usize) {
    assert!(FIX_PAIR_STACK.with(|s| s.borrow().is_empty()), "paired save started with outstanding debts");
    assert!(FIX_PAIR_KEYS.with(|s| s.borrow().is_empty()), "paired save started with outstanding keys");
    FIX_PAIR_MODE.with(|m| m.set(1));
    FIX_PAIR_SKIP.with(|s| s.set(skip));
}

pub(crate) fn fix_pair_end_save() {
    FIX_PAIR_MODE.with(|m| m.set(0));
    assert_eq!(FIX_PAIR_SKIP.with(|s| s.get()), 0, "FIX_PAIR_SKIP not consumed by the compute");
    assert!(!FIX_PAIR_STACK.with(|s| s.borrow().is_empty()), "paired compute saved no debts");
    assert_eq!(FIX_PAIR_KEYS.with(|s| s.borrow().len()), FIX_PAIR_STACK.with(|s| s.borrow().len()));
}

pub(crate) fn fix_pair_begin_repay() {
    assert!(!FIX_PAIR_STACK.with(|s| s.borrow().is_empty()), "paired repay started without debts");
    assert_eq!(FIX_PAIR_KEYS.with(|s| s.borrow().len()), FIX_PAIR_STACK.with(|s| s.borrow().len()));
    FIX_PAIR_MODE.with(|m| m.set(2));
    FIX_PAIR_SKIP.with(|s| s.set(0));
}

pub(crate) fn fix_pair_end_repay() {
    FIX_PAIR_MODE.with(|m| m.set(0));
    assert!(FIX_PAIR_STACK.with(|s| s.borrow().is_empty()), "paired fix-product debts left after repay");
    assert!(FIX_PAIR_KEYS.with(|s| s.borrow().is_empty()), "paired fix-product keys left after repay");
}

#[cfg(test)]
pub(crate) fn fix_pair_test_no_repay(value: bool) {
    FIX_PAIR_TEST_NO_REPAY.with(|v| v.set(value));
}

#[cfg(test)]
pub(crate) fn fix_pair_test_reset() {
    FIX_PAIR_MODE.with(|m| m.set(0));
    FIX_PAIR_SKIP.with(|s| s.set(0));
    FIX_PAIR_STACK.with(|s| s.borrow_mut().clear());
    FIX_PAIR_KEYS.with(|s| s.borrow_mut().clear());
    FIX_PAIR_TEST_NO_REPAY.with(|v| v.set(false));
}

fn fix_pair_save_this_add() -> bool {
    if FIX_PAIR_MODE.with(|m| m.get()) != 1 || NOCHUNK.with(|c| c.get()) {
        return false;
    }
    FIX_PAIR_SKIP.with(|s| {
        if s.get() == 0 {
            true
        } else {
            s.set(s.get() - 1);
            false
        }
    })
}

fn erase_overflow_flag(
    b: &mut B,
    ms: &Ms,
    yt: &[QubitId],
    ut: &[QubitId],
    pool: &[QubitId],
    s: Option<QubitId>,
    paired: bool,
) {
    if paired {
        let bit = b.fresh_bits(1)[0];
        b.hmr_to(ms.k, bit);
        FIX_PAIR_STACK.with(|st| {
            let mut st = st.borrow_mut();
            let entry = st.last_mut().expect("paired overflow erase without an open debt entry");
            assert!(entry.1.is_none(), "paired overflow debt written twice");
            entry.1 = Some(bit);
        });
    } else {
        let k = pool.len().min(yt.len());
        let off = yt.len() - k;
        b.carry_erase_cin(&yt[off..], &ut[off..], super::builder::ONE, ms.k, &pool[..k], if off == 0 { s } else { None });
    }
}

/// Scratch: overflow flag k, the carry pool (all |0> between operations) and a constant |1> control.
pub struct Ms {
    pub k: QubitId,
    pub r: Vec<QubitId>,
    pub one: QubitId,
}

impl Ms {
    /// O1 U20: `one` is the builder's ONE sentinel (lowered by the gate helpers), not an X'd lane.
    pub fn with(b: &mut B, room: usize) -> Ms {
        let k = b.alloc();
        let r = b.alloc_n(room);
        Ms { k, r, one: ONE }
    }
    pub fn alloc(b: &mut B) -> Ms {
        Ms::with(b, RW)
    }
    /// Pool as large as the room under `peak` allows (one qubit kept for the constant control; at least RW
    /// lanes, at most 256).
    pub fn alloc_room(b: &mut B, peak: u64) -> Ms {
        #[cfg(test)]
        let min_room = std::env::var("LILYPAD_MS_MIN_ROOM").ok().and_then(|v| v.parse().ok()).unwrap_or(52);
        #[cfg(not(test))]
        let min_room = 52 - (867u64.saturating_sub(super::pointadd_lilypad::PEAK0).min(52) as usize);
        let room = (peak.saturating_sub(b.live + 1) as usize).clamp(min_room, 256);
        Ms::with(b, room)
    }
    pub fn release(self, b: &mut B) {
        if self.one != ONE {
            b.x(self.one);
            b.free(self.one);
        }
        b.free(self.k);
        b.free_n(&self.r);
    }
}

/// c2 = MAJ(h, t, c) into the clean c2, leaving t ^ c on t and h restored. h may be the ONE sentinel (O1 U20): then
/// MAJ(1, t, c) = c ^ (~c & (t ^ c)), with c complemented in place instead of toggling h. One AND either way.
fn maj_c(b: &mut B, h: QubitId, t: QubitId, c: QubitId, c2: QubitId) {
    if h == ONE {
        b.cx(c, t);
        b.x(c);
        b.and_c(c, t, c2);
        b.x(c);
        b.cx(c, c2);
    } else {
        b.cx(c, h);
        b.cx(c, t);
        b.and_c(h, t, c2);
        b.cx(c, c2);
        b.cx(c, h);
    }
}

/// Inverse of maj_c's carry (c2 -> 0 by measurement) with the sum bit written: t <- t ^ c ^ h.
fn maj_u_sum(b: &mut B, h: QubitId, t: QubitId, c: QubitId, c2: QubitId) {
    if h == ONE {
        b.cx(c, c2);
        b.x(c);
        b.and_u(c, t, c2);
        b.x(c);
        b.x(t);
    } else {
        b.cx(c, h);
        b.cx(c, c2);
        b.and_u(h, t, c2);
        b.cx(c, h);
        b.cx(h, t);
    }
}

/// t += h * k mod 2^len (k constant: bit i adds into lane i; h one qubit outside t), logical-AND carries on `pool`
/// (>= len - 1 - lowest set bit of k), measurement-uncomputed. One AND per lane from k's lowest set bit up.
pub(crate) fn const_add_pool(b: &mut B, t: &[QubitId], h: QubitId, k: u64, pool: &[QubitId]) {
    let n = t.len();
    if k == 0 {
        return;
    }
    let i0 = k.trailing_zeros() as usize;
    let kb = |i: usize| i < 64 && (k >> i) & 1 == 1;
    let need = n - 1 - i0;
    let shortage = need.saturating_sub(pool.len());
    // Exact odd 64-bit carry-prefix recycling at the two measured pool widths.
    if n == 64 && shortage>=2 && pool.len() > shortage {
        const_add_recycled(b, t, h, k, pool);
        return;
    }
    if (2..=5).contains(&shortage) {
        // Keep carries below a small top tail.  The tail receives its carry-in
        // and constant by exact controlled increments whose borrowed dirty
        // data lanes are restored.  This extends the Q877 one-topless fold to
        // the 57-lane Q873 shell without approximation.
        let tail_len = shortage + 1;
        let start = n - tail_len;
        assert!(i0 < start && !pool.is_empty(), "multi-topless constant fold needs a nonempty lower chain");
        assert!(start - i0 >= tail_len - 2, "multi-topless constant fold needs enough disjoint dirty data lanes");
        let c = |i: usize| pool[i - i0 - 1];
        for i in i0..start {
            if i == i0 {
                b.and_c(t[i], h, c(i + 1));
            } else if kb(i) {
                maj_c(b, h, t[i], c(i), c(i + 1));
            } else {
                b.and_c(t[i], c(i), c(i + 1));
            }
        }
        let tail = &t[start..];
        let ctrl_inc = |b: &mut B, ctl: QubitId| {
            for j in (1..tail_len).rev() {
                let mut controls = if ctl == ONE { vec![] } else { vec![(ctl, false)] };
                controls.extend(tail[..j].iter().copied().map(|q| (q, false)));
                super::mask::mc_xor(b, &controls, tail[j], &[], &t[i0..start]);
            }
            b.cx(ctl, tail[0]);
        };
        ctrl_inc(b, c(start));
        let tail_mask = (1u64 << tail_len) - 1;
        let tail_constant = ((k >> start) & tail_mask) as usize;
        // The tail is modulo 2^tail_len. Use the shorter signed constant;
        // e.g. all-one upper bits add -1 rather than 2^tail_len-1 increments.
        // Borrowed lower data are restored by each controlled increment or
        // decrement before the carry chain is measurement-uncomputed.
        if tail_constant > (1usize << (tail_len - 1)) {
            let ctrl_dec = |b: &mut B, ctl: QubitId| {
                for j in (1..tail_len).rev() {
                    let mut controls = if ctl == ONE { vec![] } else { vec![(ctl, false)] };
                    controls.extend(tail[..j].iter().copied().map(|q| (q, true)));
                    super::mask::mc_xor(b, &controls, tail[j], &[], &t[i0..start]);
                }
                b.cx(ctl, tail[0]);
            };
            for _ in 0..(1usize << tail_len) - tail_constant {
                ctrl_dec(b, h);
            }
        } else {
            for _ in 0..tail_constant {
                ctrl_inc(b, h);
            }
        }
        for i in (i0..start).rev() {
            if i == i0 {
                b.and_u(t[i], h, c(i + 1));
                b.cx(h, t[i]);
            } else if kb(i) {
                maj_u_sum(b, h, t[i], c(i), c(i + 1));
            } else {
                b.and_u(t[i], c(i), c(i + 1));
                b.cx(c(i), t[i]);
            }
        }
        return;
    }
    if pool.len() + 1 == need {
        // Do not materialize c[n-1]. Its majority polynomial toggles the top
        // sum bit directly, saving one clean carry lane.
        if i0 == n - 2 {
            b.ccx(t[i0], h, t[n - 1]);
            if kb(n - 1) {
                b.cx(h, t[n - 1]);
            }
            b.cx(h, t[i0]);
            return;
        }
        let c = |i: usize| pool[i - i0 - 1];
        for i in i0..n - 2 {
            if i == i0 {
                b.and_c(t[i], h, c(i + 1));
            } else if kb(i) {
                maj_c(b, h, t[i], c(i), c(i + 1));
            } else {
                b.and_c(t[i], c(i), c(i + 1));
            }
        }
        let i = n - 2;
        let ci = c(i);
        if kb(i) {
            b.ccx(t[i], h, t[n - 1]);
            b.ccx(t[i], ci, t[n - 1]);
            b.ccx(h, ci, t[n - 1]);
        } else {
            b.ccx(t[i], ci, t[n - 1]);
        }
        if kb(n - 1) {
            b.cx(h, t[n - 1]);
        }
        b.cx(ci, t[i]);
        if kb(i) {
            b.cx(h, t[i]);
        }
        for i in (i0..n - 2).rev() {
            if i == i0 {
                b.and_u(t[i], h, c(i + 1));
                b.cx(h, t[i]);
            } else if kb(i) {
                maj_u_sum(b, h, t[i], c(i), c(i + 1));
            } else {
                b.and_u(t[i], c(i), c(i + 1));
                b.cx(c(i), t[i]);
            }
        }
        return;
    }
    assert!(pool.len() >= need);
    // c[i] = carry into lane i (i0 < i < n) lives in pool[i - i0 - 1]
    let c = |i: usize| pool[i - i0 - 1];
    for i in i0..n - 1 {
        if i == i0 {
            b.and_c(t[i], h, c(i + 1));
        } else if kb(i) {
            maj_c(b, h, t[i], c(i), c(i + 1));
        } else {
            b.and_c(t[i], c(i), c(i + 1));
        }
    }
    // top lane: sum only
    let top = n - 1;
    if top > i0 {
        b.cx(c(top), t[top]);
    }
    if kb(top) {
        b.cx(h, t[top]);
    }
    for i in (i0..n - 1).rev() {
        if i == i0 {
            b.and_u(t[i], h, c(i + 1));
            b.cx(h, t[i]);
        } else if kb(i) {
            maj_u_sum(b, h, t[i], c(i), c(i + 1));
        } else {
            b.and_u(t[i], c(i), c(i + 1));
            b.cx(c(i), t[i]);
        }
    }
}

/// Exact constant fold with an internal carry loan. Erase the low prefix
/// temporarily, reuse those lanes above the retained bridge carry, then
/// recompute the prefix before the original low sum/cleanup. No data lane
/// or external live endpoint wire is borrowed.
pub(crate) fn const_add_recycled(b: &mut B, t: &[QubitId], h: QubitId, k: u64, pool: &[QubitId]) {
    let n=t.len();
    // O1 U21: windows wider than the 64-bit constant (the 65-lane offset window) see zero constant bits above 63.
    assert!(k!=0 && n<=128);
    let i0=k.trailing_zeros() as usize;
    assert!(i0<n);
    let need=n-1-i0;
    assert!(pool.len()<need);
    let loan=need-pool.len();
    assert!(pool.len()>loan, "carry loan must retain a distinct bridge");
    assert!(!pool.contains(&h) && !t.contains(&h));
    assert!(pool.iter().all(|q| !t.contains(q)));
    assert_eq!(pool.iter().collect::<std::collections::BTreeSet<_>>().len(),pool.len());
    assert_eq!(t.iter().collect::<std::collections::BTreeSet<_>>().len(),t.len());
    if super::l1_fold::enabled_at(1) && !b.is_recording() {
        let sources: Vec<Vec<QubitId>> = (0..n).map(|i| {
            if i < 64 && (k >> i) & 1 != 0 { vec![h] } else { vec![] }
        }).collect();
        super::l1_fold::add(b, t, &sources, pool, None);
        return;
    }
    let bridge=i0+pool.len();
    let kb=|i:usize| i<64 && (k>>i)&1!=0;
    let c=|i:usize| if i<=bridge {pool[i-i0-1]} else {pool[i-bridge-1]};
    let compute=|b:&mut B,i:usize| {
        if i==i0 { b.and_c(t[i],h,c(i+1)); }
        else if kb(i) { maj_c(b,h,t[i],c(i),c(i+1)); }
        else { b.and_c(t[i],c(i),c(i+1)); }
    };
    let sum_erase=|b:&mut B,i:usize| {
        if i==i0 { b.and_u(t[i],h,c(i+1)); b.cx(h,t[i]); }
        else if kb(i) { maj_u_sum(b,h,t[i],c(i),c(i+1)); }
        else { b.and_u(t[i],c(i),c(i+1)); b.cx(c(i),t[i]); }
    };
    b.begin();
    for i in i0..i0+loan { compute(b,i); }
    let prefix=b.end();
    b.play(&prefix,false);
    for i in i0+loan..bridge { compute(b,i); }
    b.play(&prefix,true);
    for i in bridge..n-1 { compute(b,i); }
    b.cx(c(n-1),t[n-1]);
    if kb(n-1) { b.cx(h,t[n-1]); }
    for i in (bridge..n-1).rev() { sum_erase(b,i); }
    b.play(&prefix,false);
    for i in (i0..bridge).rev() { sum_erase(b,i); }
}

/// Constant add with the one-lane Q877 carry shortfall repaired by a scratch
/// qubit already owned by `Ms`. The borrowed lane is clean for this fold and
/// is restored before returning.
/// C51/U20 precondition: when ONE replaces the owned one lane and ms.k is
/// borrowed at a short pool, ms.k MUST be |0> on supported inputs. A dirty
/// flag is not in this helper's contract; the dedicated C51 test pins this.
/// Callers that use ms.k as the control do not lend it.
/// Exact multi-chunk constant fold for arbitrary short pools (`pool.len() >= 4`, `need > 2*pool.len()`).
/// Splits `t[i0..n]` into chunks of size <= `pool.len()`, holds each chunk's boundary carry on one pool lane
/// (measured top-down with exact `[~s + a + cin]` phase repayment after the top chunk is written).
fn const_add_multichunk(b: &mut B, t: &[QubitId], h: QubitId, k: u64, pool: &[QubitId]) {
    let n = t.len();
    let i0 = k.trailing_zeros() as usize;
    assert!(k != 0 && i0 < n && !b.is_recording());
    let kb = |i: usize| i < 64 && (k >> i) & 1 != 0;
    let xor_h = |b: &mut B, q: QubitId| {
        if h == ONE { b.x(q); } else { b.cx(h, q); }
    };
    let carry_c = |b: &mut B, i: usize, ci: Option<QubitId>, co: QubitId| {
        match (kb(i), ci) {
            (true, None) => {
                if h == ONE { b.cx(t[i], co); } else { b.and_c(t[i], h, co); }
            }
            (true, Some(c)) => maj_c(b, h, t[i], c, co),
            (false, Some(c)) => b.and_c(t[i], c, co),
            (false, None) => unreachable!(),
        }
    };
    let carry_u = |b: &mut B, i: usize, ci: Option<QubitId>, co: QubitId, sum: bool| {
        match (kb(i), ci) {
            (true, None) => {
                if h == ONE { b.cx(t[i], co); } else { b.and_u(t[i], h, co); }
                if sum { xor_h(b, t[i]); }
            }
            (true, Some(c)) => {
                if sum {
                    maj_u_sum(b, h, t[i], c, co);
                } else if h == ONE {
                    b.cx(c, co); b.x(c); b.and_u(c, t[i], co); b.x(c); b.cx(c, t[i]);
                } else {
                    b.cx(c, h); b.cx(c, co); b.and_u(h, t[i], co); b.cx(c, h); b.cx(c, t[i]);
                }
            }
            (false, Some(c)) => { b.and_u(t[i], c, co); if sum { b.cx(c, t[i]); } }
            (false, None) => unreachable!(),
        }
    };
    // Build chunks from i0..n-1; each closed chunk uses 1 anchor lane permanently until top-down repay.
    let mut free: Vec<QubitId> = pool.to_vec();
    let mut anchors: Vec<(usize, usize, Option<QubitId>, QubitId)> = vec![];
    let mut cur = i0;
    let mut cur_cin: Option<QubitId> = None;
    let total_carries = n - 1 - i0;
    let mut rem = total_carries;
    while rem > free.len() {
        let len = free.len();
        assert!(len >= 2, "const_add_multichunk pool exhausted");
        let chunk_pool: Vec<QubitId> = (0..len).map(|_| free.pop().unwrap()).collect();
        for j in 0..len {
            let ci = if j == 0 { cur_cin } else { Some(chunk_pool[j - 1]) };
            carry_c(b, cur + j, ci, chunk_pool[j]);
        }
        // Write sum and erase interior carries, keeping chunk_pool[len - 1] as anchor!
        let anchor = chunk_pool[len - 1];
        // Top lane of chunk: maj_c already wrote `t ^= ci` when kb && ci.is_some(); expose final sum!
        {
            let j = len - 1;
            let ci = if j == 0 { cur_cin } else { Some(chunk_pool[j - 1]) };
            if kb(cur + j) {
                xor_h(b, t[cur + j]);
            } else if let Some(c) = ci {
                b.cx(c, t[cur + j]);
            }
        }
        for j in (0..len - 1).rev() {
            let ci = if j == 0 { cur_cin } else { Some(chunk_pool[j - 1]) };
            carry_u(b, cur + j, ci, chunk_pool[j], true);
            free.push(chunk_pool[j]);
        }
        anchors.push((cur, cur + len, cur_cin, anchor));
        cur += len;
        cur_cin = Some(anchor);
        rem -= len;
    }
    // Top chunk: rem carries into free[0..rem]
    let top_pool: Vec<QubitId> = (0..rem).map(|_| free.pop().unwrap()).collect();
    for j in 0..rem {
        let ci = if j == 0 { cur_cin } else { Some(top_pool[j - 1]) };
        carry_c(b, cur + j, ci, top_pool[j]);
    }
    let top_c = if rem == 0 { cur_cin } else { Some(top_pool[rem - 1]) };
    if let Some(c) = top_c { b.cx(c, t[n - 1]); }
    if kb(n - 1) { xor_h(b, t[n - 1]); }
    for j in (0..rem).rev() {
        let ci = if j == 0 { cur_cin } else { Some(top_pool[j - 1]) };
        carry_u(b, cur + j, ci, top_pool[j], true);
        free.push(top_pool[j]);
    }
    // Measure & repay anchors top-down: old carry out of chunk [lo..hi) is carry_out(~s + a + cin)
    for (lo, hi, cin, anchor) in anchors.into_iter().rev() {
        b.measure_and_push(anchor);
        free.push(anchor);
        let len = hi - lo;
        assert!(free.len() >= len - 1);
        for &q in &t[lo..hi] { b.x(q); }
        let rp: Vec<QubitId> = (0..len - 1).map(|_| free.pop().unwrap()).collect();
        for j in 0..len - 1 {
            let ci = if j == 0 { cin } else { Some(rp[j - 1]) };
            carry_c(b, lo + j, ci, rp[j]);
        }
        // Phase of carry out at hi - 1: MAJ(t, h if kb, ci)
        let last = hi - 1;
        let ci = if len == 1 { cin } else { Some(rp[len - 2]) };
        if kb(last) {
            b.cz(t[last], h);
            if let Some(c) = ci { b.cz(t[last], c); b.cz(h, c); }
        } else if let Some(c) = ci {
            b.cz(t[last], c);
        }
        for j in (0..len - 1).rev() {
            let ci = if j == 0 { cin } else { Some(rp[j - 1]) };
            carry_u(b, lo + j, ci, rp[j], false);
            free.push(rp[j]);
        }
        for &q in &t[lo..hi] { b.x(q); }
        b.pop_classical();
    }
}

fn const_add_ms(b: &mut B, ms: &Ms, t: &[QubitId], h: QubitId, k: u64) {
    if k == 0 {
        return;
    }
    let need = t.len() - 1 - k.trailing_zeros() as usize;
    if ms.r.len() >= need {
        const_add_pool(b, t, h, k, &ms.r);
        return;
    }
    // WQ4/WQ5: use the same exact bridge construction at every short pool.
    if ms.r.len() < need && ms.r.len() > need-ms.r.len() {
        const_add_recycled(b,t,h,k,&ms.r);return;
    }
    if !b.is_recording() && ms.r.len() >= 4 {
        const_add_multichunk(b, t, h, k, &ms.r);
        return;
    }
    let recycled_seven_short = t.len() == 64 && k & 1 == 1 && ms.r.len() == 56;
    assert!(ms.r.len() + 6 >= need || recycled_seven_short || (ms.one == ONE && ms.r.len() + 7 >= need),
        "constant fold lacks a supported exact carry route");
    let mut pool = ms.r.clone();
    if h == ms.one {
        pool.push(ms.k);
        const_add_pool(b, t, h, k, &pool);
    } else if ms.one == ONE {
        // O1 U20: no constant lane to lend; the flag k is clean whenever it is not the control.
        if h != ms.k {
            assert!(!t.contains(&ms.k) && !pool.contains(&ms.k), "U20 clean-flag loan must be disjoint");
            pool.push(ms.k);
        }
        const_add_pool(b, t, h, k, &pool);
    } else {
        b.x(ms.one);
        pool.push(ms.one);
        const_add_pool(b, t, h, k, &pool);
        b.x(ms.one);
    }
}

/// k ^= ctl & carry_out(t + a) (carry-in 0), t and a restored, logical-AND carries on `pool` (>= n - 1).
fn carry_pool(b: &mut B, a: &[QubitId], t: &[QubitId], ctl: QubitId, k: QubitId, pool: &[QubitId]) {
    let n = t.len();
    // c[i] (carry into lane i, 1 <= i <= n): pool[i - 1]; carry out = c[n] in pool[n - 1]
    for i in 0..n {
        if i == 0 {
            b.and_c(a[0], t[0], pool[0]);
        } else {
            let ci = pool[i - 1];
            b.cx(ci, a[i]);
            b.cx(ci, t[i]);
            b.and_c(a[i], t[i], pool[i]);
            b.cx(ci, pool[i]);
        }
    }
    b.ccx(ctl, pool[n - 1], k);
    for i in (0..n).rev() {
        if i == 0 {
            b.and_u(a[0], t[0], pool[0]);
        } else {
            let ci = pool[i - 1];
            b.cx(ci, pool[i]);
            b.and_u(a[i], t[i], pool[i]);
            b.cx(ci, t[i]);
            b.cx(ci, a[i]);
        }
    }
}

/// t[lo..lo + RW) += ctl * (k >> lo) (k's low lo bits zero), carry out of the window dropped. ctl outside the window
/// (None: unconditional, the constant's lanes are X'd in place of the AND carries' source).
fn fold_add(b: &mut B, ms: &Ms, t: &[QubitId], lo: usize, ctl: Option<QubitId>, k: u64) {
    assert_eq!(k & ((1u64 << lo) - 1), 0);
    match ctl {
        Some(h) => const_add_ms(b, ms, &t[lo..lo + rw()], h, k >> lo),
        None if ms.one == ONE => const_add_ms(b, ms, &t[lo..lo + rw()], ONE, k >> lo),
        None => {
            if ms.r.len() >= rw() {
                let one = ms.r[rw() - 1];
                b.x(one);
                const_add_pool(b, &t[lo..lo + rw()], one, k >> lo, &ms.r[..rw() - 1]);
                b.x(one);
            } else {
                const_add_ms(b, ms, &t[lo..lo + rw()], ms.one, k >> lo);
            }
        }
    }
}

/// t[lo..lo + RW) -= ctl * (k >> lo) as ~(~t + ctl k).
fn fold_sub(b: &mut B, ms: &Ms, t: &[QubitId], lo: usize, ctl: Option<QubitId>, k: u64) {
    for &q in &t[lo..lo + rw()] {
        b.x(q);
    }
    fold_add(b, ms, t, lo, ctl, k);
    for &q in &t[lo..lo + rw()] {
        b.x(q);
    }
}

/// t += A mod 2^|t| where bit i of A is the qubit add[i] (None: 0); a qubit may serve several lanes. Logical-AND
/// carries on `pool` (>= |t| - 1 - lowest used lane), measurement-uncomputed (const_add_pool with per-lane sources).
pub(crate) fn var_add_pool(b: &mut B, t: &[QubitId], add: &[Option<QubitId>], pool: &[QubitId]) {
    let n = t.len();
    let Some(i0) = add.iter().position(|a| a.is_some()) else {
        return;
    };
    if pool.len()+i0+1<n {
        var_add_recycled(b,t,add,pool);
        return;
    }
    let c = |i: usize| pool[i - i0 - 1];
    for i in i0..n - 1 {
        match add[i] {
            Some(h) if i == i0 => b.and_c(t[i], h, c(i + 1)),
            Some(h) => {
                b.cx(c(i), h);
                b.cx(c(i), t[i]);
                b.and_c(h, t[i], c(i + 1));
                b.cx(c(i), c(i + 1));
                b.cx(c(i), h);
            }
            None => b.and_c(t[i], c(i), c(i + 1)),
        }
    }
    let top = n - 1;
    if top > i0 {
        b.cx(c(top), t[top]);
    }
    if let Some(h) = add[top] {
        b.cx(h, t[top]);
    }
    for i in (i0..n - 1).rev() {
        match add[i] {
            Some(h) if i == i0 => {
                b.and_u(t[i], h, c(i + 1));
                b.cx(h, t[i]);
            }
            Some(h) => {
                b.cx(c(i), h);
                b.cx(c(i), c(i + 1));
                b.and_u(h, t[i], c(i + 1));
                b.cx(c(i), h);
                b.cx(h, t[i]);
            }
            None => {
                b.and_u(t[i], c(i), c(i + 1));
                b.cx(c(i), t[i]);
            }
        }
    }
}

/// Lanes of the 4-fold window (from lane 4): (c - 1)/16 = 61 + 2^28 times a 4-bit H, plus 32 lanes of headroom.
const W4: usize = 64;

/// t += val(vars) mod 2^|t| (sub: t -= val(vars)), val a classical table over the assignments of the few control
/// qubits `vars` (index bit i = vars[i]; val(0) = 0), the controls outside t. Each addend bit is a Boolean function of
/// the controls: its algebraic normal form's monomials of degree >= 2 are computed once (one AND each,
/// measurement-uncomputed), each bit's function is XORed into a scratch lane by CNOTs (single-variable bits use the
/// control itself), then one logical-AND carry chain adds them (var_add_pool). Scratch and carries from `pool`.
fn add_table(b: &mut B, pool: &[QubitId], t: &[QubitId], vars: &[QubitId], val: &dyn Fn(usize) -> u128, sub: bool) {
    let nv = vars.len();
    let na = 1usize << nv;
    let w = t.len();
    assert!(w <= 128 && val(0) == 0);
    let anf = |j: usize| -> Vec<usize> {
        let mut f: Vec<u8> = (0..na).map(|a| ((val(a) >> j) & 1) as u8).collect();
        for i in 0..nv {
            for m in 0..na {
                if m & (1 << i) != 0 {
                    f[m] ^= f[m ^ (1 << i)];
                }
            }
        }
        (0..na).filter(|&m| f[m] == 1).collect()
    };
    let bits: Vec<Vec<usize>> = (0..w).map(anf).collect();
    let mut pool: Vec<QubitId> = pool.to_vec();
    let mut mono: std::collections::BTreeMap<usize, QubitId> = std::collections::BTreeMap::new();
    let mut need: std::collections::BTreeSet<usize> =
        bits.iter().flatten().cloned().filter(|m| m.count_ones() >= 2).collect();
    let topbit = |m: usize| 1usize << (usize::BITS - 1 - m.leading_zeros());
    let mut stack: Vec<usize> = need.iter().cloned().collect();
    while let Some(m) = stack.pop() {
        let r = m ^ topbit(m);
        if r.count_ones() >= 2 && need.insert(r) {
            stack.push(r);
        }
    }
    let var = |m: usize, mono: &std::collections::BTreeMap<usize, QubitId>| -> QubitId {
        if m.count_ones() == 1 {
            vars[m.trailing_zeros() as usize]
        } else {
            mono[&m]
        }
    };
    let mut order: Vec<(usize, QubitId, QubitId)> = vec![];
    for &m in &need {
        let tb = topbit(m);
        let (x, y) = (var(m ^ tb, &mono), vars[tb.trailing_zeros() as usize]);
        let q = pool.pop().unwrap();
        b.and_c(x, y, q);
        mono.insert(m, q);
        order.push((m, x, y));
    }
    let mut add: Vec<Option<QubitId>> = vec![None; w];
    let mut built: Vec<(QubitId, Vec<usize>)> = vec![];
    let mut cache: std::collections::BTreeMap<Vec<usize>, QubitId> = std::collections::BTreeMap::new();
    for (j, ms_j) in bits.iter().enumerate() {
        if ms_j.is_empty() {
            continue;
        }
        assert!(!ms_j.contains(&0), "table with a constant addend bit");
        if ms_j.len() == 1 {
            add[j] = Some(var(ms_j[0], &mono));
        } else if let Some(&q) = cache.get(ms_j) {
            add[j] = Some(q);
        } else {
            let q = pool.pop().unwrap();
            for &m in ms_j {
                b.cx(var(m, &mono), q);
            }
            add[j] = Some(q);
            cache.insert(ms_j.clone(), q);
            built.push((q, ms_j.clone()));
        }
    }
    let i0 = add.iter().position(|a| a.is_some()).unwrap_or(w);
    assert!(pool.len() + i0 + 1 >= w || pool.len() > (w-1-i0).saturating_sub(pool.len()), "recycled table must retain a distinct bridge");
    if sub {
        for &q in t {
            b.x(q);
        }
    }
    if pool.len()+i0+1<w {
        let recipes:Vec<_>=built.iter().map(|(q,ms)|(*q,ms.iter().map(|&m|var(m,&mono)).collect())).collect();
        c58_var_add_lean(b,t,&add,&pool,&recipes);
    }else{var_add_pool(b,t,&add,&pool);}
    if sub {
        for &q in t {
            b.x(q);
        }
    }
    for (q, ms_j) in built.iter().rev() {
        for &m in ms_j {
            b.cx(var(m, &mono), *q);
        }
    }
    for &(m, x, y) in order.iter().rev() {
        b.and_u(x, y, mono[&m]);
    }
}

/// Adds (sub: subtracts) H (c - 1) into z[4..4 + W4), H = the 4-bit value in `hq` (LSB first, outside the window):
/// (c - 1) / 16 = 61 + 2^28, so the addend's bits are functions of H (add_table).
fn fold4(b: &mut B, ms: &Ms, z: &[QubitId], hq: [QubitId; 4], sub: bool) {
    let val = |h: usize| -> u128 { (h as u128) * ((C as u128 - 1) >> 4) };
    let w4 = ls2k("W4", W4);
    add_table(b, &ms.r, &z[4..4 + w4], &hq, &val, sub);
}

/// Window of the merged fold (lane 0 up): |delta| c < 2^35 plus 31 lanes of carry headroom.
const WM: usize = 66;
/// A merged signed table needs eight pool lanes beyond its active arithmetic
/// window (monomials, value functions, and the halving helper). Below the
/// original 74-lane room, narrow the window to fit instead of falling back to
/// two separate operations. The 56-lane floor is source-pinned and audited.
const SIGNED_TABLE_OVERHEAD: usize = 8;
const SIGNED_WM_MIN: usize = 56;
/// Q825 LS-2: the merged signed fold window 66 -> 57 (carry headroom 22; measured +0.43 Lambda at 56, x2 per lane)
const SIGNED_WM_MAX: usize = 56; // B5SPEND: WM 57 -> 56 (lambda spend)

#[cfg(test)]
thread_local! {
    static TEST_SIGNED_WM_MAX: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn test_signed_wm_max(value: Option<usize>) {
    TEST_SIGNED_WM_MAX.with(|v| v.set(value.unwrap_or(0)));
}

fn signed_wm_max() -> usize {
    #[cfg(test)]
    {
        let value = TEST_SIGNED_WM_MAX.with(|v| v.get());
        if value != 0 {
            return value;
        }
    }
    ls2k("WM", SIGNED_WM_MAX)
}

fn signed_wm(pool: usize) -> Option<usize> {
    // Low-room fused folds retain the full 66-bit window. Recycle internal
    // carries rather than dropping guard bits or adding a second fold.
    // O1 U20: the ONE sentinel adds one lane to every pool; shift the inherited full-window range by that lane so the
    // narrowed (pool - 8) fused window starts at the same cap as before (pool 65 here = 64 in the base), never earlier.
    // Q825 SHELL-WMLO: the full-window fused fold runs down to SIGNED_WM_FUSED_LO (was 47); below 47 the caller also
    // checks the recycled table's bridge condition (signed_fused_fits) and falls back to the unfused path where it fails.
    if (signed_wm_fused_lo()..65).contains(&pool) { return Some(signed_wm_max()); }
    pool.checked_sub(SIGNED_TABLE_OVERHEAD)
        .map(|w| w.min(signed_wm_max()))
        .filter(|&w| w >= SIGNED_WM_MIN)
}

/// Q825 SHELL-WMLO (invent/WIDTH-ARB.md 2.7 / 5A): lowest pool for the full-window fused signed fold
/// (signed_modadd_halve / _double). The fused path (57-lane window, recycled carries) is exact down to pool 38
/// (gate-level: SZ1 kinds + FT product / product_inv / square_acc at pools 46..38; ls1_cet_rate 1,024 shots per kind at
/// 46 / 43 / 39); below 38 the recycled table's bridge assert fires, so every pool below 47 is additionally checked
/// with `signed_fused_fits` and falls back to the unfused add + separate fold where the bridge is missing. Pools >= 47
/// are untouched (byte-identical at cap 825, D1 / D2 pools 56 / 48). Dev override `WL_SIGNED_WM_FUSED_LO=<n>`.
pub const SIGNED_WM_FUSED_LO: usize = 38;
/// The receiver's fused-fold floor (before SHELL-WMLO).
const SIGNED_WM_FUSED_LO_BASE: usize = 47;
fn signed_wm_fused_lo() -> usize {
    static E: std::sync::LazyLock<usize> = std::sync::LazyLock::new(|| {
        std::env::var("WL_SIGNED_WM_FUSED_LO").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(SIGNED_WM_FUSED_LO)
    });
    *E
}
/// Negative control for the gate tests only (WMLO_BREAK=1): the fused fold below pool 47 adds a wrong table (delta c + 1).
fn wmlo_break() -> bool {
    cfg!(test) && std::env::var("WMLO_BREAK").map_or(false, |v| v.trim() == "1")
}

/// Dry run of add_table's scratch bookkeeping: true iff a table add of `val` over `w` lanes with `nv` controls on a
/// pool of `pool_len` lanes keeps a distinct bridge (the assert in add_table) and never runs the pool dry.
fn add_table_fits(pool_len: usize, w: usize, nv: usize, val: &dyn Fn(usize) -> u128) -> bool {
    let na = 1usize << nv;
    let anf = |j: usize| -> Vec<usize> {
        let mut f: Vec<u8> = (0..na).map(|a| ((val(a) >> j) & 1) as u8).collect();
        for i in 0..nv {
            for m in 0..na {
                if m & (1 << i) != 0 {
                    f[m] ^= f[m ^ (1 << i)];
                }
            }
        }
        (0..na).filter(|&m| f[m] == 1).collect()
    };
    let bits: Vec<Vec<usize>> = (0..w).map(anf).collect();
    let mut need: std::collections::BTreeSet<usize> =
        bits.iter().flatten().cloned().filter(|m| m.count_ones() >= 2).collect();
    let topbit = |m: usize| 1usize << (usize::BITS - 1 - m.leading_zeros());
    let mut stack: Vec<usize> = need.iter().cloned().collect();
    while let Some(m) = stack.pop() {
        let r = m ^ topbit(m);
        if r.count_ones() >= 2 && need.insert(r) {
            stack.push(r);
        }
    }
    let mut built: std::collections::BTreeSet<Vec<usize>> = std::collections::BTreeSet::new();
    for ms_j in &bits {
        if ms_j.len() >= 2 {
            built.insert(ms_j.clone());
        }
    }
    let used = need.len() + built.len();
    if pool_len < used {
        return false;
    }
    let pl = pool_len - used;
    let i0 = bits.iter().position(|b| !b.is_empty()).unwrap_or(w);
    pl + i0 + 1 >= w || pl > (w - 1 - i0).saturating_sub(pl)
}

/// SHELL-WMLO: whether the fused fold may run at this pool (always for pools >= 47, as the receiver; below, the bridge
/// condition of its table add on the actual pool).
fn signed_fused_fits(pool: usize, table_pool: usize, w: usize, nv: usize, val: &dyn Fn(usize) -> u128) -> bool {
    pool >= SIGNED_WM_FUSED_LO_BASE || add_table_fits(table_pool, w, nv, val)
}

#[cfg(test)]
thread_local! {
    static TEST_SINGLE_FOLD_RECODE: std::cell::Cell<Option<u8>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(crate) fn test_single_fold_recode(value: Option<u8>) {
    TEST_SINGLE_FOLD_RECODE.with(|v| v.set(value));
}

fn single_fold_recode() -> u8 {
    #[cfg(test)]
    if let Some(value) = TEST_SINGLE_FOLD_RECODE.with(|v| v.get()) {
        return value;
    }
    static MODE: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| {
        std::env::var("SINGLE_FOLD_RECODE").ok().and_then(|v| v.parse().ok()).unwrap_or(2)
    });
    *MODE
}

/// z <- (z + (-1)^s y) / 2 mod p (signed_modadd then mod_halve, one fold for both). The raw add (in the
/// complemented domain where s is set) leaves z~ (flipped back) and its carry k; the reduced sum is
/// u = z~ + (-1)^s k c, its halving (u + h p) / 2 with h = u_0 = z~_0 ^ k is (z~ + delta c) / 2 + h 2^255 with
/// delta = (-1)^s k - h in {-2..1}: one table add of delta c over lanes 0..WM (lane 0 ends 0), then the relabel puts
/// h on the freed top lane. k is erased as signed_modadd's, by the top-lane compare on u's top 32 bits = the halved
/// value's lanes 223..254 (complemented domain).
pub fn signed_modadd_halve(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, y: &[QubitId], s: Option<QubitId>) {
    let wm = signed_wm(ms.r.len()).filter(|&wm| {
        let sconst = s == Some(ONE);
        let nv = 2 + s.filter(|&q| q != ONE).is_some() as usize;
        let val = move |a: usize| -> u128 {
            let (k, h, sg) = ((a & 1) as i128, ((a >> 1) & 1) as i128, sconst || (a >> 2) & 1 == 1);
            let d = if sg { -k } else { k } - h;
            ((d * C as i128).rem_euclid(1i128 << wm) as u128) & ((1u128 << wm) - 1)
        };
        signed_fused_fits(ms.r.len(), ms.r.len() - 1, wm, nv, &val)
    });
    let Some(wm) = wm else {
        signed_modadd(b, ms, z, y, s);
        mod_halve(b, ms, z);
        return;
    };
    let brk = wmlo_break() && ms.r.len() < SIGNED_WM_FUSED_LO_BASE;
    let flip = |b: &mut B, z: &[QubitId]| {
        if let Some(q) = s {
            for &l in z {
                b.cx(q, l);
            }
        }
    };
    flip(b, z);
    let paired = add_flag_u(b, ms, z, y);
    flip(b, z);
    if single_fold_recode() == 2 && wm == SIGNED_WM_MIN && !brk && s.is_some() && s != Some(ONE) && !b.is_recording() {
        let sign = s.unwrap();
        let (d1, pool) = ms.r.split_last().unwrap();
        let d1 = *d1;
        let break_mode = if cfg!(test) {
            std::env::var("ZX_SINGLE_FOLD_BREAK").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(0)
        } else {
            0
        };
        b.cx(sign, z[0]);
        b.and_c(ms.k, z[0], d1);
        b.cx(sign, z[0]);
        b.cx(z[0], d1);
        let vars = [z[0], d1];
        let val = |a: usize| -> u128 {
            let r0 = (a & 1) as i128;
            let d1 = ((a >> 1) & 1) as i128;
            let q = r0 * ((C as i128 + 1) / 2) - d1 * C as i128;
            q.rem_euclid(1i128 << (wm - 1)) as u128
        };
        add_table(b, pool, &z[1..wm], &vars, &val, false);
        b.cx(z[0], d1);
        b.cx(sign, z[0]);
        if break_mode != 2 {
            b.and_u(ms.k, z[0], d1);
        }
        b.cx(sign, z[0]);
        if break_mode != 1 {
            b.cx(ms.k, z[0]);
        }
        z.rotate_left(1);
        let ut: Vec<QubitId> = z[255 - cmpt()..255].to_vec();
        let yt = &y[256 - cmpt()..];
        flip(b, &ut);
        for &q in &ut {
            b.x(q);
        }
        erase_overflow_flag(b, ms, yt, &ut, pool, s, paired);
        for &q in &ut {
            b.x(q);
        }
        flip(b, &ut);
        return;
    }
    let (hq, pool) = ms.r.split_last().unwrap();
    let hq = *hq;
    b.cx(z[0], hq);
    b.cx(ms.k, hq);
    let mut vars = vec![ms.k, hq];
    let sconst = s == Some(ONE);
    if let Some(q) = s.filter(|&q| q != ONE) {
        vars.push(q);
    }
    let val = |a: usize| -> u128 {
        let (k, h, sg) = ((a & 1) as i128, ((a >> 1) & 1) as i128, sconst || (a >> 2) & 1 == 1);
        let d = if sg { -k } else { k } - h;
        let m = (1u128 << wm) - 1;
        let v = ((d * C as i128).rem_euclid(1i128 << wm) as u128) & m;
        if brk && a != 0 { v ^ 2 } else { v }
    };
    add_table(b, pool, &z[..wm], &vars, &val, false);
    z.rotate_left(1);
    b.cx(hq, z[255]);
    b.cx(z[255], hq);
    // erase k: [w' < y + s] on the top 32 lanes, w' = u in the complemented domain, u's bits 224..255 = z[223..255)
    let ut: Vec<QubitId> = z[255 - cmpt()..255].to_vec();
    let yt = &y[256 - cmpt()..];
    flip(b, &ut);
    for &q in &ut {
        b.x(q);
    }
    erase_overflow_flag(b, ms, yt, &ut, pool, s, paired);
    for &q in &ut {
        b.x(q);
    }
    flip(b, &ut);
}

/// z <- 16 z mod p in place: the top 4 lanes are relabeled to the bottom (16 z_low + H), then H (c - 1) is added
/// (c - 1 = 0 mod 16, so lanes 0..3 keep H). One fold for four doublings.
pub fn mod_double4(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>) {
    z.rotate_right(4);
    let hq = [z[0], z[1], z[2], z[3]];
    fold4(b, ms, z, hq, false);
}

/// Inverse of mod_double4 (z <- z / 16 mod p): c = 1 mod 16, so z + m p = 0 mod 16 for m = z mod 16; subtract
/// m (c - 1) (lanes >= 4, m's lanes kept) and relabel m's 4 lanes to the top: (z - m c) / 16 + m 2^252.
pub fn mod_halve4(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>) {
    let hq = [z[0], z[1], z[2], z[3]];
    fold4(b, ms, z, hq, true);
    z.rotate_left(4);
}

/// z <- 2 (z + (-1)^s y) mod p (signed_modadd then mod_double, one fold for both). After the raw add (z~ and its
/// carry k), the doubling's relabel moves z~'s top bit h to lane 0; the reduced sum u = z~ + (-1)^s k c doubles to
/// (2 z~_low + h) + h (c - 1) + 2 (-1)^s k c, so one table add of (-1)^s k c + h (c - 1)/2 over lanes 1..WM + 1
/// (lane 0 keeps h). h is u's top bit except w.p. ~2^-222. k is erased as signed_modadd's, on u's top 32 bits =
/// lanes 225..255 and lane 0 (complemented domain).
pub fn signed_modadd_double(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, y: &[QubitId], s: Option<QubitId>) {
    let wm = signed_wm(ms.r.len()).filter(|&wm| {
        let sconst = s == Some(ONE);
        let nv = 2 + s.filter(|&q| q != ONE).is_some() as usize;
        let val = move |a: usize| -> u128 {
            let (k, h, sg) = ((a & 1) as i128, ((a >> 1) & 1) as i128, sconst || (a >> 2) & 1 == 1);
            let d = if sg { -k } else { k } * C as i128 + h * ((C as i128 - 1) >> 1);
            (d.rem_euclid(1i128 << wm) as u128) & ((1u128 << wm) - 1)
        };
        signed_fused_fits(ms.r.len(), ms.r.len(), wm, nv, &val)
    });
    let Some(wm) = wm else {
        signed_modadd(b, ms, z, y, s);
        mod_double(b, ms, z);
        return;
    };
    let brk = wmlo_break() && ms.r.len() < SIGNED_WM_FUSED_LO_BASE;
    let flip = |b: &mut B, z: &[QubitId]| {
        if let Some(q) = s {
            for &l in z {
                b.cx(q, l);
            }
        }
    };
    flip(b, z);
    let paired = add_flag_u(b, ms, z, y);
    flip(b, z);
    z.rotate_right(1);
    let mut vars = vec![ms.k, z[0]];
    let sconst = s == Some(ONE);
    if let Some(q) = s.filter(|&q| q != ONE) {
        vars.push(q);
    }
    let val = |a: usize| -> u128 {
        let (k, h, sg) = ((a & 1) as i128, ((a >> 1) & 1) as i128, sconst || (a >> 2) & 1 == 1);
        let d = if sg { -k } else { k } * C as i128 + h * ((C as i128 - 1) >> 1);
        let v = (d.rem_euclid(1i128 << wm) as u128) & ((1u128 << wm) - 1);
        if brk && a != 0 { v ^ 2 } else { v }
    };
    add_table(b, &ms.r, &z[1..1 + wm], &vars, &val, false);
    let mut ut: Vec<QubitId> = z[257 - cmpt()..256].to_vec();
    ut.push(z[0]);
    let yt = &y[256 - cmpt()..];
    flip(b, &ut);
    for &q in &ut {
        b.x(q);
    }
    erase_overflow_flag(b, ms, yt, &ut, &ms.r, s, paired);
    for &q in &ut {
        b.x(q);
    }
    flip(b, &ut);
}

// ---------------------------------------------------------------- Q825 B-DFOLD: two signed digits per fold
/// DOUBLE-FOLD (INV2-R4 model 1): z <- 2 (2 (z + (-1)^s1 y) + (-1)^s2 y) mod p with ONE table add instead of two.
/// Cell 1's raw add leaves its flag k1 on ms.k (held) and its rotated top bit h1 is moved off lane 0 onto a pool
/// lane; cell 2's raw add runs on the pool less those two lanes (flag k2 on a pool lane) and its top bit h2 stays on
/// lane 0 as data. The value is then R2 + D c with D = 2 d1 + d2, d = h + 2 (-1)^s k in -2..3 (D in -6..9): bits 1..3
/// of D mod 16 are decoded in place (4 ANDs; bit 0 = h2) and (D c - h2) / 2 is added over lanes 1..1 + DFOLD_WM.
/// h1 returns by CNOTs (post-fold lane 1 = y_0 ^ h1 ^ k2). k1's erase oracle (unpaired passes) rebuilds u1's top
/// CMPT lanes from u2's by a truncated subtract under the measured bit (h1 is u1's top lane); paired compute passes
/// save both flags as debts, which the halving repay meets at its own adds' carries exactly as for the per-digit
/// cells (the deferred fold perturbs lanes < ~37 only, below the C58/M-017 deferred boundaries at >= 66).
/// Dev overrides `WL_DFOLD=0|1`, `WL_DFOLD_WM`, `WL_DFOLD_MIN_POOL` (inert in the official empty environment).
pub const DFOLD: bool = true;
/// Window of the double fold: |(D c - h2) / 2| < 2^35.2 at lane 1, so 58 lanes keep two 57-lane cells' dropped-carry
/// rate per two digits.
pub const DFOLD_WM: usize = 58;
/// Smallest carry pool at which the double fold runs (below it, the per-digit cell): at 47 the jit table keeps 29
/// carry lanes for its 57-lane chain (loan 28, recycled), at 46 it does not fit.
pub const DFOLD_MIN_POOL: usize = 47;
/// B5HUNT-SHELL P1 FALTZAPFEN (odinfree 7df3418d, ported via HARVEST-819): affine recoding of the double-fold table's
/// four controls, nine nonlinear ANF monomials instead of eleven, so the jit table fits pool 45 (the floor moves
/// 47 -> 45). Exact. Dev override `WL_DFOLD_AFFINE=0|1` (0 restores the 11-monomial table and pool 47).
pub const DFOLD_AFFINE: bool = true;
/// Floor of the affine table.
pub const DFOLD_AFFINE_MIN_POOL: usize = 45;
/// DFOLD-TIGHT (zfor-transfer 2026-11-06, codex dfold-table-basis-lead): below the affine floor, down to pool 42, the
/// double fold runs with three temporary lifetimes shortened: monomial m6 leaves the stored basis (a6 = a7^a13^a14^a15
/// on every output bit, checked per table), and c2 then u2 are measured out after enc and recomputed before enc is
/// undone. Their lanes join the table's carry pool (36 + 2 - 8 - 1 = 29 carries at pool 42). Dev OFF `WL_DFOLD_TIGHT=0`.
pub const DFOLD_TIGHT_MIN_POOL: usize = 42;
pub(crate) fn dfold_tight() -> bool {
    wl_knob("DFOLD_TIGHT", 1) != 0
}
fn dt_break() -> u8 {
    std::env::var("ZX_DT_BREAK").ok().and_then(|v| v.parse().ok()).unwrap_or(0)
}
thread_local! {
    static DFOLD_BASIS6: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
pub(crate) fn dfold_affine() -> bool {
    wl_knob("DFOLD_AFFINE", DFOLD_AFFINE as usize) != 0
}

/// The room-starved phase repair uses the shortened table that fits below
/// the inherited double-fold floor.
pub const DFOLD_PHASE_WM: usize = 54;
pub const DFOLD_PHASE_MIN_POOL: usize = 45;

pub(crate) struct DfoldPhaseScope(Option<usize>);

impl DfoldPhaseScope {
    pub(crate) fn enter(wm: usize) -> Self {
        let previous = DFOLD_PHASE_WM_OVERRIDE.with(|v| v.replace(Some(wm)));
        Self(previous)
    }
}

impl Drop for DfoldPhaseScope {
    fn drop(&mut self) {
        DFOLD_PHASE_WM_OVERRIDE.with(|v| v.set(self.0));
    }
}

fn dfold_phase_wm() -> Option<usize> {
    DFOLD_PHASE_WM_OVERRIDE.with(|v| v.get())
}

#[cfg(test)]
thread_local! { static TEST_B8_OFF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
fn basis8_on() -> bool {
    #[cfg(test)]
    if TEST_B8_OFF.with(|c| c.get()) { return false; }
    wl_knob("DFOLD_BASIS8", 1) != 0
}

fn wl_knob(name: &str, dflt: usize) -> usize {
    static M: std::sync::OnceLock<std::collections::HashMap<String, usize>> = std::sync::OnceLock::new();
    let m = M.get_or_init(|| {
        std::env::vars()
            .filter_map(|(k, v)| k.strip_prefix("WL_").and_then(|n| v.trim().parse().ok().map(|x| (n.to_string(), x))))
            .collect()
    });
    *m.get(name).unwrap_or(&dflt)
}

/// The double fold applies to this pool (else the caller runs two per-digit cells).
pub(crate) fn dfold_ok(ms: &Ms) -> bool {
    let phase_wm = dfold_phase_wm();
    let min_pool = if phase_wm.is_some() {
        DFOLD_PHASE_MIN_POOL
    } else {
        let m = wl_knob("DFOLD_MIN_POOL", if dfold_affine() { DFOLD_AFFINE_MIN_POOL } else { DFOLD_MIN_POOL });
        if dfold_affine() && dfold_tight() { m.min(DFOLD_TIGHT_MIN_POOL) } else { m }
    };
    wl_knob("DFOLD", DFOLD as usize) != 0
        && defer_low_plan()
        && ms.r.len() >= min_pool.max(8)
        && signed_wm(ms.r.len()).is_some()
}

#[cfg(test)]
fn dfold_break() -> u8 {
    std::env::var("DFOLD_BREAK").ok().and_then(|v| v.parse().ok()).unwrap_or(0)
}
#[cfg(not(test))]
fn dfold_break() -> u8 {
    0
}

/// add_table with just-in-time addend lanes (B-DFOLD): the ANF monomials (degree >= 2) are formed once as add_table's,
/// but a multi-monomial addend bit is XORed into ONE scratch lane right before its chain step and cleared right after
/// (CNOTs; again on the way down), so the pool left for carries is pool - monomials - 1. A short pool recycles a carry
/// prefix exactly as var_add_recycled (loan lanes cost one AND each).
fn add_table_jit(b: &mut B, pool: &[QubitId], t: &[QubitId], vars: &[QubitId], val: &dyn Fn(usize) -> u128) {
    let nv = vars.len();
    let na = 1usize << nv;
    let n = t.len();
    assert!(n <= 128);
    let anf = |j: usize| -> Vec<usize> {
        let mut f: Vec<u8> = (0..na).map(|a| ((val(a) >> j) & 1) as u8).collect();
        for i in 0..nv {
            for m in 0..na {
                if m & (1 << i) != 0 {
                    f[m] ^= f[m ^ (1 << i)];
                }
            }
        }
        (0..na).filter(|&m| f[m] == 1).collect()
    };
    let mut bits: Vec<Vec<usize>> = (0..n).map(anf).collect();
    let mut pool: Vec<QubitId> = pool.to_vec();
    let mut need: std::collections::BTreeSet<usize> =
        bits.iter().flatten().cloned().filter(|m| m.count_ones() >= 2).collect();
    let topbit = |m: usize| 1usize << (usize::BITS - 1 - m.leading_zeros());
    let mut stack: Vec<usize> = need.iter().cloned().collect();
    while let Some(m) = stack.pop() {
        let r = m ^ topbit(m);
        if r.count_ones() >= 2 && need.insert(r) {
            stack.push(r);
        }
    }
    let mut mono: std::collections::BTreeMap<usize, QubitId> = std::collections::BTreeMap::new();
    let var = |m: usize, mono: &std::collections::BTreeMap<usize, QubitId>| -> QubitId {
        if m == 0 { super::builder::ONE }
        else if m.count_ones() == 1 { vars[m.trailing_zeros() as usize] }
        else { mono[&m] }
    };
    let mut order: Vec<(usize, QubitId, QubitId)> = vec![];
    // DFOLD-BASIS8 (codex basis-synthesis 2026-11-06): on the affine double-fold table (support exactly
    // {3,5,6,7,9,11,13,14,15}, a6 = a7^a13^a14^a15) store m3, m5, m9, m11 and g_m = m_m ^ m6 for m = 7, 13, 14, 15 with
    // 8 ANDs; m6 is never formed. Dev OFF `WL_DFOLD_BASIS8=0` (falls back to the 10-AND DFOLD-TIGHT basis).
    const B8: [usize; 9] = [3, 5, 6, 7, 9, 11, 13, 14, 15];
    let basis8 = DFOLD_BASIS6.with(|c| c.get()) && basis8_on()
        && need.iter().cloned().eq(B8.iter().cloned());
    if basis8 {
        let has = |ms: &Vec<usize>, m: usize| ms.contains(&m);
        assert!(bits.iter().all(|ms| has(ms, 6) == (has(ms, 7) ^ has(ms, 13) ^ has(ms, 14) ^ has(ms, 15))),
            "DFOLD-BASIS8: table does not satisfy the m6 coefficient relation");
        let (x0, x1, x2, x3) = (vars[0], vars[1], vars[2], vars[3]);
        let mut q = |m: usize, mono: &mut std::collections::BTreeMap<usize, QubitId>| { let w = pool.pop().unwrap(); mono.insert(m, w); w };
        let m3 = q(3, &mut mono); b.and_c(x0, x1, m3);
        let m5 = q(5, &mut mono); b.and_c(x0, x2, m5);
        let m9 = q(9, &mut mono); b.and_c(x0, x3, m9);
        let m11 = q(11, &mut mono); b.and_c(m3, x3, m11);
        for (m, w) in [(7usize, m3), (13, m9), (15, m11)] {
            let g = q(m, &mut mono);
            b.cx(x1, w); b.and_c(w, x2, g); b.cx(x1, w);
        }
        let g14 = q(14, &mut mono);
        b.and_c(mono[&7], x3, g14);
        if dt_break() != 3 { b.cx(mono[&15], g14); }
        for ms in bits.iter_mut() { ms.retain(|&m| m != 6); }
    }
    for &m in need.iter().filter(|_| !basis8) {
        let tb = topbit(m);
        let (x, y) = (var(m ^ tb, &mono), vars[tb.trailing_zeros() as usize]);
        let q = pool.pop().unwrap();
        b.and_c(x, y, q);
        mono.insert(m, q);
        order.push((m, x, y));
    }
    // DFOLD-TIGHT basis: drop m6 from the stored basis when a6 = a7 ^ a13 ^ a14 ^ a15 on every output bit
    let mut m6pair: Option<(QubitId, QubitId, QubitId)> = None;
    if DFOLD_BASIS6.with(|c| c.get()) && !basis8 {
        let has = |ms: &Vec<usize>, m: usize| ms.contains(&m);
        let ok = [6usize, 7, 13, 14, 15].iter().all(|m| mono.contains_key(m))
            && bits.iter().all(|ms| has(ms, 6) == (has(ms, 7) ^ has(ms, 13) ^ has(ms, 14) ^ has(ms, 15)));
        assert!(ok, "DFOLD-TIGHT: table does not satisfy the m6 coefficient relation");
        let q6 = mono[&6];
        for m in [7usize, 13, 14, 15] { b.cx(q6, mono[&m]); }
        let &(_, x6, y6) = order.iter().find(|o| o.0 == 6).unwrap();
        b.and_u(x6, y6, q6);
        pool.insert(0, q6);
        for ms in bits.iter_mut() { ms.retain(|&m| m != 6); }
        m6pair = Some((x6, y6, q6));
    }
    let restore6 = |b: &mut B, mono: &std::collections::BTreeMap<usize, QubitId>| {
        if let Some((x6, y6, q6)) = m6pair {
            if dt_break() != 2 { b.and_c(x6, y6, q6); }
            for m in [7usize, 13, 14, 15] { b.cx(q6, mono[&m]); }
        }
    };
    // full basis cleanup: the BASIS8 network in reverse, else m6 restore and the monomials in reverse
    let uncompute = |b: &mut B, mono: &std::collections::BTreeMap<usize, QubitId>| {
        if basis8 {
            let (x0, x1, x2, x3) = (vars[0], vars[1], vars[2], vars[3]);
            b.cx(mono[&15], mono[&14]);
            b.and_u(mono[&7], x3, mono[&14]);
            for (m, w) in [(15usize, 11usize), (13, 9), (7, 3)] {
                let w = mono[&w];
                b.cx(x1, w);
                if dt_break() == 4 && m == 13 { b.and_u(mono[&5], x2, mono[&m]); } else { b.and_u(w, x2, mono[&m]); }
                b.cx(x1, w);
            }
            b.and_u(mono[&3], x3, mono[&11]);
            b.and_u(x0, x3, mono[&9]);
            b.and_u(x0, x2, mono[&5]);
            b.and_u(x0, x1, mono[&3]);
        } else {
            restore6(b, mono);
            for &(m, x, y) in order.iter().rev() { b.and_u(x, y, mono[&m]); }
        }
    };
    let f = pool.pop().unwrap();
    // addend source per lane: None, a qubit (one monomial), or the monomials XORed into f
    let src: Vec<Option<Vec<QubitId>>> = bits.iter().map(|ms| {
        if ms.is_empty() { None } else { Some(ms.iter().map(|&m| var(m, &mono)).collect()) }
    }).collect();
    let i0 = src.iter().position(|s| s.is_some()).expect("empty table");
    let open = |b: &mut B, s: &[QubitId]| -> QubitId {
        if s.len() == 1 {
            s[0]
        } else {
            for &q in s {
                b.cx(q, f);
            }
            f
        }
    };
    let close = |b: &mut B, s: &[QubitId]| {
        if s.len() > 1 {
            for &q in s {
                b.cx(q, f);
            }
        }
    };
    let needc = n - 1 - i0;
    let (loan, bridge) = if pool.len() >= needc { (0, n) } else {
        let loan = needc - pool.len();
        assert!(pool.len() > loan, "jit table: pool {} too short for {} carries", pool.len(), needc);
        (loan, i0 + pool.len())
    };
    if loan > 0 && super::l1_fold::enabled_at(4) && !b.is_recording() {
        let sources: Vec<Vec<QubitId>> = src.iter().map(|q| {
            let mut terms = q.clone().unwrap_or_default();
            // Public affine tables admit a constant ANF term. Borrow a real
            // source lane, retaining ONE as a Clifford X term; XOR is commutative.
            if terms.len() > 1 && terms[0] == ONE { terms.swap(0, 1); }
            terms
        }).collect();
        if super::l1_fold::borrow_xor_enabled() && loan > 1 {
            let mut expanded = pool.clone();
            expanded.push(f);
            super::l1_fold::add(b, t, &sources, &expanded, None);
        } else {
            super::l1_fold::add(b, t, &sources, &pool, Some(f));
        }
        uncompute(b, &mono);
        return;
    }
    let c = |i: usize| if i <= bridge { pool[i - i0 - 1] } else { pool[i - bridge - 1] };
    let compute = |b: &mut B, i: usize| match &src[i] {
        Some(s) => {
            let h = open(b, s);
            if i == i0 {
                b.and_c(t[i], h, c(i + 1));
            } else {
                b.cx(c(i), h);
                b.cx(c(i), t[i]);
                b.and_c(h, t[i], c(i + 1));
                b.cx(c(i), c(i + 1));
                b.cx(c(i), h);
            }
            close(b, s);
        }
        None => b.and_c(t[i], c(i), c(i + 1)),
    };
    let erase_sum = |b: &mut B, i: usize| match &src[i] {
        Some(s) => {
            let h = open(b, s);
            if i == i0 {
                b.and_u(t[i], h, c(i + 1));
                b.cx(h, t[i]);
            } else {
                b.cx(c(i), h);
                b.cx(c(i), c(i + 1));
                b.and_u(h, t[i], c(i + 1));
                b.cx(c(i), h);
                b.cx(h, t[i]);
            }
            close(b, s);
        }
        None => {
            b.and_u(t[i], c(i), c(i + 1));
            b.cx(c(i), t[i]);
        }
    };
    let top = n - 1;
    if loan == 0 {
        for i in i0..top {
            compute(b, i);
        }
    } else {
        b.begin();
        for i in i0..i0 + loan {
            compute(b, i);
        }
        let prefix = b.end();
        b.play(&prefix, false);
        for i in i0 + loan..bridge {
            compute(b, i);
        }
        b.play(&prefix, true);
        for i in bridge..top {
            compute(b, i);
        }
    }
    if top > i0 {
        b.cx(c(top), t[top]);
    }
    if let Some(s) = &src[top] {
        let h = open(b, s);
        b.cx(h, t[top]);
        close(b, s);
    }
    if loan == 0 {
        for i in (i0..top).rev() {
            erase_sum(b, i);
        }
    } else {
        for i in (bridge..top).rev() {
            erase_sum(b, i);
        }
        b.begin();
        for i in i0..i0 + loan {
            compute(b, i);
        }
        let prefix = b.end();
        b.play(&prefix, false);
        for i in (i0..bridge).rev() {
            erase_sum(b, i);
        }
    }
    uncompute(b, &mono);
}

pub fn signed_modadd_double2(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, y: &[QubitId], s1: QubitId, s2: QubitId) {
    assert!(s1 != ONE && s2 != ONE && z.len() == 256 && y.len() == 256);
    let brk = dfold_break();
    let p = ms.r.len();
    let wm = dfold_phase_wm().unwrap_or_else(|| wl_knob("DFOLD_WM", DFOLD_WM));
    let t = cmpt();
    let flip = |b: &mut B, s: QubitId, l: &[QubitId]| {
        for &q in l {
            b.cx(s, q);
        }
    };
    let k1 = ms.k;
    let (h1, k2) = (ms.r[p - 1], ms.r[p - 2]);
    let pool = &ms.r[..p - 2];
    // cell 1: raw add (flag k1), rotate, h1 off lane 0
    flip(b, s1, z);
    let paired1 = add_flag_u(b, ms, z, y);
    let e1 = FIX_PAIR_STACK.with(|st| st.borrow().len()).checked_sub(1);
    flip(b, s1, z);
    z.rotate_right(1);
    b.cx(z[0], h1);
    b.cx(h1, z[0]);
    // cell 2: raw add on the pool less (h1, k2), flag k2; rotate (h2 stays on lane 0)
    let ms2 = Ms { k: k2, r: pool.to_vec(), one: ms.one };
    flip(b, s2, z);
    DFOLD_KEY_POOL.with(|c| c.set(p));
    let paired2 = add_flag_u(b, &ms2, z, y);
    DFOLD_KEY_POOL.with(|c| c.set(0));
    flip(b, s2, z);
    assert_eq!(paired1, paired2, "double fold: one add paired, the other not");
    z.rotate_right(1);
    // D mod 16 = h2 + 2 (h1 + k2) + 4 (k1 + u2) + 8 (u1 + u2), u = k s: bit 1 = h1 ^ k2 (on h1's lane),
    // bit 2 = k1 ^ u2 ^ c1 (on c1's lane, c1 = h1 k2), bit 3 = u1 ^ u2 ^ c2 (on u1's lane, c2 = MAJ(k1, u2, c1))
    let (u1, u2, c1, c2) = (pool[p - 3], pool[p - 4], pool[p - 5], pool[p - 6]);
    let maj_in = |b: &mut B| {
        b.cx(k1, u2);
        b.cx(k1, c1);
    };
    b.and_c(k1, s1, u1);
    b.and_c(k2, s2, u2);
    b.and_c(h1, k2, c1);
    maj_in(b);
    b.and_c(u2, c1, c2);
    maj_in(b);
    b.cx(k1, c2);
    let enc = |b: &mut B| {
        b.cx(k2, h1);
        b.cx(k1, c1);
        b.cx(u2, c1);
        b.cx(u2, u1);
        if brk != 1 {
            b.cx(c2, u1);
        }
    };
    enc(b);
    // DFOLD-TIGHT: below the affine floor release c2 (= e k ^ e u ^ k u ^ k ^ u with e = the encoded c1 lane, k = k1,
    // u = u2: XOR e, k, u in, leaving (k ^ e)(u ^ e), measured out by and_u), then u2 = k2 s2 (and_u)
    let tight = p < DFOLD_AFFINE_MIN_POOL;
    assert!(!tight || dfold_affine(), "DFOLD-TIGHT needs the affine table");
    if tight {
        b.cx(c1, c2); b.cx(k1, c2); b.cx(u2, c2);
        b.cx(c1, k1); b.cx(c1, u2);
        b.and_u(k1, u2, c2);
        b.cx(c1, k1); b.cx(c1, u2);
        b.and_u(k2, s2, u2);
    }
    let mut tpool: Vec<QubitId> = pool[..p - 6].to_vec();
    if tight { tpool.push(u2); tpool.push(c2); }
    let mask = (1u128 << wm) - 1;
    let orig_val = |a: usize| -> u128 {
        let dm = (a & 15) as i128;
        let d = if dm >= 10 { dm - 16 } else { dm };
        (((C as i128) * d - (dm & 1)) / 2).rem_euclid(1i128 << wm) as u128 & mask
    };
    // P1 FALTZAPFEN: recode the four encoded D controls affinely into a basis whose table has nine nonlinear ANF
    // monomials instead of eleven; the transform is undone exactly after the jit table (constant terms use ONE)
    let affine = dfold_affine();
    if affine {
        b.cx(h1, u1);
        b.cx(c1, h1);
        b.swap(c1, u1);
        b.x(h1);
        b.x(z[0]);
    }
    let val = |a: usize| -> u128 {
        if !affine {
            return orig_val(a);
        }
        let y = (a & 15) ^ 3;
        let y1 = (y >> 1) & 1;
        let y2 = (y >> 2) & 1;
        let y3 = (y >> 3) & 1;
        let x = (y & 1) | ((y1 ^ y3) << 1) | (y3 << 2) | ((y1 ^ y2 ^ y3) << 3);
        orig_val(x)
    };
    DFOLD_BASIS6.with(|c| c.set(tight || (affine && basis8_on())));
    add_table_jit(b, &tpool, &z[1..1 + wm], &[z[0], h1, c1, u1], &val);
    DFOLD_BASIS6.with(|c| c.set(false));
    if affine {
        b.x(z[0]);
        b.x(h1);
        b.swap(c1, u1);
        b.cx(c1, h1);
        // negative control (tests only): DFOLD_BREAK=3 leaves the affine recoding half undone
        if brk != 3 {
            b.cx(h1, u1);
        }
    }
    if tight {
        // restore u2 before c2
        b.and_c(k2, s2, u2);
        b.cx(c1, k1); b.cx(c1, u2);
        b.and_c(k1, u2, c2);
        b.cx(c1, k1); b.cx(c1, u2);
        if dt_break() != 1 { b.cx(c1, c2); }
        b.cx(k1, c2); b.cx(u2, c2);
    }
    enc(b);
    b.cx(k1, c2);
    maj_in(b);
    b.and_u(u2, c1, c2);
    maj_in(b);
    b.and_u(h1, k2, c1);
    b.and_u(k2, s2, u2);
    b.and_u(k1, s1, u1);
    // u2's top CMPT lanes (lanes 257 - t..256 and lane 0 = h2), untouched by the fold
    let yt = &y[256 - t..];
    let u2top: Vec<QubitId> = z[257 - t..256].iter().copied().chain(std::iter::once(z[0])).collect();
    // erase k1: oracle [w1_top < y_top + s1] on u1's top lanes = (u2top - y_top in the s2 domain) >> 1, h1 on top
    if paired1 {
        let bit = b.fresh_bits(1)[0];
        b.hmr_to(k1, bit);
        let e = e1.expect("paired double fold without a debt entry");
        FIX_PAIR_STACK.with(|st| {
            let mut st = st.borrow_mut();
            assert!(st[e].1.is_none(), "paired overflow debt written twice");
            st[e].1 = Some(bit);
        });
    } else if pool.len() >= 2 * t - 1 {
        // two-chain oracle (2 (t - 1) ANDs under the bit): the subtract's borrow chain is formed and kept (lanes
        // hold x_i ^ c_i), the difference is exposed by CNOTs, the compare runs on its own carries, then the chain
        // is played back (measurement uncomputes)
        let (pa, pb) = pool.split_at(t - 1);
        let top = t - 1;
        b.measure_and_push(k1);
        flip(b, s2, &u2top);
        for &q in &u2top {
            b.x(q);
        }
        b.begin();
        for i in 0..top {
            if i == 0 {
                b.and_c(u2top[0], yt[0], pa[0]);
            } else {
                let ci = pa[i - 1];
                b.cx(ci, yt[i]);
                b.cx(ci, u2top[i]);
                b.and_c(yt[i], u2top[i], pa[i]);
                b.cx(ci, pa[i]);
                b.cx(ci, yt[i]);
            }
        }
        let fwd = b.end();
        b.play(&fwd, false);
        // lanes -> ~(~w2 + y) = w2 - y (s2 domain), then r1' (plain)
        let expose = |b: &mut B| {
            b.cx(pa[top - 1], u2top[top]);
            for i in 0..t {
                b.cx(yt[i], u2top[i]);
                b.x(u2top[i]);
            }
            flip(b, s2, &u2top);
        };
        expose(b);
        let mut ut1: Vec<QubitId> = u2top[1..].to_vec();
        ut1.push(h1);
        flip(b, s1, &ut1);
        for &q in &ut1 {
            b.x(q);
        }
        b.carry_phase_cin(yt, &ut1, pb, Some(s1));
        for &q in &ut1 {
            b.x(q);
        }
        flip(b, s1, &ut1);
        if brk != 2 {
            expose(b);
        }
        b.play(&fwd, true);
        for &q in &u2top {
            b.x(q);
        }
        flip(b, s2, &u2top);
        b.pop_classical();
    } else {
        let add: Vec<Option<QubitId>> = yt.iter().map(|&q| Some(q)).collect();
        b.measure_and_push(k1);
        flip(b, s2, &u2top);
        for &q in &u2top {
            b.x(q);
        }
        var_add_pool(b, &u2top, &add, pool);
        for &q in &u2top {
            b.x(q);
        }
        flip(b, s2, &u2top);
        let mut ut1: Vec<QubitId> = u2top[1..].to_vec();
        ut1.push(h1);
        flip(b, s1, &ut1);
        for &q in &ut1 {
            b.x(q);
        }
        b.carry_phase_cin(yt, &ut1, pool, Some(s1));
        for &q in &ut1 {
            b.x(q);
        }
        flip(b, s1, &ut1);
        flip(b, s2, &u2top);
        if brk != 2 {
            var_add_pool(b, &u2top, &add, pool);
        }
        flip(b, s2, &u2top);
        b.pop_classical();
    }
    // h1 back to |0>: post-fold lane 1 = y_0 ^ h1 ^ k2 (u2's lane 0 was y_0; the addend's bit 0 is D's bit 1)
    b.cx(z[1], h1);
    b.cx(y[0], h1);
    b.cx(k2, h1);
    // erase k2 as signed_modadd_double's (u2's top lanes)
    let msk2 = Ms { k: k2, r: Vec::new(), one: ms.one };
    flip(b, s2, &u2top);
    for &q in &u2top {
        b.x(q);
    }
    erase_overflow_flag(b, &msk2, yt, &u2top, pool, Some(s2), paired2);
    for &q in &u2top {
        b.x(q);
    }
    flip(b, s2, &u2top);
}

/// Legacy conservative bound retained for callers/provenance. The actual
/// merged signed tables use 3 monomials + 6 functions + 65 carries (double),
/// or 3 + 5 + 65 + one reserved hq (halve). Pure fold4 uses11+8+63=82.
pub const TABLE_POOL: usize = 90;
pub const SIGNED_TABLE_POOL: usize = 74;
pub const FOUR_BIT_TABLE_POOL: usize = 82;

// ---------------------------------------------------------------- O1 U11: k-bit Montgomery scale blocks
/// Largest block: W = 61 S (lanes 4..k+10 of the window) must not overlap S 2^32 (lanes 32..32+k).
const MONT_KMAX: usize = 22;
/// Carry headroom of a block's window above its addend Y = S (c - 1) < 2^(32+k): 31 lanes, as fold4's.
const MONT_HEAD: usize = 31;

/// Signed binary digits (NAF) of 977^-1 mod 2^k, LSB first, with their positions.
pub(crate) fn mont_naf(k: usize) -> Vec<(usize, i8)> {
    let m = 1u64 << k;
    // 977^-1 mod 2^k by Newton iteration on odd 977
    let mut u: u64 = 1;
    for _ in 0..6 {
        u = u.wrapping_mul(2u64.wrapping_sub(977u64.wrapping_mul(u))) & (m - 1);
    }
    assert_eq!(977u64.wrapping_mul(u) & (m - 1), 1);
    let mut d = vec![];
    let (mut n, mut j) = (u as i64, 0usize);
    while n != 0 {
        if n & 1 == 1 {
            let z = 2 - (n & 3);
            d.push((j, z as i8));
            n -= z;
        }
        n >>= 1;
        j += 1;
    }
    d.retain(|&(j, _)| j < k);
    d
}

/// Window lanes of a k-bit block (from lane 4): Y's 28 + k lanes plus the headroom.
fn mont_win(k: usize) -> usize {
    28 + k + ls2k("MONT_HEAD", MONT_HEAD)
}

/// Pool lanes a k-bit block needs: S (k), W (k + 6) and the window's carries.
pub(crate) fn mont_pool(k: usize) -> usize {
    k + (k + 6) + mont_win(k) - 1
}

/// Expected Toffoli of a k-bit block (halving or doubling), as emitted below.
pub(crate) fn mont_cost(k: usize, double: bool) -> usize {
    let s: usize = mont_naf(k).iter().filter(|&&(j, _)| j > 0).map(|&(j, _)| k - j - 1).sum();
    let w = 2 * k + 2;
    s + 2 * w + (mont_win(k) - 1) + if double { k - 1 } else { 0 }
}


// R24 C73: self-quotient REDC. The final low k output lanes themselves
// hold m = z/c mod 2^k. Four column-interleaved rows subtract (c-1)m,
// using c-1 = 2^4 - 2^6 + 2^10 + 2^32. No new owner is allocated.
// Guard 32 is above the largest operand bit. The dropped window boundary
// remains an inherited approximation, admitted by total rate, not containment.
#[derive(Clone, Copy, Debug)]
struct RedcRec {
    col: usize,
    x: QubitId,
    o: Option<QubitId>,
    ci: Option<QubitId>,
    co: Option<QubitId>,
    neg: bool,
}

fn redc_plan(z: &[QubitId], pool: &[QubitId], k: usize) -> Vec<RedcRec> {
    assert_eq!(z.len(),256);
    assert!((23..=128).contains(&k));
    assert!(pool.len()>=redc_pool(k));
    let rec=redc_plan_general(z,pool,k,[4,6,10,32],ls2k("REDC_GUARD",32));
    assert_eq!(rec.iter().filter(|r|r.co.is_some()).count(),redc_pool(k));
    rec
}

fn redc_plan_general(z:&[QubitId],pool:&[QubitId],k:usize,shifts:[usize;4],guard:usize)->Vec<RedcRec> {
    let top=(k+shifts[3]+guard+1).min(z.len());
    let mut carry=[None;4];
    let mut dead=[false;4];
    let mut rec=Vec::new();
    let mut used=0;
    for col in 0..top {
        let mut feed=[None;4];
        for (at,a,d) in [(k+shifts[2],0,2),(k+shifts[3],2,3)] {
            if col==at {feed[d]=carry[a];carry[a]=None;dead[a]=true;}
        }
        for (row,(neg,shift)) in shifts.into_iter().enumerate().map(|(r,sh)|(r,(r!=1,sh))) {
            if dead[row] {continue;}
            let own=(col>=shift && col-shift<k).then(||z[col-shift]);
            if feed[row].is_some() {assert!(own.is_none());}
            let o=feed[row].or(own);
            if o.is_none() && carry[row].is_none() {continue;}
            let co=if col+1<top {let q=pool[used];used+=1;Some(q)} else {None};
            rec.push(RedcRec{col,x:z[col],o,ci:carry[row],co,neg});
            carry[row]=co;
        }
    }
    rec
}

fn redc_pool(k: usize) -> usize {4*k+118}

fn redc_emit(b:&mut B, rec:&[RedcRec]) {
    // Compute all carries, retaining their exact affine reconstruction inputs.
    for r in rec {
        if r.neg {b.x(r.x);}
        match (r.o,r.ci,r.co) {
            (Some(o),Some(ci),Some(co))=>{
                b.cx(ci,r.x);b.cx(ci,o);b.and_c(r.x,o,co);
                b.cx(ci,co);b.cx(ci,o);b.cx(o,r.x);
            },
            (Some(o),None,Some(co))=>{b.and_c(r.x,o,co);b.cx(o,r.x);},
            (None,Some(ci),Some(co))=>{b.and_c(r.x,ci,co);b.cx(ci,r.x);},
            (o,ci,None)=>{if let Some(q)=o {b.cx(q,r.x);}if let Some(q)=ci {b.cx(q,r.x);}},
            _=>unreachable!(),
        }
        if r.neg {b.x(r.x);}
    }
    for (i,r) in rec.iter().enumerate().rev() {
        let Some(co)=r.co else {continue;};
        // Later rows in the same column changed x by these affine updates.
        let later=&rec[i+1..];
        for s in later.iter().take_while(|s|s.col==r.col) {
            if let Some(q)=s.o {b.cx(q,r.x);}if let Some(q)=s.ci {b.cx(q,r.x);}
        }
        if r.neg {b.x(r.x);}
        match (r.o,r.ci) {
            (Some(o),Some(ci))=>{
                b.cx(o,r.x);b.cx(ci,o);b.cx(ci,co);b.and_u(r.x,o,co);
                b.cx(ci,o);b.cx(o,r.x);
            },
            (Some(o),None)=>{b.cx(o,r.x);b.and_u(r.x,o,co);b.cx(o,r.x);},
            (None,Some(ci))=>{b.cx(ci,r.x);b.and_u(r.x,ci,co);b.cx(ci,r.x);},
            _=>unreachable!(),
        }
        if r.neg {b.x(r.x);}
        for s in later.iter().take_while(|s|s.col==r.col) {
            if let Some(q)=s.o {b.cx(q,r.x);}if let Some(q)=s.ci {b.cx(q,r.x);}
        }
    }
}

fn redc_halve_k(b:&mut B,pool:&[QubitId],z:&mut Vec<QubitId>,k:usize) {
    redc_emit(b,&redc_plan(z,pool,k));
    z.rotate_left(k);
}

fn redc_double_k(b:&mut B,pool:&[QubitId],z:&mut Vec<QubitId>,k:usize) {
    z.rotate_right(k);
    b.begin();
    redc_emit(b,&redc_plan(z,pool,k));
    let rec=b.end();
    b.play(&rec,true);
}

/// Block plan for 2^-n (2^n) scaling: sizes 1 (one fold), 4 (fold4) or k in 5..=22 (Montgomery block), by DP on the
/// costs above. None when the pool cannot hold the smallest Montgomery block.
pub(crate) fn mont_plan(n: usize, pool: usize, double: bool) -> Option<Vec<usize>> {
    if pool < mont_pool(5) {
        return None;
    }
    let mut best = vec![(0usize, 0usize); n + 1];
    for i in 1..=n {
        let mut opt = (best[i - 1].0 + 60, 1);
        if i >= 4 && pool >= FOUR_BIT_TABLE_POOL {
            opt = opt.min((best[i - 4].0 + 74, 4));
        }
        for k in 5..=MONT_KMAX.min(i) {
            if pool >= mont_pool(k) {
                opt = opt.min((best[i - k].0 + mont_cost(k, double), k));
            }
        }
        for k in 23..=128.min(i) {
            if pool >= redc_pool(k) {
                opt = opt.min((best[i-k].0+redc_pool(k),k));
            }
        }
        best[i] = opt;
    }
    let mut plan = vec![];
    let mut i = n;
    while i > 0 {
        plan.push(best[i].1);
        i -= best[i].1;
    }
    Some(plan)
}

/// w = 61 s mod 2^(k+6) into clean w (s + s<<6 - s<<2), recorded.
fn mont_w(b: &mut B, s: &[QubitId], w: &[QubitId], pool: &[QubitId]) -> Vec<super::builder::G> {
    let k = s.len();
    assert_eq!(w.len(), k + 6);
    b.begin();
    for j in 0..k {
        b.cx(s[j], w[j]);
    }
    let a6: Vec<Option<QubitId>> = s.iter().map(|&q| Some(q)).collect();
    var_add_pool(b, &w[6..k + 6], &a6, pool);
    let mut a2: Vec<Option<QubitId>> = s.iter().map(|&q| Some(q)).collect();
    a2.extend([None; 4]);
    for &q in &w[2..k + 6] {
        b.x(q);
    }
    var_add_pool(b, &w[2..k + 6], &a2, pool);
    for &q in &w[2..k + 6] {
        b.x(q);
    }
    b.end()
}

/// t +=/-= d * (src << j) mod 2^|t| over t[j..] (d = +-1), src truncated to the lanes above j.
fn mont_term(b: &mut B, t: &[QubitId], src: &[QubitId], j: usize, d: i8, pool: &[QubitId]) {
    let k = t.len();
    let add: Vec<Option<QubitId>> = src[..k - j].iter().map(|&q| Some(q)).collect();
    if d < 0 {
        for &q in &t[j..] {
            b.x(q);
        }
    }
    var_add_pool(b, &t[j..], &add, pool);
    if d < 0 {
        for &q in &t[j..] {
            b.x(q);
        }
    }
}

/// z[4..4+win) +=/-= Y, Y = 16 w + 2^32 s (disjoint lanes).
fn mont_window(b: &mut B, z: &[QubitId], s: &[QubitId], w: &[QubitId], pool: &[QubitId], sub: bool) {
    let k = s.len();
    let win = mont_win(k);
    let t = &z[4..4 + win];
    let mut add: Vec<Option<QubitId>> = vec![None; win];
    for (j, &q) in w.iter().enumerate() {
        add[j] = Some(q);
    }
    for (j, &q) in s.iter().enumerate() {
        assert!(add[28 + j].is_none());
        add[28 + j] = Some(q);
    }
    if sub {
        for &q in t {
            b.x(q);
        }
    }
    var_add_pool(b, t, &add, pool);
    if sub {
        for &q in t {
            b.x(q);
        }
    }
}

/// z <- 2^-k z mod p (k-bit Montgomery reduction): S = 977^-1 z_low mod 2^k (so S c = z_low mod 2^k), z -= S (c - 1)
/// = 16 (61 S) + 2^32 S over the window (lanes 0..k then hold S), S cleared from those lanes, which relabel to the top:
/// (z + S p) / 2^k. Exact for z in [0, p) except a window borrow drop (<= 2^-31) and z < S c (~2^-200).
pub(crate) fn mont_halve_k(b: &mut B, pool: &[QubitId], z: &mut Vec<QubitId>, k: usize) {
    assert!((5..=MONT_KMAX).contains(&k) && pool.len() >= mont_pool(k));
    let (s, rest) = pool.split_at(k);
    let (w, carries) = rest.split_at(k + 6);
    let naf = mont_naf(k);
    assert_eq!(naf[0], (0, 1));
    for j in 0..k {
        b.cx(z[j], s[j]);
    }
    for &(j, d) in &naf[1..] {
        mont_term(b, s, &z[..k], j, d, carries);
    }
    let rw = mont_w(b, s, w, carries);
    b.play(&rw, false);
    mont_window(b, z, s, w, carries, true);
    b.play(&rw, true);
    for j in 0..k {
        b.cx(z[j], s[j]);
    }
    z.rotate_left(k);
}

/// z <- 2^k z mod p: the top k lanes H relabel to the bottom (2^k z_low + H), S = H copied, += 16 (61 S) + 2^32 S over the
/// window (H c in all), then S -= 977^-1 (lanes 0..k = 977 H mod 2^k) mod 2^k = 0.
pub(crate) fn mont_double_k(b: &mut B, pool: &[QubitId], z: &mut Vec<QubitId>, k: usize) {
    assert!((5..=MONT_KMAX).contains(&k) && pool.len() >= mont_pool(k));
    let (s, rest) = pool.split_at(k);
    let (w, carries) = rest.split_at(k + 6);
    z.rotate_right(k);
    for j in 0..k {
        b.cx(z[j], s[j]);
    }
    let rw = mont_w(b, s, w, carries);
    b.play(&rw, false);
    mont_window(b, z, s, w, carries, false);
    b.play(&rw, true);
    for &(j, d) in &mont_naf(k) {
        mont_term(b, s, &z[..k], j, -d, carries);
    }
}

/// z <- 2^n z mod p (four at a time).
pub fn mod_double_n(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, n: usize) {
    // S5a scales before the next 256-lane output is allocated. Ms caps its
    // own carry bank at 256; use the remaining room under the actual cap.
    // The overflow flag is clean on entry and unused by scale blocks.
    if n >= 23 && ms.r.len() >= redc_pool(23) {
        let extra=b.alloc_n(super::pointadd_lilypad::peak().saturating_sub(b.live) as usize);
        let mut pool=ms.r.clone();pool.push(ms.k);pool.extend_from_slice(&extra);
        let plan=mont_plan(n,pool.len(),true).unwrap();
        for k in plan {
            match k {
                1=>mod_double(b,ms,z),
                4=>mod_double4(b,ms,z),
                k if k>MONT_KMAX=>redc_double_k(b,&pool,z,k),
                _=>mont_double_k(b,&pool,z,k),
            }
        }
        b.free_n(&extra);
        return;
    }
    if let Some(plan) = mont_plan(n, ms.r.len(), true) {
        for k in plan {
            match k {
                1 => mod_double(b, ms, z),
                4 => mod_double4(b, ms, z),
                k if k > MONT_KMAX => redc_double_k(b, &ms.r, z, k),
                _ => mont_double_k(b, &ms.r, z, k),
            }
        }
        return;
    }
    if ms.r.len() < FOUR_BIT_TABLE_POOL {
        for _ in 0..n {
            mod_double(b, ms, z);
        }
        return;
    }
    for _ in 0..n / 4 {
        mod_double4(b, ms, z);
    }
    for _ in 0..n % 4 {
        mod_double(b, ms, z);
    }
}

/// z <- 2^-n z mod p (four at a time).
pub fn mod_halve_n(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, n: usize) {
    // Scale blocks do not use the clean overflow flag.
    let mut pool=ms.r.clone();pool.push(ms.k);
    if let Some(plan) = mont_plan(n, pool.len(), false) {
        for k in plan {
            match k {
                1 => mod_halve(b, ms, z),
                4 => mod_halve4(b, ms, z),
                k if k > MONT_KMAX => redc_halve_k(b, &pool, z, k),
                _ => mont_halve_k(b, &pool, z, k),
            }
        }
        return;
    }
    if ms.r.len() < FOUR_BIT_TABLE_POOL {
        for _ in 0..n {
            mod_halve(b, ms, z);
        }
        return;
    }
    for _ in 0..n / 4 {
        mod_halve4(b, ms, z);
    }
    for _ in 0..n % 4 {
        mod_halve(b, ms, z);
    }
}

/// z <- 2 z mod p in place (relabel z[0] <- old top bit h, then add h (c - 1); c - 1 is even so lane 0 keeps h).
pub fn mod_double(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>) {
    let top = z.pop().unwrap();
    z.insert(0, top);
    let h = z[0];
    fold_add(b, ms, z, 1, Some(h), C - 1);
}

/// Inverse of mod_double (z <- z / 2 mod p).
pub fn mod_halve(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>) {
    let h = z[0];
    fold_sub(b, ms, z, 1, Some(h), C - 1);
    let low = z.remove(0);
    z.push(low);
}

/// z += ctl y mod 2^n and k ^= ctl & carry_out (y restored). The low P lanes (P = pool size, < n) keep logical-AND
/// carries on the pool (2 Toffoli a lane: carry, controlled sum bit), the rest is a Cuccaro ladder whose carry-in is
/// the pool's top carry (3 a lane); the carry out is read between its two passes.
fn ctrl_add_flag(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId], ctl: QubitId) {
    if super::chunked::try_add(b, y, z, ctl, Some(ms.k), &ms.r) {
        return;
    }
    use super::arith::{down_m, up_m, Dm};
    let n = z.len();
    let pn = ms.r.len().min(n - 2);
    let c = &ms.r;
    // low part forward: c[i] = carry into lane i + 1 in pool[i]
    for i in 0..pn {
        if i == 0 {
            b.and_c(y[0], z[0], c[0]);
        } else {
            b.cx(c[i - 1], y[i]);
            b.cx(c[i - 1], z[i]);
            b.and_c(y[i], z[i], c[i]);
            b.cx(c[i - 1], c[i]);
        }
    }
    // high part: Cuccaro with carry-in c[pn - 1]
    let (th, sh) = (&z[pn..], &y[pn..]);
    let up = up_m(b, th, sh, c[pn - 1], false);
    let dn = down_m(b, th, sh, c[pn - 1], Dm::Cond(ctl), false);
    b.play(&up, false);
    b.ccx(ctl, sh[sh.len() - 1], ms.k);
    b.play(&dn, false);
    // low part backward: uncompute each carry by measurement, then the controlled sum bit
    for i in (0..pn).rev() {
        if i == 0 {
            b.and_u(y[0], z[0], c[0]);
            b.ccx(ctl, y[0], z[0]);
        } else {
            b.cx(c[i - 1], c[i]);
            b.and_u(y[i], z[i], c[i]);
            b.cx(c[i - 1], z[i]);
            b.ccx(ctl, y[i], z[i]);
            b.cx(c[i - 1], y[i]);
        }
    }
}

/// t += ctl a mod 2^n (a restored). The low lanes (as many as `pool` has, < n) keep logical-AND carries on the pool
/// (2 Toffoli a lane), the lanes above a Cuccaro ladder whose carry-in is the pool's top carry (3 a lane); the top
/// lane takes the sum bit only (1). No pool: Takahashi-Tani-Kunihiro.
pub fn ctrl_add_pool(b: &mut B, a: &[QubitId], t: &[QubitId], ctl: QubitId, pool: &[QubitId]) {
    if super::chunked::try_add(b, a, t, ctl, None, pool) {
        return;
    }
    use super::arith::{down_m, ttk_add, up_m, Dm};
    let n = t.len();
    assert!(n >= 2 && a.len() == n);
    let pn = pool.len().min(n - 1);
    if pn == 0 {
        ttk_add(b, a, t, Some(ctl), None);
        return;
    }
    let c = pool;
    for i in 0..pn {
        if i == 0 {
            b.and_c(a[0], t[0], c[0]);
        } else {
            b.cx(c[i - 1], a[i]);
            b.cx(c[i - 1], t[i]);
            b.and_c(a[i], t[i], c[i]);
            b.cx(c[i - 1], c[i]);
        }
    }
    // lanes pn..n-1: Cuccaro, the carry into the top lane ends in a[n - 2]
    let (th, sh) = (&t[pn..n - 1], &a[pn..n - 1]);
    if !th.is_empty() {
        let up = up_m(b, th, sh, c[pn - 1], false);
        b.play(&up, false);
    }
    let ct = if th.is_empty() { c[pn - 1] } else { a[n - 2] };
    b.cx(ct, a[n - 1]);
    b.ccx(ctl, a[n - 1], t[n - 1]);
    b.cx(ct, a[n - 1]);
    if !th.is_empty() {
        let dn = down_m(b, th, sh, c[pn - 1], Dm::Cond(ctl), false);
        b.play(&dn, false);
    }
    for i in (0..pn).rev() {
        if i == 0 {
            b.and_u(a[0], t[0], c[0]);
            b.ccx(ctl, a[0], t[0]);
        } else {
            b.cx(c[i - 1], c[i]);
            b.and_u(a[i], t[i], c[i]);
            b.cx(c[i - 1], t[i]);
            b.ccx(ctl, a[i], t[i]);
            b.cx(c[i - 1], a[i]);
        }
    }
}

/// add_flag_u with the low P lanes on pool carries (1 Toffoli a lane) and a Cuccaro ladder (2 a lane) above, whose
/// carry-in is the pool's top carry; the carry out is copied out between its two passes.
fn add_flag_u_hybrid(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId]) {
    use super::arith::{down_m, up_m, Dm};
    let n = z.len();
    let pn = ms.r.len().min(n - 2);
    let c = &ms.r;
    for i in 0..pn {
        if i == 0 {
            b.and_c(y[0], z[0], c[0]);
        } else {
            b.cx(c[i - 1], y[i]);
            b.cx(c[i - 1], z[i]);
            b.and_c(y[i], z[i], c[i]);
            b.cx(c[i - 1], c[i]);
        }
    }
    let (th, sh) = (&z[pn..], &y[pn..]);
    let up = up_m(b, th, sh, c[pn - 1], false);
    let dn = down_m(b, th, sh, c[pn - 1], Dm::Sum, false);
    b.play(&up, false);
    b.cx(sh[sh.len() - 1], ms.k);
    b.play(&dn, false);
    for i in (0..pn).rev() {
        if i == 0 {
            b.and_u(y[0], z[0], c[0]);
            b.cx(y[0], z[0]);
        } else {
            b.cx(c[i - 1], c[i]);
            b.and_u(y[i], z[i], c[i]);
            b.cx(c[i - 1], z[i]);
            b.cx(y[i], z[i]);
            b.cx(c[i - 1], y[i]);
        }
    }
}

/// MICRO-SHELL M-017 (BELOW-WM-DEFER): a paired compute add (fix_pair save) runs a chunk plan whose only erased
/// boundary is a short first chunk: chunk 1 may take p - 1 lanes (a deferred boundary needs no erase temps, so chunk j
/// takes up to p - j lanes, the last p + 2 - nch), so chunk 0 needs only DEFER_MIN - (p - 1) lanes for every later
/// boundary to sit at or above WM (the C58 contract: the fold between compute and repay moves only lanes < WM). The
/// repay (its own ordinary plan) applies each debt at the carry into that lane, chunk-internal or held. Chunk 0's
/// local erase is an exact compare over <= CHUNK_ERASE_TOP lanes instead of a truncated one. Dev override
/// `MS_DEFER_LOW=0|1`, `MS_DEFER_MIN=<lane>` (inert in the official empty environment).
pub const DEFER_LOW_PLAN: bool = true;
/// Lowest deferred boundary of the paired plan (WM: the existing C58 contract).
pub const DEFER_MIN: usize = WM;

fn defer_low_plan() -> bool {
    static V: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *V.get_or_init(|| match std::env::var("MS_DEFER_LOW") { Ok(v) => v.trim() == "1", Err(_) => DEFER_LOW_PLAN })
}

/// B5HUNT-SHELL DEFER-FLOOR (a priced approximation, not exact; Matt-approved for the composite): the lowest chunk
/// boundary a paired compute defers as a debt. The receiver kept the pre-LS-2 fold window WM = 66; today's folds touch
/// lanes < 57 (per-digit) / < 59 (DFOLD), so a debt at lane >= 59 is met by the repay unless the fold delta (< 2^35)
/// flips the low-lane compare (~2^-24 per site at 59 vs ~2^-32 at 66; model ~+0.07 Lambda). Each lane lower shortens
/// the paired adds' local chunk-0 erase by one lane (-256 T raw per lane over both phase repairs; 66 -> 59: -1,792).
/// Dev override `WL_DEFER_FLOOR=<lane>` (66 restores the receiver).
pub const DEFER_FLOOR: usize = 59;
fn defer_floor() -> usize {
    static V: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *V.get_or_init(|| std::env::var("WL_DEFER_FLOOR").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(DEFER_FLOOR))
}

fn defer_min() -> usize {
    // negative control (test only): MS_BREAK=17 defers a boundary at lane 8, where the overflow fold c = 2^32 + 977 moves the carry (C58 violated)
    if cfg!(test) && std::env::var("MS_BREAK").map_or(false, |v| v == "17") {
        return 8;
    }
    static V: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *V.get_or_init(|| std::env::var("MS_DEFER_MIN").ok().and_then(|v| v.parse().ok()).unwrap_or(defer_floor()).max(defer_floor()))
}

/// The paired-save plan (bounds) for an n-lane add on a p-lane pool, or None where it does not apply.
fn paired_save_plan(n: usize, p: usize) -> Option<Vec<usize>> {
    let thr = defer_min();
    if p < 4 || n <= thr || p <= thr / 2 + 1 {
        return None;
    }
    // chunk 0 ends at thr itself (deferred) when the pool allows, else just below so chunk 1 ends at thr
    let l0 = if p > thr { thr } else { thr - (p - 1) };
    let mut bounds = vec![0usize, l0];
    let mut rest = n - l0;
    let mut j = 1;
    loop {
        // chunk j as the last one (nch = j + 1): at most p + 2 - nch lanes
        if rest <= p + 1 - j {
            bounds.push(n);
            return Some(bounds);
        }
        let l = p + 1 - j;
        if l < 2 {
            return None;
        }
        rest -= l;
        bounds.push(bounds[j] + l);
        j += 1;
    }
}

/// z += y mod 2^n and k = carry_out (k clean on entry, y restored), uncontrolled, every lane a logical-AND carry (1
/// Toffoli). The carry out is formed directly on k. With a pool shorter than n - 1 the ladder runs in chunks of at
/// most P - j - 1 lanes (j = chunk index): each chunk's sums are written at once and its carry out is held on a
/// reserved pool lane as the next chunk's carry-in; after the last chunk the held carries are erased top-down by X
/// measurement, with the exact compare [z' < y + carry-in] over their chunk as the phase oracle under the measured
/// bit (half the chunk's ANDs on average).
fn add_flag_u(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId]) -> bool {
    let n = z.len();
    let p = ms.r.len();
    if p * (p + 1) / 2 + p < n || NOCHUNK.with(|c| c.get()) {
        add_flag_u_hybrid(b, ms, z, y);
        return false;
    }
    // fewest chunks: chunk 0 takes at most p lanes; chunk j >= 1 (< nch - 1) takes at most p - j + 1 lanes
    // (using ms.k as the top temp carry during forward ladder and 1 Cuccaro MAJ/UMA lane in carry_erase_cin!);
    // the last chunk takes at most p - nch + 2 lanes (nch - 1 held carries, its carry out on k).
    let ch_cap = |j: usize| if j == 0 { p } else { p + 1 - j };
    let last_cap = |nch: usize| p + 2 - nch;
    let mut nch = 1;
    while (0..nch - 1).map(&ch_cap).sum::<usize>() + last_cap(nch) < n {
        nch += 1;
    }
    let mut rest = n - last_cap(nch).min(n);
    let mut bounds = vec![0usize];
    for j in 0..nch - 1 {
        let l = rest.min(ch_cap(j));
        assert!(l > 0);
        bounds.push(bounds[j] + l);
        rest -= l;
    }
    bounds.push(n);
    // average Toffoli: chunked n + sum of half the erased chunks; hybrid (Gidney low lanes, Cuccaro rest) 2n - pn
    let chunked2 = 2 * n + (bounds[nch - 1] - bounds[0]);
    let pn = p.min(n - 2);
    if NOCHUNK.with(|c| c.get()) || 2 * (2 * n - pn) <= chunked2 {
        add_flag_u_hybrid(b, ms, z, y);
        return false;
    }
    let paired = fix_pair_save_this_add();
    // MICRO-SHELL M-017: a paired compute takes its own plan (one short erased chunk below WM, every later boundary
    // deferred); the repay matches each debt at the carry into its lane wherever its own plan forms it
    let defer_low = defer_low_plan();
    let (nch, bounds) = match paired_save_plan(n, p) {
        Some(pb) if paired && defer_low => (pb.len() - 1, pb),
        _ => (nch, bounds),
    };
    // B-DFOLD: a double-fold's second add runs on a pool two lanes short (held h1 and flag); its key names the cell's
    // pool, which the halving repay uses (with the M-017 plan the repay matches debts lane by lane, any plan)
    let kp = DFOLD_KEY_POOL.with(|c| c.get());
    let shape: FixPairKey = (n, if kp != 0 { kp } else { p }, if defer_low { Vec::new() } else { bounds.clone() });
    if paired {
        FIX_PAIR_STACK.with(|st| st.borrow_mut().push((Vec::new(), None)));
        FIX_PAIR_KEYS.with(|keys| keys.borrow_mut().push(shape.clone()));
    }
    let debts = if FIX_PAIR_MODE.with(|m| m.get()) == 2 {
        let debts = FIX_PAIR_STACK.with(|st| st.borrow_mut().pop())
            .expect("paired repay encountered a chunked add with an empty debt stack");
        let key = FIX_PAIR_KEYS.with(|keys| keys.borrow_mut().pop())
            .expect("paired repay encountered an empty key stack");
        assert_eq!(key, shape, "paired fix-product add shape differs between compute and repay");
        Some(debts)
    } else {
        None
    };
    let repaid = std::cell::Cell::new(0usize);
    let repay = |b: &mut B, pos: usize, q: QubitId| {
        if let Some((carry_debts, overflow_debt)) = &debts {
            for &(debt_pos, bit) in carry_debts {
                if debt_pos == pos {
                    #[cfg(test)]
                    let skip = FIX_PAIR_TEST_NO_REPAY.with(|v| v.get());
                    #[cfg(not(test))]
                    let skip = false;
                    if !skip {
                        b.z_if(q, bit);
                    }
                    repaid.set(repaid.get() + 1);
                }
            }
            if pos == n {
                if let Some(bit) = overflow_debt {
                    #[cfg(test)]
                    let skip = FIX_PAIR_TEST_NO_REPAY.with(|v| v.get());
                    #[cfg(not(test))]
                    let skip = false;
                    if !skip {
                        b.z_if(q, *bit);
                    }
                    repaid.set(repaid.get() + 1);
                }
            }
        }
    };
    let h = |j: usize| ms.r[p - j];
    for ch in 0..nch {
        let (lo, hi) = (bounds[ch], bounds[ch + 1]);
        let last = ch + 1 == nch;
        let cin = if ch == 0 { None } else { Some(h(ch)) };
        // carry into lane i (lo < i <= hi); the carry out (i = n) is formed on k
        let cr = |i: usize| if i == hi && !last { h(ch + 1) } else if i == n { ms.k } else if !last && i - lo - 1 == p - ch - 1 { ms.k } else { ms.r[i - lo - 1] };
        let ci = |i: usize| if i == lo { cin } else { Some(cr(i)) };
        for i in lo..hi {
            match ci(i) {
                None => b.and_c(y[i], z[i], cr(i + 1)),
                Some(c) => {
                    b.cx(c, y[i]);
                    b.cx(c, z[i]);
                    b.and_c(y[i], z[i], cr(i + 1));
                    b.cx(c, cr(i + 1));
                }
            }
            if i + 1 == hi || (defer_low && debts.is_some()) {
                repay(b, i + 1, cr(i + 1));
            }
        }
        if last {
            if let Some((carry_debts, overflow_debt)) = &debts {
                assert_eq!(
                    repaid.get(),
                    carry_debts.len() + usize::from(overflow_debt.is_some()),
                    "paired fix-product debts were not all consumed",
                );
            }
        }
        for i in (lo..hi).rev() {
            // a chunk's carry out stays: held for the next chunk, or (last chunk) on k
            let keep = i + 1 == hi;
            match ci(i) {
                None => {
                    if !keep {
                        b.and_u(y[i], z[i], cr(i + 1));
                    }
                    b.cx(y[i], z[i]);
                }
                Some(c) => {
                    if !keep {
                        b.cx(c, cr(i + 1));
                        b.and_u(y[i], z[i], cr(i + 1));
                    }
                    b.cx(c, z[i]);
                    b.cx(y[i], z[i]);
                    b.cx(c, y[i]);
                }
            }
        }
    }
    for ch in (1..nch).rev() {
        let (lo, hi) = (bounds[ch - 1], bounds[ch]);
        let cin = if ch == 1 { None } else { Some(h(ch - 1)) };
        // C58: a fold between compute and repay can change low carry values.
        // Discharge every boundary inside the inherited 66-lane fold locally,
        // using the exact original carry oracle, rather than deferring its phase.
        // Higher boundaries and overflow retain their inherited pairing contract.
        if paired && hi >= if defer_low { defer_min().min(WM) } else { WM } {
            let bit = b.fresh_bits(1)[0];
            b.hmr_to(h(ch), bit);
            FIX_PAIR_STACK.with(|st| {
                st.borrow_mut().last_mut().expect("missing paired debt entry").0.push((hi, bit));
            });
            continue;
        }
        // LS-1: top-T compare (see CHUNK_ERASE_TOP); the carry-in only decides top-T ties, so it is dropped
        let tt = chunk_erase_top();
        let (l, cin) = if tt > 0 && hi - lo > tt { (hi - tt, None) } else { (lo, cin) };
        #[cfg(test)]
        if l != lo {
            TEST_CET_COUNT.with(|c| c.set(c.get() + 1));
        }
        for &q in &z[l..hi] {
            b.x(q);
        }
        let avail = p - ch;
        let take = avail.min((hi - l).saturating_sub(1));
        b.carry_erase_cin(&y[l..hi], &z[l..hi], super::builder::ONE, h(ch), &ms.r[..take], cin);
        for &q in &z[l..hi] {
            b.x(q);
        }
    }
    paired
}

/// z <- z + (-1)^s y mod p; `s` (a qubit outside z and y) subtracts where it is 1 (None: add). No quantum control
/// on the ladder: a subtraction runs as ~(~z + y). In the complemented domain w the overflow k of ~z + y folds +c as
/// for an add (~(~z + y - 2^256 + c) = z - y + p), and k = [w < y + s c] exactly; the 32-lane erase compares
/// w_top < y_top + s, so ties (z near 0 when subtracting) count as a borrow and the approximation misses only for z
/// within 2^-32 p of p (as an add's for z near p).
pub fn signed_modadd(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId], s: Option<QubitId>) {
    let flip = |b: &mut B| {
        if let Some(q) = s {
            for &l in z {
                b.cx(q, l);
            }
        }
    };
    flip(b);
    let paired = add_flag_u(b, ms, z, y);
    fold_add(b, ms, z, 0, Some(ms.k), C);
    let ck = cmpt().min(ms.r.len());
    let zt = &z[256 - ck..];
    let yt = &y[256 - ck..];
    for &q in zt {
        b.x(q);
    }
    erase_overflow_flag(b, ms, yt, zt, &ms.r, s, paired);
    for &q in zt {
        b.x(q);
    }
    flip(b);
}

/// t += sext(a) mod 2^|t| (a two's complement, |a| <= |t|, a restored), uncontrolled: logical-AND carries on `pool`
/// (>= |t| - 1). The lanes above a take carry - sign as ~(~u + (carry ^ sign)) (complemented where the sign is set).
pub fn add_sext(b: &mut B, a: &[QubitId], t: &[QubitId], pool: &[QubitId]) {
    let (la, lt) = (a.len(), t.len());
    assert!(la >= 2 && lt >= la && pool.len() + 1 >= lt);
    let c = pool;
    let u = &t[la..];
    let sg = a[la - 1];
    for &q in u {
        b.cx(sg, q);
    }
    for i in 0..la {
        if i == 0 {
            b.and_c(a[0], t[0], c[0]);
        } else if i + 1 < la || !u.is_empty() {
            b.cx(c[i - 1], a[i]);
            b.cx(c[i - 1], t[i]);
            b.and_c(a[i], t[i], c[i]);
            b.cx(c[i - 1], c[i]);
        }
    }
    if !u.is_empty() {
        // carry-in of u: c[la - 1] ^ sign (sign = a[la - 1] ^ c[la - 2] here)
        let d = c[la - 1];
        b.cx(a[la - 1], d);
        b.cx(c[la - 2], d);
        let e = |j: usize| if j == 0 { d } else { c[la - 1 + j] };
        for j in 0..u.len() - 1 {
            b.and_c(u[j], e(j), e(j + 1));
        }
        for j in (0..u.len()).rev() {
            if j + 1 < u.len() {
                b.and_u(u[j], e(j), e(j + 1));
            }
            b.cx(e(j), u[j]);
        }
        b.cx(c[la - 2], d);
        b.cx(a[la - 1], d);
    }
    for i in (0..la).rev() {
        if i == 0 {
            b.and_u(a[0], t[0], c[0]);
            b.cx(a[0], t[0]);
        } else if i + 1 < la || !u.is_empty() {
            b.cx(c[i - 1], c[i]);
            b.and_u(a[i], t[i], c[i]);
            b.cx(c[i - 1], t[i]);
            b.cx(a[i], t[i]);
            b.cx(c[i - 1], a[i]);
        } else {
            // top lane, no carry out kept: sum only
            b.cx(c[i - 1], t[i]);
            b.cx(a[i], t[i]);
        }
    }
    for &q in u {
        b.cx(sg, q);
    }
}

/// t -= sext(a) mod 2^|t| as ~(~t + sext(a)).
pub fn sub_sext(b: &mut B, a: &[QubitId], t: &[QubitId], pool: &[QubitId]) {
    for &q in t {
        b.x(q);
    }
    add_sext(b, a, t, pool);
    for &q in t {
        b.x(q);
    }
}

/// C_T on `r` (two's complement: lo = r[0..256) unsigned, hi = r[256..) signed) -> lo' = lo + hi c, hi kept, so lo'
/// = C_T (mod p) as a 256-lane unsigned multiplier. lo' leaves [0, 2^256) only if lo is within |hi c| < 2^94 of either
/// end (~2^-160). `tq` (>= |hi| + 10 clean lanes, 72 for frogtail) holds hi * 977 meanwhile.
pub fn reduce_hi(b: &mut B, r: &[QubitId], tq: &[QubitId], pool: &[QubitId]) {
    let (lo, hi) = (&r[..256], &r[256..]);
    let h = hi.len();
    assert!(h + 10 <= tq.len() && tq.len() <= 224);
    add_sext(b, hi, &lo[32..], pool);
    b.begin();
    for j in 0..tq.len() {
        b.cx(hi[j.min(h - 1)], tq[j]);
    }
    add_sext(b, hi, &tq[10..], pool);
    sub_sext(b, hi, &tq[5..], pool);
    sub_sext(b, hi, &tq[4..], pool);
    let r977 = b.end();
    b.play(&r977, false);
    add_sext(b, tq, lo, pool);
    b.play(&r977, true);
}

/// z <- z - ctl y mod p (inverse of ctrl_modadd).
pub fn ctrl_modsub(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId], ctl: QubitId) {
    b.begin();
    ctrl_modadd(b, ms, z, y, ctl, ctl);
    let r = b.end();
    b.play(&r, true);
}

/// z <- z + (ctl ? y : 0) mod p. `d` is one borrowed qubit (unused here; kept for the call shape).
pub fn ctrl_modadd(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId], ctl: QubitId, d: QubitId) {
    // z += ctl y mod 2^256, k = ctl & carry out
    ctrl_add_flag(b, ms, z, y, ctl);
    fold_add(b, ms, z, 0, Some(ms.k), C);
    // erase k = ctl & [z < y] = ctl & carry(~z_top + y_top) (top-lane compare; differs w.p. <= 2^-32)
    let ck = cmpt().min(ms.r.len());
    let zt = &z[256 - ck..];
    let yt = &y[256 - ck..];
    let _ = d;
    for &q in zt {
        b.x(q);
    }
    b.carry_erase(yt, zt, ctl, ms.k, &ms.r);
    for &q in zt {
        b.x(q);
    }
}

pub fn modadd(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId], d: QubitId) {
    signed_modadd(b, ms, z, y, None);
    let _ = d;
}

pub fn modsub(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId], d: QubitId) {
    signed_modadd(b, ms, z, y, Some(ms.one));
    let _ = d;
}

/// z <- (ctl ? p - z : z) for z in [1, p) (ctl None: always): complement, then subtract c - 1.
pub fn ctrl_neg(b: &mut B, ms: &Ms, z: &[QubitId], ctl: Option<QubitId>) {
    for &q in z {
        match ctl {
            Some(c) => b.cx(c, q),
            None => b.x(q),
        }
    }
    fold_sub(b, ms, z, 1, ctl, C - 1);
}

/// O1 U33: phase (-1)^(sum_j m_j c_j) of the carries c_j (into window lanes i0+1..n-1) of v + h k (k constant, h one
/// qubit outside v), v restored, no sum written: each carry is formed once (one AND, or a recycled-prefix replay when
/// the pool is short), its phase applied by a classically conditioned Z, and erased by measurement.
fn carry_phase_const(b: &mut B, v: &[QubitId], h: QubitId, k: u64, m: &[crate::circuit::BitId], pool: &[QubitId]) {
    let n = v.len();
    assert!(k != 0 && n <= 64 && m.len() == n);
    let i0 = k.trailing_zeros() as usize;
    if i0 + 1 >= n {
        return;
    }
    let kb = |i: usize| (k >> i) & 1 == 1;
    let need = n - 1 - i0;
    let loan = need.saturating_sub(pool.len());
    assert!(loan == 0 || pool.len() > loan, "phase chain loan must retain a distinct bridge");
    let bridge = if loan == 0 { n - 1 } else { i0 + pool.len() };
    let c = |i: usize| if i <= bridge { pool[i - i0 - 1] } else { pool[i - bridge - 1] };
    let compute = |b: &mut B, i: usize| {
        if i == i0 {
            b.and_c(v[i], h, c(i + 1));
        } else if kb(i) {
            b.cx(c(i), h);
            b.cx(c(i), v[i]);
            b.and_c(h, v[i], c(i + 1));
            b.cx(c(i), c(i + 1));
            b.cx(c(i), h);
        } else {
            b.and_c(v[i], c(i), c(i + 1));
        }
    };
    // inverse of compute (v restored, no sum)
    let erase = |b: &mut B, i: usize| {
        if i == i0 {
            b.and_u(v[i], h, c(i + 1));
        } else if kb(i) {
            b.cx(c(i), h);
            b.cx(c(i), c(i + 1));
            b.and_u(h, v[i], c(i + 1));
            b.cx(c(i), h);
            b.cx(c(i), v[i]);
        } else {
            b.and_u(v[i], c(i), c(i + 1));
        }
    };
    if loan == 0 {
        for i in i0..n - 1 {
            compute(b, i);
            b.z_if(c(i + 1), m[i + 1]);
        }
        for i in (i0..n - 1).rev() {
            erase(b, i);
        }
        return;
    }
    b.begin();
    for i in i0..i0 + loan {
        compute(b, i);
    }
    let prefix = b.end();
    b.play(&prefix, false);
    for i in i0..i0 + loan {
        b.z_if(c(i + 1), m[i + 1]);
    }
    for i in i0 + loan..bridge {
        compute(b, i);
        b.z_if(c(i + 1), m[i + 1]);
    }
    b.play(&prefix, true);
    for i in bridge..n - 1 {
        compute(b, i);
        b.z_if(c(i + 1), m[i + 1]);
    }
    for i in (bridge..n - 1).rev() {
        erase(b, i);
    }
    b.play(&prefix, false);
    for i in (i0..bridge).rev() {
        erase(b, i);
    }
}

/// O1 U33: the L3 lambda fix's ctrl_neg(z, key); z_if(z_i, m_i) x256; ctrl_neg(z, key) as one phase oracle of
/// (-1)^(m . w), w = ctrl_neg(z, key) = (z ^ key) with key (c - 1) subtracted on the window z[1..65): outside the window
/// w_i = z_i ^ key; inside, w = ~(v + key k') with v = ~(z ^ key) and k' = (c - 1)/2, so w_j = z_j ^ key ^ key k'_j ^
/// carry_j. z is never changed (the replaced pair's second fold is gone); the carries' phases cost one chain.
pub(crate) fn ctrl_neg_phase(b: &mut B, ms: &Ms, z: &[QubitId], key: QubitId, m: &[crate::circuit::BitId]) {
    assert_eq!(z.len(), 256);
    let kp = (C - 1) >> 1;
    for i in 0..256 {
        b.z_if(z[i], m[i]);
        let inside = (1..1 + rw()).contains(&i);
        if !inside || (kp >> (i - 1)) & 1 == 0 {
            b.z_if(key, m[i]);
        }
    }
    let v = &z[1..1 + rw()];
    for &q in v {
        b.cx(key, q);
        b.x(q);
    }
    carry_phase_const(b, v, key, kp, &m[1..1 + rw()], &ms.r);
    for &q in v {
        b.x(q);
        b.cx(key, q);
    }
}

// C72: position-keyed, paired lazy S2 arithmetic. All quantum scratch is
// partitioned from the caller's already allocated Ms bank.
#[derive(Default)]
struct LazyStepDebt {
    carries: Vec<(usize, crate::circuit::BitId)>,
    kappa: Option<crate::circuit::BitId>,
}
struct LazyBlockDebt {
    digits: Vec<QubitId>,
    steps: Vec<LazyStepDebt>,
    low: Vec<crate::circuit::BitId>,
    high: Vec<QubitId>,
}
pub(crate) struct LazyFixPair {
    pool: Vec<QubitId>,
    blocks: Vec<LazyBlockDebt>,
    min_pool: usize,
    cap: u64,
    rng_start: usize,
    baseline_draws: usize,
}

// Unlike FixPair's shape stack, each receipt names a mathematical carry
// position. Compute and inverse may use different chunk plans and widths.
fn lazy_position_add(
    b: &mut B, z: &[QubitId], y: &[QubitId], pool: &[QubitId],
    flag: Option<QubitId>, save: bool, debt: Option<(&LazyStepDebt, QubitId)>,
) -> LazyStepDebt {
    let n = z.len(); let p = pool.len();
    assert!(p >= 3 && y.len() <= n);
    let mut nch = 1;
    while (0..nch-1).map(|j| p-j-1).sum::<usize>() + p-(nch-1) < n {
        nch += 1;
        assert!(nch < p, "lazy chunk plan infeasible");
    }
    let mut rest = n-(p-(nch-1)).min(n);
    let mut bounds = vec![0];
    for j in 0..nch-1 {
        let len = rest.min(p-j-1); assert!(len>0);
        bounds.push(bounds[j]+len); rest-=len;
    }
    bounds.push(n);
    let h = |j:usize| pool[p-j];
    let mut out = LazyStepDebt::default();
    let mut consumed = 0;
    for ch in 0..nch {
        let (lo,hi)=(bounds[ch],bounds[ch+1]); let last=ch+1==nch;
        let cin=if ch==0 {None} else {Some(h(ch))};
        let cr=|i:usize| if i==hi && !last {h(ch+1)} else {pool[i-lo-1]};
        let ci=|i:usize| if i==lo {cin} else {Some(cr(i))};
        let upto=hi-usize::from(last && flag.is_none());
        for i in lo..upto {
            match (y.get(i),ci(i)) {
                (Some(&a),None)=>b.and_c(a,z[i],cr(i+1)),
                (Some(&a),Some(c))=>{
                    b.cx(c,a);b.cx(c,z[i]);b.and_c(a,z[i],cr(i+1));
                    b.cx(c,cr(i+1));
                },
                (None,Some(c))=>b.and_c(c,z[i],cr(i+1)),
                (None,None)=>{},
            }
            if let Some((d,digit))=debt {
                for &(pos,m) in &d.carries {
                    if pos==i+1 {b.z_if(cr(i+1),m);consumed+=1;}
                }
                if i+1==y.len() {
                    if let Some(m)=d.kappa {
                        b.z_if(cr(i+1),m);
                        // The measured lane was kappa XOR !digit.
                        b.x(digit);b.z_if(digit,m);b.x(digit);consumed+=1;
                    }
                }
            }
        }
        if last {
            if let Some(q)=flag {b.cx(cr(n),q);} else {
                if let Some(c)=ci(n-1) {b.cx(c,z[n-1]);}
                if let Some(&a)=y.get(n-1) {b.cx(a,z[n-1]);}
            }
        }
        for i in (lo..upto).rev() {
            let keep=i+1==hi && !last;
            match (y.get(i),ci(i)) {
                (Some(&a),None)=>{
                    if !keep {b.and_u(a,z[i],cr(i+1));}b.cx(a,z[i]);
                },
                (Some(&a),Some(c))=>{
                    if !keep {b.cx(c,cr(i+1));b.and_u(a,z[i],cr(i+1));}
                    b.cx(c,z[i]);b.cx(a,z[i]);b.cx(c,a);
                },
                (None,Some(c))=>{
                    if !keep {b.and_u(c,z[i],cr(i+1));}b.cx(c,z[i]);
                },
                (None,None)=>{},
            }
        }
    }
    if let Some((d,_))=debt {
        assert_eq!(consumed,d.carries.len()+usize::from(d.kappa.is_some()),"lazy carry receipts not consumed");
    }
    for ch in (1..nch).rev() {
        let (lo,hi)=(bounds[ch-1],bounds[ch]);
        if save {
            let m=b.fresh_bits(1)[0];b.hmr_to(h(ch),m);out.carries.push((hi,m));
        } else {
            assert!(hi<=y.len(),"extended zero source entered a measured chunk");
            for &q in &z[lo..hi] {b.x(q);}
            let cin=if ch==1 {None} else {Some(h(ch-1))};
            b.carry_erase_cin(&y[lo..hi],&z[lo..hi],ONE,h(ch),&pool[..hi-lo],cin);
            for &q in &z[lo..hi] {b.x(q);}
        }
    }
    out
}

fn lazy_t_assemble_inplace(
    b:&mut B, bs:Vec<QubitId>, ks:&[QubitId], digits:&[QubitId], pool:&mut Vec<QubitId>,
) -> (Vec<QubitId>,Vec<crate::circuit::BitId>) {
    let k=bs.len();let mut t:Vec<_>=bs.into_iter().rev().collect();
    t.push(pool.pop().unwrap());t.push(pool.pop().unwrap());
    for (&q,&d) in ks.iter().zip(digits) {b.x(d);b.cx(d,q);}
    let mut add:Vec<_>=ks.iter().rev().map(|&q|Some(q)).collect();add.resize(k+2,None);
    var_add_pool(b,&t,&add,pool);
    let mut sub:Vec<_>=digits.iter().rev().map(|&q|Some(q)).collect();sub.resize(k+2,None);
    for &q in &t {b.x(q);}var_add_pool(b,&t,&sub,pool);for &q in &t {b.x(q);}
    for &d in digits {b.x(d);}
    let m=b.fresh_bits(k);
    for (&q,&bit) in ks.iter().zip(&m) {b.hmr_to(q,bit);pool.push(q);}
    (t,m)
}

// Signed NAF: C=2^32+2^10-2^5-2^4+1. Each chain retains the
// K+66 window; var_add_pool supplies an exact recycled-prefix loan.
fn lazy_fold(b:&mut B,z:&[QubitId],t:&[QubitId],pool:&[QubitId],c:u64,sub:bool) {
    let w=z.len().min(t.len()-2+66);
    let mut v=c as i128;let mut sh=0;
    while v!=0 {
        if v&1!=0 {
            let digit=if v&3==1 {1} else {-1};v-=digit;
            if sh<w {
                let dst=&z[sh..w];
                let src:Vec<_>=(0..dst.len()).map(|i|Some(t[i.min(t.len()-1)])).collect();
                let i0=0;let need=dst.len()-1-i0;
                if need>pool.len() {assert!(pool.len()>need-pool.len(),"lazy fold bridge aliases");}
                let neg=(digit<0)^sub;
                if neg {for &q in dst {b.x(q);}}
                var_add_pool(b,dst,&src,pool);
                if neg {for &q in dst {b.x(q);}}
            }
        }
        v>>=1;sh+=1;
    }
}
fn lazy_unfold(b:&mut B,z:&[QubitId],t:&[QubitId],pool:&[QubitId],c:u64) {
    lazy_fold(b,z,t,pool,c,true);
}

fn lazy_quotient(b:&mut B,z:&[QubitId],y:&[QubitId],digits:&[QubitId],pool:&mut Vec<QubitId>,c:u64) -> Vec<QubitId> {
    let k=digits.len();let d:Vec<_>=(0..k).map(|_|pool.pop().unwrap()).collect();
    for (j,&sign) in digits.iter().enumerate() {
        let sh=k-1-j;let dst=&d[sh..];
        b.x(sign);for &q in dst {b.cx(sign,q);}
        let add:Vec<_>=y[..dst.len()].iter().map(|&q|Some(q)).collect();
        var_add_pool(b,dst,&add,pool);
        for &q in dst {b.cx(sign,q);}b.x(sign);
    }
    for &q in &d {b.x(q);}
    let add:Vec<_>=z[..k].iter().map(|&q|Some(q)).collect();var_add_pool(b,&d,&add,pool);
    for &q in &d {b.x(q);}
    // D_i is retained as q_i; the would-be zero low digit is omitted.
    // Upper D += q_i*(c+1)/2 after subtracting q_i*p.
    for i in 0..k-1 {
        let src:Vec<_>=(0..k-i-1).map(|j|if ((c+1)/2>>j)&1!=0 {Some(d[i])} else {None}).collect();
        var_add_pool(b,&d[i+1..],&src,pool);
    }
    d
}

fn lazy_double_block(b:&mut B,z:&mut Vec<QubitId>,y:&[QubitId],digits:&[QubitId],pair:&mut LazyFixPair,c:u64) {
    let mut bs=Vec::new();let mut ks=Vec::new();let mut steps=Vec::new();
    for &digit in digits {
        bs.push(z.pop().unwrap());z.insert(0,pair.pool.pop().unwrap());
        let kap=pair.pool.pop().unwrap();
        pair.min_pool=pair.min_pool.min(pair.pool.len());
        b.x(digit);for &q in z.iter() {b.cx(digit,q);}
        steps.push(lazy_position_add(b,z,y,&pair.pool,Some(kap),true,None));
        for &q in z.iter() {b.cx(digit,q);}b.x(digit);
        ks.push(kap);
    }
    let (t,km)=lazy_t_assemble_inplace(b,bs,&ks,digits,&mut pair.pool);
    for (d,m) in steps.iter_mut().zip(km) {d.kappa=Some(m);}
    lazy_fold(b,z,&t,&pair.pool,c,false);
    let k=digits.len();let m=b.fresh_bits(k);
    for (&q,&bit) in t[..k].iter().zip(&m) {b.hmr_to(q,bit);pair.pool.push(q);}
    pair.blocks.push(LazyBlockDebt{digits:digits.to_vec(),steps,low:m,high:t[k..].to_vec()});
    assert!(b.live<=pair.cap);
}

fn exact_halve_back_step(b:&mut B,z:&mut Vec<QubitId>,y:&[QubitId],digit:QubitId,debt:&LazyStepDebt,pool:&mut Vec<QubitId>) {
    // Inverse sign is digit itself (compute sign was !digit).
    for &q in z.iter() {b.cx(digit,q);}
    lazy_position_add(b,z,y,pool,None,false,Some((debt,digit)));
    for &q in z.iter() {b.cx(digit,q);}
    // The exact even low bit is |0>; arithmetic halve is a relabel.
    pool.push(z.remove(0));
}

/// Lane LILY-ABER: decreasing block plans for starting pools below the inherited plan's 88 (each block keeps two t
/// lanes; larger early blocks mean fewer retained pairs at the last fold).
fn lazy_block_plan(p0: usize) -> &'static [usize] {
    match p0 {
        87 => &[27, 27, 27, 27, 27, 26, 25, 24, 23, 22],
        86 => &[27, 27, 27, 27, 27, 26, 25, 24, 23, 22],
        85 => &[30, 29, 28, 27, 26, 25, 24, 23, 22, 21],
        84 => &[25, 25, 25, 25, 25, 25, 24, 23, 22, 20, 16],
        83 => &[26, 26, 26, 26, 25, 24, 23, 22, 21, 20, 16],
        _ => panic!("LILY-ABER: no lazy block plan for pool {}", p0),
    }
}
pub(crate) fn product_lazy(b:&mut B,ms:&Ms,z:&mut Vec<QubitId>,a:&[QubitId],y:&[QubitId]) -> LazyFixPair {
    assert_eq!(z.len(),256);assert_eq!(a.len(),256);assert_eq!(y.len(),256);
    // Preserve the inherited downstream simulator tape offset. This reference
    // generation is host-only and does not emit into b. Its count determines
    // padding exactly; it is never varied or selected by a cohort outcome.
    let baseline_draws = {
        let mut probe=B::new();let pa=probe.alloc_n(256);let py=probe.alloc_n(256);let mut pz=probe.alloc_n(256);
        let pm=Ms::alloc_room(&mut probe,b.live);
        assert_eq!(pm.r.len(),ms.r.len());
        fix_pair_begin_save(0);product(&mut probe,&pm,&mut pz,&pa,&py);fix_pair_end_save();
        fix_pair_begin_repay();product_inv(&mut probe,&pm,&mut pz,&pa,&py);fix_pair_end_repay();
        probe.ops.iter().filter(|op|matches!(op.kind,crate::circuit::OperationType::R|crate::circuit::OperationType::Hmr)).count()
    };
    let mut pair=LazyFixPair{pool:ms.r.iter().copied().chain(std::iter::once(ms.k)).collect(),blocks:Vec::new(),min_pool:usize::MAX,cap:b.live,rng_start:b.ops.len(),baseline_draws};
    for i in 0..256 {b.cx(y[i],z[i]);}
    let digits:Vec<_>=a[1..].iter().rev().copied().collect();
    // Lane LILY-ABER: short-pool block plan (see lazy_block_plan); the inherited 16-digit loop at pools >= 88.
    let p0 = pair.pool.len();
    if p0 >= 88 {
        for block in digits.chunks(16) {lazy_double_block(b,z,y,block,&mut pair,C);}
    } else {
        let mut at = 0;
        for &k in lazy_block_plan(p0) {lazy_double_block(b,z,y,&digits[at..at+k],&mut pair,C);at += k;}
        assert_eq!(at, digits.len());
        eprintln!("LILY_ABER lazy plan p0={} blocks={}", p0, lazy_block_plan(p0).len());
    }
    let k=pair.pool.pop().unwrap();let tmp=Ms{k,r:pair.pool.clone(),one:ONE};
    b.x(a[0]);ctrl_modsub(b,&tmp,z,y,a[0]);b.x(a[0]);pair.pool.push(k);
    pair
}
pub(crate) fn product_inv_lazy(b:&mut B,z:&mut Vec<QubitId>,a:&[QubitId],y:&[QubitId],mut pair:LazyFixPair) {
    let k=pair.pool.pop().unwrap();let tmp=Ms{k,r:pair.pool.clone(),one:ONE};
    b.x(a[0]);ctrl_modadd(b,&tmp,z,y,a[0],a[0]);b.x(a[0]);pair.pool.push(k);
    while let Some(block)=pair.blocks.pop() {
        let tlo=lazy_quotient(b,z,y,&block.digits,&mut pair.pool,C);
        for (&q,&m) in tlo.iter().zip(&block.low) {b.z_if(q,m);}
        let mut t=tlo;t.extend(block.high);
        lazy_unfold(b,z,&t,&pair.pool,C);z.extend(t);
        for i in (0..block.digits.len()).rev() {
            pair.min_pool=pair.min_pool.min(pair.pool.len());
            exact_halve_back_step(b,z,y,block.digits[i],&block.steps[i],&mut pair.pool);
        }
        assert_eq!(z.len(),258);
        pair.pool.extend(z.drain(256..));
        assert!(b.live<=pair.cap);
    }
    for i in 0..256 {b.cx(y[i],z[i]);}
    let used=b.ops[pair.rng_start..].iter().filter(|op|matches!(op.kind,crate::circuit::OperationType::R|crate::circuit::OperationType::Hmr)).count();
    assert!(used<=pair.baseline_draws,"lazy pair consumes more random words than its base");
    let pad=pair.baseline_draws-used;
    if pad!=0 {
        // z is now exactly zero (the complete product inverse has returned).
        // Measuring it consumes a random word, with zero quantum/phase effect.
        let m=b.fresh_bits(1)[0];
        for _ in 0..pad {b.hmr_to(z[0],m);}
    }
    eprintln!("C72 RNG base={} used={} pad={} aligned={}",pair.baseline_draws,used,pad,used+pad);
    eprintln!("C72 lazy S2 cap={} min_add_pool={} fused_signed_calls=0 signed_wm_max={}",pair.cap,pair.min_pool,signed_wm_max());
    assert_eq!(signed_wm_max(),66,"C72 forbids narrowed fused windows");
}

/// The Horner cells of `product` after its leading mod_double: (A D) for digits a[n-1]..a[2] (B-DFOLD: two per
/// signed_modadd_double2 where dfold_ok), then A for a[1]. `done(b, i)` runs after digit a[i]'s last use.
pub(crate) fn horner_cells(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, a: &[QubitId], y: &[QubitId],
                           done: &mut dyn FnMut(&mut B, usize)) {
    let n = a.len();
    let mut k = n - 1;
    while k > 0 {
        k -= 1;
        if k >= 2 && dfold_ok(ms) {
            b.x(a[k + 1]);
            b.x(a[k]);
            signed_modadd_double2(b, ms, z, y, a[k + 1], a[k]);
            b.x(a[k + 1]);
            b.x(a[k]);
            done(b, k + 1);
            done(b, k);
            k -= 1;
            continue;
        }
        b.x(a[k + 1]);
        if k > 0 {
            signed_modadd_double(b, ms, z, y, Some(a[k + 1]));
        } else {
            signed_modadd(b, ms, z, y, Some(a[k + 1]));
        }
        b.x(a[k + 1]);
        done(b, k + 1);
    }
}

/// z = a * y mod p into a zero register z: signed-digit Horner, top digit first. For n-bit a,
/// a = 2^(n-1) + sum_{k<n-1} (2 a_{k+1} - 1) 2^k - (1 - a_0): every step adds or subtracts y with no control on the
/// ladder, and one controlled subtraction fixes a_0. `a` must not overlap `y`.
pub fn product(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, a: &[QubitId], y: &[QubitId]) {
    let n = a.len();
    for i in 0..256 {
        b.cx(y[i], z[i]);
    }
    // doublings fused with the preceding add (signed_modadd_double): D, (A D)..., A
    mod_double(b, ms, z);
    horner_cells(b, ms, z, a, y, &mut |_, _| {});
    b.x(a[0]);
    ctrl_modsub(b, ms, z, y, a[0]);
    b.x(a[0]);
}

/// Inverse of `product` (z = a y -> 0) built from forward operations, so its measured erases stay measured.
pub fn product_inv(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, a: &[QubitId], y: &[QubitId]) {
    let n = a.len();
    b.x(a[0]);
    ctrl_modadd(b, ms, z, y, a[0], a[0]);
    b.x(a[0]);
    for k in 0..n - 1 {
        signed_modadd_halve(b, ms, z, y, Some(a[k + 1]));
    }
    for i in 0..256 {
        b.cx(y[i], z[i]);
    }
}

/// z += y^2 mod p (any z), y restored: z is halved n - 1 times, then the signed-digit Horner of `product` runs on
/// z with y's own lanes as the digit signs. `tmp` is a clean qubit (holds !y_0 for the a_0 fix).
pub fn square_acc(b: &mut B, ms: &Ms, z: &mut Vec<QubitId>, y: &[QubitId], tmp: QubitId) {
    let n = y.len();
    mod_halve_n(b, ms, z, n - 1);
    // each add fused with the following doubling: (A D)..., A
    signed_modadd_double(b, ms, z, y, None);
    for k in (0..n - 1).rev() {
        b.cx(y[k + 1], tmp);
        b.x(tmp);
        if k > 0 {
            signed_modadd_double(b, ms, z, y, Some(tmp));
        } else {
            signed_modadd(b, ms, z, y, Some(tmp));
        }
        b.x(tmp);
        b.cx(y[k + 1], tmp);
    }
    b.cx(y[0], tmp);
    b.x(tmp);
    ctrl_modsub(b, ms, z, y, tmp);
    b.x(tmp);
    b.cx(y[0], tmp);
}

/// z += a * y mod p (any z), doubling y in place and restoring it; `a` must not overlap `y`.
pub fn mac(b: &mut B, ms: &Ms, z: &[QubitId], a: &[QubitId], y: &mut Vec<QubitId>) {
    for i in 0..256 {
        ctrl_modadd(b, ms, z, y, a[i], a[(i + 1) % 256]);
        if i != 255 {
            mod_double(b, ms, y);
        }
    }
    for _ in 0..255 {
        mod_halve(b, ms, y);
    }
}

/// z = -y * C * 2^-tt mod p into a zero register z (relabeled in place by the halvings), C = two's complement value
/// of `c` (LSB first, top lane weighs -2^(M-1)), y in [1, p) restored. Bottom-up halving Horner over signed digits:
/// -C = sum_{k<M-1} (1 - 2 c_{k+1}) 2^k + (2 c_{M-1} - 1) 2^(M-1) + (1 - c_0), so z starts at (1 - c_0) y and every
/// step adds or subtracts y with no control on the ladder; then tt - M more halvings. (Accumulating -C, the partial
/// sums reach 0 only by a subtraction y - y, which lands on the canonical 0; with +C an addition (p - y) + y would
/// leave the non-canonical p.)
pub fn product_tail_neg(
    b: &mut B,
    ms: &Ms,
    z: &mut Vec<QubitId>,
    c: &[QubitId],
    y: &[QubitId],
    tt: usize,
) {
    product_tail_neg_s(b, ms, z, c, y, tt, true);
}

/// product_tail_neg for a two's complement (`signed`) or unsigned C (top digit -1: -C = sum_{k<M-1} (1 - 2 c_{k+1})
/// 2^k - 2^(M-1) + (1 - c_0)).
pub fn product_tail_neg_s(
    b: &mut B,
    ms: &Ms,
    z: &mut Vec<QubitId>,
    c: &[QubitId],
    y: &[QubitId],
    tt: usize,
    signed: bool,
) {
    let m = c.len();
    assert!(tt >= m);
    b.x(c[0]);
    for i in 0..256 {
        b.and_c(c[0], y[i], z[i]);
    }
    b.x(c[0]);
    for k in 0..m {
        if k + 1 < m {
            signed_modadd_halve(b, ms, z, y, Some(c[k + 1]));
        } else if signed {
            b.x(c[m - 1]);
            signed_modadd_halve(b, ms, z, y, Some(c[m - 1]));
            b.x(c[m - 1]);
        } else {
            signed_modadd_halve(b, ms, z, y, Some(ms.one));
        }
    }
    for _ in m..tt {
        mod_halve(b, ms, z);
    }
}

/// Uncompute of product_tail_neg_s's result (z as that call left it, vector order included): the tt - m trailing
/// halvings and steps m-1..k0 run backwards as forward operations (a doubling, then the opposite signed add), so their
/// measured erases stay measured; the start and steps 0..k0-1, where a partial sum can be exactly 0 (an addition
/// would then leave the non-canonical p; a zero at step k has probability ~2^-k), run as the inverse of their
/// hybrid-ladder recording. z ends |0>, in the vector order the compute started from.
#[allow(clippy::too_many_arguments)]
pub fn product_tail_neg_s_uncompute(
    b: &mut B,
    ms: &Ms,
    z: &mut Vec<QubitId>,
    c: &[QubitId],
    y: &[QubitId],
    tt: usize,
    signed: bool,
    k0: usize,
) {
    let m = c.len();
    assert!(k0 < m && tt >= m);
    for _ in m..tt {
        mod_double(b, ms, z);
    }
    // D, (A D)..., A: each add fused with the next step's doubling
    mod_double(b, ms, z);
    for k in (k0..m).rev() {
        let fused = k > k0;
        let mut add = |b: &mut B, z: &mut Vec<QubitId>, s: Option<QubitId>| {
            if fused {
                signed_modadd_double(b, ms, z, y, s);
            } else {
                signed_modadd(b, ms, z, y, s);
            }
        };
        if k + 1 < m {
            b.x(c[k + 1]);
            add(b, z, Some(c[k + 1]));
            b.x(c[k + 1]);
        } else if signed {
            add(b, z, Some(c[m - 1]));
        } else {
            add(b, z, None);
        }
    }
    let mut za = z.clone();
    za.rotate_right(k0);
    let v0 = za.clone();
    NOCHUNK.with(|f| f.set(true));
    b.begin();
    b.x(c[0]);
    for i in 0..256 {
        b.and_c(c[0], y[i], za[i]);
    }
    b.x(c[0]);
    for k in 0..k0 {
        signed_modadd_halve(b, ms, &mut za, y, Some(c[k + 1]));
    }
    let r = b.end();
    NOCHUNK.with(|f| f.set(false));
    assert_eq!(&za, z);
    b.play(&r, true);
    *z = v0;
}

/// product_tail_neg_s for an unsigned digit source `c` that is X-measured as it is used (bit c_k into `mbits[k]`
/// right after its last use, the phase left for the caller's recompute to fix): every measured lane joins the carry
/// pool of the later adds. Emitted directly (not recordable).
#[allow(clippy::too_many_arguments)]
pub fn product_tail_neg_stream(
    b: &mut B,
    ms: &Ms,
    z: &mut Vec<QubitId>,
    c: &[QubitId],
    y: &[QubitId],
    tt: usize,
    mbits: &[crate::circuit::BitId],
) {
    let m = c.len();
    assert!(tt >= m);
    let mut ms2 = Ms { k: ms.k, r: ms.r.clone(), one: ms.one };
    b.x(c[0]);
    for i in 0..256 {
        b.and_c(c[0], y[i], z[i]);
    }
    b.x(c[0]);
    b.hmr_to(c[0], mbits[0]);
    ms2.r.push(c[0]);
    for k in 0..m {
        if k + 1 < m {
            signed_modadd_halve(b, &ms2, z, y, Some(c[k + 1]));
            b.hmr_to(c[k + 1], mbits[k + 1]);
            ms2.r.push(c[k + 1]);
        } else {
            signed_modadd_halve(b, &ms2, z, y, Some(ms.one));
        }
    }
    mod_halve_n(b, &ms2, z, tt - m);
}

/// z = y * C * 2^-tt mod p (product_tail_neg, then a negation).
pub fn product_tail(
    b: &mut B,
    ms: &Ms,
    z: &mut Vec<QubitId>,
    c: &[QubitId],
    y: &[QubitId],
    tt: usize,
) {
    product_tail_neg(b, ms, z, c, y, tt);
    ctrl_neg(b, ms, z, None);
}

// L3 offset lambda-fix tail. The additive offset makes every generic partial
// sum eligible for the same forward-operation uncompute, so TAIL_K0 can be
// zero and every chunked add can participate in L1 pairing. The independent
// audit prices the moved v2(C) degeneracy band and one borrow event at about
// +1.6e-5 failing shots per 9,024; this is booked against L1's larger error
// reduction.
const OFFSET_R: u64 = 0x9E37_79B9;
const OFFSET_LANE: usize = 0;

#[cfg(test)]
thread_local! {
    static OFFSET_TEST_DISABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(crate) fn offset_test_disabled(value: bool) {
    OFFSET_TEST_DISABLED.with(|v| v.set(value));
}

fn offset_enabled() -> bool {
    #[cfg(test)]
    {
        return !OFFSET_TEST_DISABLED.with(|v| v.get());
    }
    #[cfg(not(test))]
    {
        true
    }
}

fn offset_constant(tt: usize) -> super::frogdrop_sched::N {
    use super::frogdrop_sched::{p, N};
    let pm = p();
    N::from(OFFSET_R).mul_mod(N::from(2u64).pow_mod(N::from(tt as u64), pm), pm)
}

fn xor_constant(b: &mut B, z: &[QubitId], value: super::frogdrop_sched::N) {
    for i in 0..256 {
        if value.bit(i) {
            b.x(z[i]);
        }
    }
}

/// The offset constant as a 64-bit value when it fits (tt = 256: OFFSET_R c < 2^64).
fn offset_constant_u64(tt: usize) -> Option<u64> {
    let k = offset_constant(tt);
    if k < (super::frogdrop_sched::N::from(1u64) << 64) { Some(k.as_limbs()[0]) } else { None }
}

/// z[0..65) +=/-= K (sub as ~(~z + K)) mod 2^65: the 64-bit constant over a 65-lane window, so lane 64 (clean on the
/// add) receives the carry out of lane 63; the |1> lane as control, carry-prefix recycling when the pool is short.
fn offset_lo_add(b: &mut B, ms: &Ms, z: &[QubitId], k: u64, sub: bool) {
    let t = &z[..65];
    if sub {
        for &q in t {
            b.x(q);
        }
    }
    let need = 65 - 1 - k.trailing_zeros() as usize;
    if ms.r.len() >= need {
        const_add_pool(b, t, ms.one, k, &ms.r);
    } else {
        const_add_recycled(b, t, ms.one, k, &ms.r);
    }
    if sub {
        for &q in t {
            b.x(q);
        }
    }
}

/// O1 U21 (exact): z (zero) <- [c_0 = 0] y + K mod 2^256 exactly, K = offset constant < 2^64. AND copy of the low 64
/// lanes; K added over a 65-lane window whose lane 64 takes the carry out kappa; the increment's carry chain t_64 =
/// kappa, t_{j+1} = t_j & y_j kept in z's own clean lanes (kappa = 1 only when c_0 = 0, so [c_0 = 0] y_j = y_j there);
/// then z_j ^= [c_0 = 0] y_j for j >= 64, leaving z_j = a_j ^ t_j, the incremented high word. No truncation: equal to
/// the inherited xor(K) + ctrl_modadd except where [c_0 = 0] y + K reaches p (both leave a ~2^-192 class).
fn offset_start_exact(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId], c0: QubitId, k: u64) {
    b.x(c0);
    for i in 0..64 {
        b.and_c(c0, y[i], z[i]);
    }
    b.x(c0);
    offset_lo_add(b, ms, z, k, false);
    for j in 64..255 {
        b.and_c(z[j], y[j], z[j + 1]);
    }
    b.x(c0);
    for j in 64..256 {
        b.ccx(c0, y[j], z[j]);
    }
    b.x(c0);
}

/// Inverse of offset_start_exact (z -> 0): high XORs, the chain measured away from the top, K subtracted over the
/// window (lane 64 cleared), the low AND copy measured away.
fn offset_end_exact(b: &mut B, ms: &Ms, z: &[QubitId], y: &[QubitId], c0: QubitId, k: u64) {
    b.x(c0);
    for j in 64..256 {
        b.ccx(c0, y[j], z[j]);
    }
    b.x(c0);
    for j in (64..255).rev() {
        b.and_u(z[j], y[j], z[j + 1]);
    }
    offset_lo_add(b, ms, z, k, true);
    b.x(c0);
    for i in 0..64 {
        b.and_u(c0, y[i], z[i]);
    }
    b.x(c0);
}

#[cfg(test)]
thread_local! {
    static TEST_OFFSET_BASE_START: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Test-only: route the offset tail's start/end through the inherited xor + ctrl_modadd form (differential reference).
#[cfg(test)]
pub(crate) fn test_offset_base_start(value: bool) {
    TEST_OFFSET_BASE_START.with(|v| v.set(value));
}

fn offset_exact_u64(tt: usize) -> Option<u64> {
    #[cfg(test)]
    if TEST_OFFSET_BASE_START.with(|v| v.get()) {
        return None;
    }
    offset_enabled().then(|| offset_constant_u64(tt)).flatten()
}

#[cfg(test)]
pub(crate) fn test_offset_exact(args: Option<(&mut B, &Ms, &[QubitId], &[QubitId], QubitId, bool)>) -> u64 {
    let k = offset_constant_u64(256).expect("offset constant fits 64 bits at tt = 256");
    if let Some((b, ms, z, y, c0, end)) = args {
        if end { offset_end_exact(b, ms, z, y, c0, k) } else { offset_start_exact(b, ms, z, y, c0, k) }
    }
    k
}

/// Compute -y*C*2^-tt with the L3 offset, starting and ending in the same
/// external representation as product_tail_neg_s.
pub fn product_tail_neg_s_offset(
    b: &mut B,
    ms: &Ms,
    z: &mut Vec<QubitId>,
    c: &[QubitId],
    y: &[QubitId],
    tt: usize,
) {
    let m = c.len();
    assert!(tt >= m && m == 256);
    if offset_enabled() {
        xor_constant(b, z, offset_constant(tt));
    }
    b.x(c[0]);
    ctrl_modadd(b, ms, z, y, c[0], c[0]);
    b.x(c[0]);
    for k in 0..m {
        if k + 1 < m {
            signed_modadd_halve(b, ms, z, y, Some(c[k + 1]));
        } else {
            signed_modadd_halve(b, ms, z, y, Some(ms.one));
        }
    }
    for _ in m..tt {
        mod_halve(b, ms, z);
    }
    if offset_enabled() {
        const_add_ms(b, ms, &z[OFFSET_LANE..OFFSET_LANE + 64], ms.one, OFFSET_R.wrapping_neg());
    }
}

/// Forward-operation uncompute of product_tail_neg_s_offset. Every one of the
/// 256 tail steps is paired; no hybrid-recording prefix remains.
pub fn product_tail_neg_s_offset_uncompute(
    b: &mut B,
    ms: &Ms,
    z: &mut Vec<QubitId>,
    c: &[QubitId],
    y: &[QubitId],
    tt: usize,
) {
    let m = c.len();
    assert!(tt >= m && m == 256);
    if offset_enabled() {
        const_add_ms(b, ms, &z[OFFSET_LANE..OFFSET_LANE + 64], ms.one, OFFSET_R);
    }
    for _ in m..tt {
        mod_double(b, ms, z);
    }
    mod_double(b, ms, z);
    for k in (0..m).rev() {
        let fused = k > 0;
        let add = |b: &mut B, z: &mut Vec<QubitId>, s: Option<QubitId>| {
            if fused {
                signed_modadd_double(b, ms, z, y, s);
            } else {
                signed_modadd(b, ms, z, y, s);
            }
        };
        if k + 1 < m {
            b.x(c[k + 1]);
            add(b, z, Some(c[k + 1]));
            b.x(c[k + 1]);
        } else {
            add(b, z, None);
        }
    }
    b.x(c[0]);
    ctrl_modsub(b, ms, z, y, c[0]);
    b.x(c[0]);
    if offset_enabled() {
        xor_constant(b, z, offset_constant(tt));
    }
}

/// Exact variable-source extension of the donor's carry-prefix recycling.
/// Erase a lower prefix while the independent bridge carry stays live; lend
/// its clean wires to the upper carries, then regenerate before low cleanup.
fn var_add_recycled(b:&mut B,t:&[QubitId],add:&[Option<QubitId>],pool:&[QubitId]) {
    let n=t.len();let i0=add.iter().position(|a|a.is_some()).unwrap();
    let need=n-1-i0;let loan=need-pool.len();assert!(pool.len()>loan);
    if super::l1_fold::enabled_at(2) && !b.is_recording() {
        let sources: Vec<Vec<QubitId>> = add.iter().map(|q| q.iter().copied().collect()).collect();
        super::l1_fold::add(b, t, &sources, pool, None);
        return;
    }
    let bridge=i0+pool.len();
    let c=|i:usize| if i<=bridge {pool[i-i0-1]} else {pool[i-bridge-1]};
    let compute=|b:&mut B,i:usize| {
        match add[i] {
            Some(h) if i==i0=>b.and_c(t[i],h,c(i+1)),
            Some(h)=>{b.cx(c(i),h);b.cx(c(i),t[i]);b.and_c(h,t[i],c(i+1));b.cx(c(i),c(i+1));b.cx(c(i),h);},
            None=>b.and_c(t[i],c(i),c(i+1)),
        }
    };
    let erase_sum=|b:&mut B,i:usize| {
        match add[i] {
            Some(h) if i==i0=>{b.and_u(t[i],h,c(i+1));b.cx(h,t[i]);},
            Some(h)=>{b.cx(c(i),h);b.cx(c(i),c(i+1));b.and_u(h,t[i],c(i+1));b.cx(c(i),h);b.cx(h,t[i]);},
            None=>{b.and_u(t[i],c(i),c(i+1));b.cx(c(i),t[i]);},
        }
    };
    b.begin();for i in i0..i0+loan {compute(b,i);}let prefix=b.end();
    b.play(&prefix,false);for i in i0+loan..bridge {compute(b,i);}
    b.play(&prefix,true);for i in bridge..n-1 {compute(b,i);}
    b.cx(c(n-1),t[n-1]);if let Some(h)=add[n-1] {b.cx(h,t[n-1]);}
    for i in (bridge..n-1).rev() {erase_sum(b,i);}
    b.play(&prefix,false);for i in (i0..bridge).rev() {erase_sum(b,i);}
}

/// Classical-source n-bit add with carry-out. Source bits remain classical.
/// The first carry is a classically controlled CX; every higher lane is one AND.
/// Each majority is (t XOR y)(ci XOR y) XOR y, where y is a classical bit.
pub(crate) fn classical_add_flag(b:&mut B,t:&[QubitId],y:&[crate::circuit::BitId],k:QubitId,pool:&[QubitId]) {
    let n=t.len();assert_eq!(n,y.len());assert!(pool.len()>=n);
    b.cx_if(t[0],pool[0],y[0]);
    for i in 1..n {
        b.x_if(t[i],y[i]);b.x_if(pool[i-1],y[i]);
        b.and_c(t[i],pool[i-1],pool[i]);b.x_if(pool[i],y[i]);
        b.x_if(t[i],y[i]);b.x_if(pool[i-1],y[i]);
    }
    b.cx(pool[n-1],k);
    for i in (1..n).rev() {
        b.x_if(t[i],y[i]);b.x_if(pool[i-1],y[i]);b.x_if(pool[i],y[i]);
        b.and_u(t[i],pool[i-1],pool[i]);
        b.x_if(t[i],y[i]);b.x_if(pool[i-1],y[i]);
        b.cx(pool[i-1],t[i]);b.x_if(t[i],y[i]);
    }
    b.measure_and_push(pool[0]);b.z_if(t[0],y[0]);b.pop_classical();
    b.x_if(t[0],y[0]);
}

/// Same signed modular operation and inherited fold/compare support as modadd/modsub.
/// Only the low-cost classical operand representation and carry allocation differ.
pub(crate) fn modadd_classical(b:&mut B,ms:&Ms,z:&[QubitId],y:&[crate::circuit::BitId],sub:bool) {
    assert_eq!(z.len(),256);assert!(ms.r.len()>=256);
    if sub {for &q in z {b.x(q);}}
    classical_add_flag(b,z,y,ms.k,&ms.r);
    fold_add(b,ms,z,0,Some(ms.k),C);
    let zt=&z[256-cmpt()..];let yt=&ms.r[..cmpt()];
    for i in 0..cmpt() {b.x_if(yt[i],y[256-cmpt()+i]);b.x(zt[i]);}
    b.carry_erase_cin(yt,zt,super::builder::ONE,ms.k,&ms.r[cmpt()..2*cmpt()],if sub {Some(ms.one)} else {None});
    for i in 0..cmpt() {b.x_if(yt[i],y[256-cmpt()+i]);b.x(zt[i]);}
    if sub {for &q in z {b.x(q);}}
}

// C58/U35 exact value-lifetime carry reuse.
fn c58_var_add_lean(b:&mut B,t:&[QubitId],add:&[Option<QubitId>],pool:&[QubitId],recipes:&[(QubitId,Vec<QubitId>)]) {
    if super::l1_c58::try_add(b, t, add, pool, recipes) { return; }
    let n=t.len();let i0=add.iter().position(|a|a.is_some()).unwrap();
    let need=n-1-i0;let gap=need-pool.len();let bridge=i0+pool.len();
    let freed:Vec<_>=recipes.iter().filter(|(q,_)|!add[bridge..].contains(&Some(*q))).take(gap).collect();
    if freed.is_empty(){var_add_recycled(b,t,add,pool);return;}
    let loan=gap-freed.len();assert!(pool.len()>loan);
    let mut upper=pool[..loan].to_vec();upper.extend(freed.iter().map(|(q,_)|*q));
    let c=|i:usize| if i<=bridge {pool[i-i0-1]} else {upper[i-bridge-1]};
    let compute=|b:&mut B,i:usize| {
        match add[i] {
            Some(h) if i==i0=>b.and_c(t[i],h,c(i+1)),
            Some(h)=>{b.cx(c(i),h);b.cx(c(i),t[i]);b.and_c(h,t[i],c(i+1));b.cx(c(i),c(i+1));b.cx(c(i),h);},
            None=>b.and_c(t[i],c(i),c(i+1)),
        }
    };
    let erase_sum=|b:&mut B,i:usize| {
        match add[i] {
            Some(h) if i==i0=>{b.and_u(t[i],h,c(i+1));b.cx(h,t[i]);},
            Some(h)=>{b.cx(c(i),h);b.cx(c(i),c(i+1));b.and_u(h,t[i],c(i+1));b.cx(c(i),h);b.cx(h,t[i]);},
            None=>{b.and_u(t[i],c(i),c(i+1));b.cx(c(i),t[i]);},
        }
    };
    b.begin();for i in i0..i0+loan {compute(b,i);}let prefix=b.end();
    b.play(&prefix,false);for i in i0+loan..bridge {compute(b,i);}
    b.play(&prefix,true);
    for(q,terms)in &freed{for &a in terms{b.cx(a,*q);}}
    for i in bridge..n-1 {compute(b,i);}
    b.cx(c(n-1),t[n-1]);if let Some(h)=add[n-1] {b.cx(h,t[n-1]);}
    for i in (bridge..n-1).rev() {erase_sum(b,i);}
    for(q,terms)in freed.iter().rev(){for &a in terms{b.cx(a,*q);}}
    b.play(&prefix,false);for i in (i0..bridge).rev() {erase_sum(b,i);}
}


#[cfg(test)]
mod c58_table_tests {
    use super::*;
    use crate::{circuit::analyze_ops,sim::Simulator};
    use sha3::digest::XofReader;
    struct Fixed(u8);impl XofReader for Fixed {fn read(&mut self,b:&mut[u8]){b.fill(self.0);}}
    #[test]
    fn c58_table_lean_exact() {
        let mut count=0;
        for n in [8usize,10,16,66] {
            for room in [n/2+1,n/2+2,n-2] {
                let mut b=B::new();let t=b.alloc_n(n);let v=b.alloc_n(3);let f=b.alloc_n(2);let pool=b.alloc_n(room);
                let mut add=vec![None;n];for i in 0..n {add[i]=Some(if i<2{f[0]}else if i<4{f[1]}else{v[i%3]});}
                let recipes=vec![(f[0],vec![v[0],v[1]]),(f[1],vec![v[1],v[2]])];
                b.begin();var_add_recycled(&mut b,&t,&add,&pool);let old=b.end();b.play(&old,false);let oo=std::mem::take(&mut b.ops);
                b.begin();c58_var_add_lean(&mut b,&t,&add,&pool,&recipes);let new=b.end();b.play(&new,false);let no=std::mem::take(&mut b.ops);
                let(nq,nb,_,_)=analyze_ops(oo.iter().chain(&no));
                let samples=if n<=10 {1usize<<n}else{256};
                for byte in [0u8,255,170,85] {for x in 0..8usize {for base in (0..samples).step_by(64) {
                    let mut tape=Fixed(byte);let mut a=Simulator::new(nq as usize,nb as usize,&mut tape);
                    for k in 0..64.min(samples-base) {
                        let z=if n<=10 {(base+k)as u128}else{((base+k)as u128).wrapping_mul(0x9e3779b97f4a7c159e3779b9u128)};
                        for i in 0..n{if z>>i&1!=0{a.qubits[t[i].0 as usize]|=1<<k;}}
                        for i in 0..3{if x>>i&1!=0{a.qubits[v[i].0 as usize]|=1<<k;}}
                        if(x^(x>>1))&1!=0{a.qubits[f[0].0 as usize]|=1<<k;}
                        if((x>>1)^(x>>2))&1!=0{a.qubits[f[1].0 as usize]|=1<<k;}
                    }
                    let init=a.qubits.clone();a.apply_iter(oo.iter());let oq=a.qubits.clone();let op=a.phase;
                    let mut nt=Fixed(byte);let mut z=Simulator::new(nq as usize,nb as usize,&mut nt);z.qubits=init;z.apply_iter(no.iter());
                    assert_eq!(oq,z.qubits,"n={n} room={room} x={x} base={base} tape={byte}");assert_eq!(op,z.phase);assert_eq!(z.phase,0);
                    count+=64.min(samples-base);
                }}}
            }
        }
        eprintln!("C58_TABLE_LEAN PASS scalar_cases={count} widths8,10_exhaustive widths16,66_sampled tapes4 all_wire_phase");
    }
}

#[cfg(test)]
#[path = "l1_fold_sites_tests.rs"]
mod l1_fold_sites_tests;
#[cfg(test)]
#[path = "l1_fold_contract_tests.rs"]
mod l1_fold_contract_tests;

#[cfg(test)]
mod dfold_tight_tests {
    use super::*;
    use crate::sim::Simulator;
    use sha3::digest::XofReader;
    struct Forced(u64);
    impl XofReader for Forced { fn read(&mut self, out: &mut [u8]) { for c in out.chunks_mut(8) { let w = self.0.to_le_bytes(); c.copy_from_slice(&w[..c.len()]); } } }
    struct Rng(u64);
    impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } }
    /// constant word (rand = false) or independent random words (rand = true) for every measurement read
    struct Tape { w: u64, rand: bool }
    impl XofReader for Tape { fn read(&mut self, out: &mut [u8]) { for c in out.chunks_mut(8) { if self.rand { self.w ^= self.w << 13; self.w ^= self.w >> 7; self.w ^= self.w << 17; } let b = self.w.to_le_bytes(); c.copy_from_slice(&b[..c.len()]); } } }
    struct Coins(u64);
    impl XofReader for Coins { fn read(&mut self, out: &mut [u8]) { for c in out.chunks_mut(8) { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; let w = self.0.to_le_bytes(); c.copy_from_slice(&w[..c.len()]); } } }

    /// One double-fold cell at pool p; returns (z, y, s1, s2, k, pool-all-zero, phase) per shot-batch for a given
    /// input batch and coin tape.
    fn run(p: usize, zin: &[u64], yin: &[u64], s1v: u64, s2v: u64, coin: u64) -> (Vec<u64>, Vec<u64>, u64, u64, u64, bool, u64, u64) {
        let mut b = B::new();
        let mut z = b.alloc_n(256); let y = b.alloc_n(256); let s1 = b.alloc(); let s2 = b.alloc();
        let ms = Ms::with(&mut b, p);
        let tof0 = b.tof;
        signed_modadd_double2(&mut b, &ms, &mut z, &y, s1, s2);
        let tof = b.tof - tof0;
        let width = b.ops.iter().flat_map(|o| [o.q_target.0, o.q_control1.0, o.q_control2.0]).filter(|&q| q != crate::circuit::NO_QUBIT.0).max().unwrap() as usize + 1;
        let nbits = b.ops.iter().flat_map(|o| [o.c_target.0, o.c_condition.0]).filter(|&v| v != crate::circuit::NO_BIT.0).max().unwrap_or(0) as usize + 1;
        let rand = std::env::var_os("ZX_DT_RANDCOIN").is_some();
        let mut tape = Tape { w: if rand { coin | 1 } else { coin }, rand };
        let mut sim = Simulator::new(width.max(b.peak as usize), nbits.max(20_000), &mut tape);
        let zq: Vec<QubitId> = (0..256).map(|i| QubitId(i as u64)).collect();
        for i in 0..256 { sim.qubits[i] = zin[i]; sim.qubits[256 + i] = yin[i]; }
        sim.qubits[512] = s1v; sim.qubits[513] = s2v;
        let _ = zq;
        sim.apply_iter(b.ops.iter());
        let zo: Vec<u64> = z.iter().map(|q| sim.qubits[q.0 as usize]).collect();
        let yo: Vec<u64> = y.iter().map(|q| sim.qubits[q.0 as usize]).collect();
        let clean = ms.r.iter().all(|q| sim.qubits[q.0 as usize] == 0);
        (zo, yo, sim.qubits[s1.0 as usize], sim.qubits[s2.0 as usize], sim.qubits[ms.k.0 as usize], clean, sim.phase, tof)
    }

    #[test]
    fn dfold_tight_matches_admitted_pool46() {
        let mut rng = Rng(0x0d0f_0142_0823_2026);
        let mut batches = 0;
        let mut t42 = 0; let mut t46 = 0;
        for round in 0..24 {
            let zin: Vec<u64> = (0..256).map(|_| rng.next()).collect();
            let yin: Vec<u64> = (0..256).map(|_| rng.next()).collect();
            let (s1v, s2v) = (rng.next(), rng.next());
            for coin in [0u64, u64::MAX, 0xaaaa_aaaa_aaaa_aaaa] {
                let a = run(46, &zin, &yin, s1v, s2v, coin);
                let c = run(42, &zin, &yin, s1v, s2v, coin);
                assert_eq!(a.0, c.0, "round {round} coin {coin:x}: z differs");
                assert_eq!(a.1, yin, "pool46 y not restored"); assert_eq!(c.1, yin, "round {round}: y not restored");
                assert_eq!((c.2, c.3), (s1v, s2v), "round {round}: controls not restored");
                assert_eq!(a.4, c.4, "round {round}: flag differs"); assert_eq!(c.4, 0, "flag not erased");
                assert!(a.5 && c.5, "round {round}: pool scratch dirty (46 {} 42 {})", a.5, c.5);
                assert_eq!(a.6, c.6, "round {round} coin {coin:x}: phase differs"); assert_eq!(c.6, 0, "phase garbage");
                t46 = a.7; t42 = c.7; batches += 1;
            }
            std::env::set_var("ZX_DT_RANDCOIN", "1");
            for seed in [round as u64 * 7919 + 1, round as u64 * 104729 + 3] {
                let r = run(42, &zin, &yin, s1v, s2v, seed);
                let a = run(46, &zin, &yin, s1v, s2v, 0);
                assert_eq!(r.0, a.0, "round {round}: random-coin z differs");
                assert!(r.5 && r.4 == 0 && r.6 == 0, "round {round}: random-coin scratch/flag/phase (phase {:x})", r.6);
                assert_eq!(r.1, yin); assert_eq!((r.2, r.3), (s1v, s2v));
                batches += 1;
            }
            std::env::remove_var("ZX_DT_RANDCOIN");
            {
            }
        }
        eprintln!("DFOLD_TIGHT pool42 == pool46 on {batches} batches x 64 shots (random z, y, s1, s2; 3 coin tapes): z, y, s, flag, scratch, phase; emitted T per cell pool46 {t46} pool42 {t42}");
    }

    /// BASIS8 against the frozen 10/9-AND path (BASIS8 off) at pool 46: pools 42, 43, 44, 46, 50, random inputs,
    /// three constant and two independent random coin tapes per round, plus rare high inputs (values/scratch exact).
    #[test]
    fn dfold_basis8_matches_frozen() {
        let refrun = |zin: &[u64], yin: &[u64], s1v: u64, s2v: u64, coin: u64| {
            TEST_B8_OFF.with(|c| c.set(true)); let r = run(46, zin, yin, s1v, s2v, coin); TEST_B8_OFF.with(|c| c.set(false)); r
        };
        let mut rng = Rng(0x0b8b_8b8b_0823_2026);
        let mut cells = vec![];
        for p in [42usize, 43, 44, 46, 50] {
            let mut batches = 0;
            for round in 0..12 {
                let zin: Vec<u64> = (0..256).map(|_| rng.next()).collect();
                let yin: Vec<u64> = (0..256).map(|_| rng.next()).collect();
                let (s1v, s2v) = (rng.next(), rng.next());
                for coin in [0u64, u64::MAX, 0xaaaa_aaaa_aaaa_aaaa] {
                    let a = refrun(&zin, &yin, s1v, s2v, coin);
                    let c = run(p, &zin, &yin, s1v, s2v, coin);
                    assert_eq!(a.0, c.0, "pool {p} round {round}: z differs");
                    assert!(c.5 && c.4 == 0 && c.1 == yin && (c.2, c.3) == (s1v, s2v), "pool {p} round {round}: scratch/flag/controls");
                    assert_eq!(a.6, c.6, "pool {p} round {round} coin {coin:x}: phase differs");
                    batches += 1;
                }
                std::env::set_var("ZX_DT_RANDCOIN", "1");
                for seed in [round as u64 * 7919 + p as u64, round as u64 * 104729 + 3] {
                    let c = run(p, &zin, &yin, s1v, s2v, seed);
                    let a = refrun(&zin, &yin, s1v, s2v, seed ^ 0x55);
                    assert_eq!(a.0, c.0, "pool {p} round {round}: random-coin z differs");
                    assert!(c.5 && c.4 == 0 && c.6 == 0, "pool {p} round {round}: random-coin scratch/flag/phase {:x}", c.6);
                    batches += 1;
                }
                std::env::remove_var("ZX_DT_RANDCOIN");
            }
            let z = vec![0u64; 256];
            TEST_B8_OFF.with(|c| c.set(true)); let t_old = run(p, &z, &z, 0, 0, 0).7; TEST_B8_OFF.with(|c| c.set(false));
            let t_new = run(p, &z, &z, 0, 0, 0).7;
            cells.push(format!("pool{p} {batches} batches T {t_old}->{t_new}"));
        }
        eprintln!("DFOLD_BASIS8 == frozen pool46 (BASIS8 off): {}", cells.join("; "));
    }

    #[test]
    fn dfold_tight_negative_controls() {
        let mut rng = Rng(0x0bad_0bad_0823_2026);
        let zin: Vec<u64> = (0..256).map(|_| rng.next()).collect();
        let yin: Vec<u64> = (0..256).map(|_| rng.next()).collect();
        let (s1v, s2v) = (rng.next(), rng.next());
        let a = run(46, &zin, &yin, s1v, s2v, u64::MAX);
        let c = run(42, &zin, &yin, s1v, s2v, u64::MAX);
        let ok = a.0 == c.0 && c.5 && a.6 == c.6 && c.4 == 0;
        let brk = std::env::var("ZX_DT_BREAK").ok().and_then(|v| v.parse::<u8>().ok()).unwrap_or(0);
        // random independent coins: the tight circuit alone must be phase-clean and give the pool-46 value
        std::env::set_var("ZX_DT_RANDCOIN", "1");
        let mut ok_rand = true;
        for seed in [0x1234_5678u64, 0x9abc_def1, 0x0f0f_f0f0_1357] {
            let r = run(42, &zin, &yin, s1v, s2v, seed);
            ok_rand &= r.0 == a.0 && r.5 && r.6 == 0 && r.4 == 0;
        }
        std::env::remove_var("ZX_DT_RANDCOIN");
        let ok = ok && ok_rand;
        if brk == 0 { assert!(ok, "intact build must match"); } else { assert!(!ok, "break {brk} escaped the component test"); }
        eprintln!("DFOLD_TIGHT negative control break={brk}: match={ok}");
    }
}
