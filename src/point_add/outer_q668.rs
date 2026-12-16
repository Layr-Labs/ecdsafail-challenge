use super::builder::B;
use crate::circuit::QubitId;

pub fn outer_square_sub(b: &mut B, x: &[QubitId], lam: &[QubitId], cap: usize) {
    assert_eq!((x.len(), lam.len()), (256, 256));
    let free = cap.checked_sub(b.live as usize).expect("live exceeds cap");
    assert!(free >= 132, "outer_square_sub requires >= 132 free wires (got {free})");
    // Choose end = 60 (tail_w=28, keeps sparse_977(10) active for free >= 153 -> ~52k T!)
    // or end = 80 (tail_w=48) when free >= 194 (keeps sparse_977(10) active at Q >= 706).
    let end = if free >= 194 { 80 } else { 60 };
    super::pointadd_frogdrop::sq_mod_p_signed_tuned(
        b,
        x,
        lam,
        true,
        free,
        Some(end),
        Some(48),
        true,
        &[],
    );
}
