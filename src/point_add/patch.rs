//! Raw 95b048 body, rebuilt from the base builder's own stream (the history), GIRS patch blocks (data/patch.girs) and
//! three scans emitted by code from their traces (E0, F18, F'17).
//! Block b is decoded against `base[HIST[b].0 .. HIST[b].0 + HIST[b].1]` (copy tokens address history, then the block's own output).
use super::cuts::{self, PieceId};
use super::gir;
use super::post_pass::R8;
use super::Row;

const HIST: [(usize, usize); 16] = [(0, 23371274), (23371274, 308050643), (0, 0), (0, 0), (576918852, 18), (576918870, 400428080), (977346950, 18), (977346968, 311794263), (1289141231, 1391484), (1290532715, 283504659), (0, 0), (2138127630, 16), (2138127646, 234045784), (0, 0), (2372173430, 305402772), (2677576202, 114036)];
/// records of the raw stream without its 96-row tail
pub const BODY_ROWS: usize = 2_413_828_529;
static PATCH: &[u8] = include_bytes!("data/patch.girs");

#[derive(Clone, Copy)]
enum Piece { Patch(usize), E0, F18, Fp17, E1, E5 }
use Piece::*;
/// raw order: patch blocks are numbered in container order
const PLAN: [Piece; 21] = [Patch(0), Patch(1), E0, Patch(2), E1, Patch(3), Patch(4), Patch(5), F18, Patch(6), Patch(7), Patch(8), Patch(9), E5, Patch(10), Patch(11), Patch(12), Fp17, Patch(13), Patch(14), Patch(15)];

fn scan_rows(p: Piece) -> Vec<Row> {
    let (trc, rows): (&[u8], usize) = match p { E0 => (include_bytes!("data/e0.trc.lzma"), 55_234_529), F18 => (include_bytes!("data/f18.trc.lzma"), 276_878_180), Fp17 => (include_bytes!("data/fp17.trc.lzma"), 154_383_757), _ => unreachable!() };
    let tr = super::lzma::decode(trc).expect("scan trace");
    let mut out: Vec<Row> = Vec::with_capacity(rows);
    match p {
        E0 => super::e0::emit(&tr, include_bytes!("e0/scan.map"), 249, &mut out),
        F18 => super::f18::emit(&tr, include_bytes!("f18/map.bin"), 235, &mut out),
        _ => super::fp17::emit(&tr, include_bytes!("fp17/map.bin"), 231, &mut out),
    }
    assert!(out.len() == rows, "scan rows");
    out
}

pub fn raw_body() -> Vec<R8> {
    let mut base: Vec<Row> = super::build_slots_for_hist::<Row>(&HIST);
    let g = gir::Girs::open(PATCH);
    assert!(g.blocks.len() == HIST.len());
    // Decode the 16 Patch blocks in reverse HIST order while shrinking `base` from the back
    // so `base` (~20 GiB) is completely freed before `body` (~18+ GiB) and E0/E1/F18/E5/Fp17 allocate.
    let mut patches: Vec<Vec<Row>> = vec![Vec::new(); HIST.len()];
    for b in (0..HIST.len()).rev() {
        let (f, n) = HIST[b];
        let mut out: Vec<Row> = Vec::new();
        g.decode_hist(b, &base[f..f + n], &mut out);
        if cuts::big4_replace_active() {
            if b == 5 {
                assert_eq!(out.len(), super::cuts_big4_wire::PATCH5_FULL_RAW_LEN);
                out = out.split_off(super::cuts_big4_wire::PATCH5_SEG9_SPLIT);
            } else if b == 12 {
                assert_eq!(out.len(), super::cuts_big4_wire::PATCH12_FULL_RAW_LEN);
                assert_eq!(out[0], [12, super::cuts_big4_wire::ITEM12_OP0_QUBIT, super::cuts_big4_wire::ITEM12_OP0_BIT, super::NONE]);
                out.clear();
            }
        }
        out.shrink_to_fit();
        patches[b] = out;
        if n > 0 {
            base.truncate(f);
            base.shrink_to_fit();
        }
    }
    drop(base);
    let mut body: Vec<R8> = Vec::with_capacity(cuts::raw_body_reserve());
    let mut push_piece = |id: PieceId, mut rows: Vec<Row>| {
        cuts::transform_piece(id, &mut rows);
        cuts::assert_width(id, &rows);
        if body.capacity() < body.len() + rows.len() {
            body.reserve_exact(rows.len());
        }
        body.extend(rows.into_iter().map(R8));
    };
    for p in PLAN.iter() {
        match *p {
            Patch(b) => {
                let v = std::mem::take(&mut patches[b]);
                push_piece(PieceId::Patch(b), v);
            }
            E1 => {
                let mut rows: Vec<Row> = Vec::with_capacity(215_702_819);
                super::e1::emit(&mut rows);
                assert_eq!(rows.len(), 215_702_819, "E1 raw length");
                let final17 = rows.split_off(17 + 61_369_314 + 154_333_471);
                let scan_d = rows.split_off(17 + 61_369_314);
                let item2 = rows.split_off(17);
                let entry17 = rows;
                push_piece(PieceId::E1Entry, entry17);
                push_piece(PieceId::E1Item2, item2);
                push_piece(PieceId::E1ScanD, scan_d);
                push_piece(PieceId::E1Final, final17);
            }
            E5 => {
                let mut rows: Vec<Row> = Vec::with_capacity(370_484_040);
                super::e5::emit(&mut rows);
                assert_eq!(rows.len(), 370_484_040, "E5 raw length");
                let tail18 = rows.split_off(rows.len() - 18);
                let scan_dp = rows.split_off(19 + 103_770_353);
                let item10 = rows.split_off(19);
                let entry19 = rows;
                push_piece(PieceId::E5Entry, entry19);
                push_piece(PieceId::E5Item10, item10);
                push_piece(PieceId::E5ScanDp, scan_dp);
                push_piece(PieceId::E5Tail, tail18);
            }
            E0 => push_piece(PieceId::E0, scan_rows(E0)),
            F18 => push_piece(PieceId::F18, scan_rows(F18)),
            Fp17 => push_piece(PieceId::Fp17, scan_rows(Fp17)),
        }
    }
    if !cuts::any_cut_active() {
        assert!(body.len() == BODY_ROWS + super::TAIL, "raw length");
    }
    assert!(body.len() >= super::TAIL, "raw body shorter than nonce tail");
    let trim_len = body.len() - super::TAIL;
    for r in &body[trim_len..] {
        assert!(r.0[0] == 6 && r.0[1] <= 1 && r.0[2] == super::NONE, "unexpected trailing nonce row {:?}", r.0);
    }
    body.truncate(trim_len);
    body
}

/// the body after the builder's three peephole passes (the "common peepholes" of the pipeline)
pub fn prepped_body() -> Vec<R8> {
    let mut body = raw_body();
    let n = body.len();
    let m = super::peephole(&mut body, n);
    let m = super::neg_controls(&mut body, m);
    let m = super::peephole(&mut body, m);
    body.truncate(m);
    body.shrink_to_fit();
    body
}
