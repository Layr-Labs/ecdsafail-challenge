#![allow(dead_code)]
use super::cuts::PieceId;
use super::Row;

pub const WALK2_RAW_END: usize = 286_549_027;
pub const WALK3_RAW_END: usize = 218_258_944;
pub const WALK4_RAW_END: usize = 286_550_793;

#[derive(Clone, Copy, Debug)]
pub struct WalkAnchorConfig {
    pub walk_raw_end: Option<usize>,
    pub expected_piece_len: Option<usize>,
    pub early_cutoff_493_495: usize,
    pub early_cutoff_496_498: usize,
    pub cluster_gap: usize,
    pub bit_base: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RedirectedCluster {
    pub lane: u16,
    pub host: u16,
    pub start: usize,
    pub end: usize,
    pub touches: usize,
    pub z_touches: usize,
}

#[derive(Clone, Debug)]
pub struct WalkCutReceipt {
    pub piece: PieceId,
    pub target_width: usize,
    pub walk_end_before: usize,
    pub walk_end_after: usize,
    pub erased_lanes: Vec<u16>,
    pub hmr_bits: Vec<(u16, u16)>,
    pub clusters_redirected: Vec<RedirectedCluster>,
    pub prefix_temp_hosts: Vec<(u16, u16)>,
    pub exit_lane_map: Vec<u16>,
    pub max_q_after: u16,
}

pub fn walk_anchor_for(_piece: PieceId) -> Option<WalkAnchorConfig> { None }
pub fn cut_walk_route_c(_piece: PieceId, _rows: &mut Vec<Row>, _cfg: &WalkAnchorConfig, _target_width: usize) -> WalkCutReceipt {
    unreachable!("legacy 627/628Q Route-C walk pruned")
}
